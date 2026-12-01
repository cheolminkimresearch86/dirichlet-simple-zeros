module

public import SelectedAnalysis.W3LogHorizontal
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Filter SelectedEnergy.Analytic
open scoped Topology BigOperators

namespace W3Log
/-- CHS smoothing kernel with x=y=X in the sign convention of the corrected V3.
For X>1 the exponential representation is the usual positive-real-base power. -/
def smoothingKernel (X : ℝ) (w : ℂ) : ℂ :=
  let l : ℂ := Real.log X
  (Complex.exp (w*l) - Complex.exp (w*(2*l)))/(w^2*l)

theorem smoothing_as_powers {X : ℝ} (hX : 1<X) (w : ℂ) :
    smoothingKernel X w = ((X:ℂ)^w-(X:ℂ)^(2*w))/(w^2*(Real.log X:ℂ)) := by
  have h : (X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [smoothingKernel,Complex.cpow_def_of_ne_zero h,Complex.cpow_def_of_ne_zero h,
    ←Complex.ofReal_log (by linarith : 0≤X)]
  congr 2 <;> congr 1 <;> ring

theorem smoothing_leading {X : ℝ} (hx : 1<X) :
    Tendsto (fun w : ℂ => w*smoothingKernel X w) (𝓝[≠] 0) (𝓝 (-1)) := by
  let l : ℂ := Real.log X
  have hn : l ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (w*l) - Complex.exp (w*(2*l))) (-l) 0 := by
    rw [show -l = l-2*l by ring]
    simpa [Pi.sub_def] using! ((((hasDerivAt_id (0:ℂ)).mul_const l).cexp).sub
      (((hasDerivAt_id (0:ℂ)).mul_const (2*l)).cexp))
  have h := hd.tendsto_slope.div_const l
  rw [neg_div,div_self hn] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  change w ≠ 0 at hw
  simp only [slope_def_field,zero_mul,Complex.exp_zero,sub_self,sub_zero]
  let n := Complex.exp (w*l)-Complex.exp (w*(2*l))
  change (n / w) / l = w*(n/(w^2*l))
  field_simp

/-- The corrected residue sign for the actual logarithmic derivative. -/
theorem smoothing_actual_residue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) {s : ℂ} (hs : χ.LFunction s ≠ 0) {X : ℝ} (hx : 1<X) :
    Tendsto (fun w : ℂ => w*(smoothingKernel X w * (-(deriv χ.LFunction (s+w)/χ.LFunction (s+w)))))
      (𝓝[≠] 0) (𝓝 (deriv χ.LFunction s/χ.LFunction s)) := by
  have hd := χ.differentiable_LFunction hn
  have hb : ContinuousAt (fun w : ℂ => -(deriv χ.LFunction (s+w)/χ.LFunction (s+w))) 0 :=
    (((hd.deriv.continuous.comp (continuous_const.add continuous_id)).continuousAt.div
       ((hd.continuous.comp (continuous_const.add continuous_id)).continuousAt) (by simpa using hs))).neg
  have e := (smoothing_leading hx).mul (hb.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [add_zero,neg_one_mul,neg_neg,mul_assoc] using e

theorem smoothing_cauchy {X u y : ℝ} (hx : 1<X) (hu : 0<u) :
    ‖smoothingKernel X (horizontal (-u) y)‖ ≤
      (2 * X^(-u)) / (Real.log X*(u^2+y^2)) := by
  let w := horizontal (-u) y
  let l : ℂ := Real.log X
  have hlog := Real.log_pos hx
  have hr : w.re = -u := by simp [w,horizontal]
  have hi : w.im = y := by simp [w,horizontal]
  have n₁ : ‖Complex.exp (w*l)‖ = X^(-u) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos (by linarith : 0<X)]
    simp [l,Complex.mul_re,hr,mul_comm]
  have n₂ : ‖Complex.exp (w*(2*l))‖ ≤ X^(-u) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos (by linarith : 0<X),Real.exp_le_exp]
    simp [l,Complex.mul_re,hr]
    nlinarith [mul_nonneg hu.le hlog.le]
  have wn : ‖w‖^2 = u^2+y^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr,hi]; ring
  change ‖(Complex.exp (w*l)-Complex.exp (w*(2*l)))/(w^2*l)‖ ≤ _
  rw [norm_div,norm_mul,norm_pow,wn,show ‖l‖=Real.log X by simp [l,abs_of_pos hlog],mul_comm (u^2+y^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := norm_sub_le (Complex.exp (w*l)) (Complex.exp (w*(2*l)))
  rw [n₁] at e
  linarith

/-- Finite subsets are indexed by occurrences, with arbitrary sign of the ordinate
and repetitions allowed. No completeness or summability of the infinite zero set
is inferred. -/
theorem actual_zero_kernel_sum {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {ι : Type*} [Fintype ι] (ρ : ι → ℂ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1) (hz : ∀ i, (d.χ j).LFunction (ρ i)=0)
    {X u : ℝ} (hx : 1<X) (hu : 0<u) (t : ℝ) :
    ‖∑ i, smoothingKernel X (ρ i-horizontal (1/2+u) t)‖ ≤
      ∑ i, (2*X^(-u))/(Real.log X*(u^2+((ρ i).im-t)^2)) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have eqn : ρ i - horizontal (1/2+u) t = horizontal (-u) ((ρ i).im-t) := by
    apply Complex.ext <;> simp [horizontal, grh j (ρ i) (strip i).1 (strip i).2 (hz i)] <;> ring
  rw [eqn]
  exact smoothing_cauchy hx hu

end W3Log
