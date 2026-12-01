module

public import SelectedAnalysis.W3LogKernel
public import SelectedAnalysis.W2ShiftKernels

public section

noncomputable section
open MeasureTheory Set SelectedEnergy.Analytic
open scoped BigOperators
namespace W3Log

/-- Near signed ordinates in the Selberg logarithmic derivative. This is a
finite-occurrence estimate, including all multiplicities in the chosen list.
The separate task of bounding its cardinality in terms of T is explicit. -/
theorem actual_zero_kernel_window {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {ι : Type*} [Fintype ι] (ρ : ι → ℂ)
    (strip : ∀ i, 0<(ρ i).re ∧ (ρ i).re<1) (hz : ∀ i, (d.χ j).LFunction (ρ i)=0)
    {X u : ℝ} (hx : 1<X) (hu : 0<u) (T : ℝ) :
    (∫ t in Ioc T (2*T), ‖∑ i, smoothingKernel X (ρ i-horizontal (1/2+u) t)‖) ≤
      (2*X^(-u)/Real.log X) * ((Fintype.card ι : ℝ)*(Real.pi/u)) := by
  let c := 2*X^(-u)/Real.log X
  have hc : 0≤c := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (Real.log_pos hx).le
  have hg (i : ι) : Continuous (fun t : ℝ => smoothingKernel X (ρ i-horizontal (1/2+u) t)) := by
    let w := fun t : ℝ => ρ i-horizontal (1/2+u) t
    have cw : Continuous w := by unfold w horizontal; fun_prop
    have hw (t : ℝ) : w t ≠ 0 := by
      intro h
      have k := congrArg Complex.re h
      simp only [w,horizontal,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,zero_sub,sub_zero,add_zero,
        Complex.zero_re] at k
      linarith only [grh j (ρ i) (strip i).1 (strip i).2 (hz i),k,hu]
    exact ((Complex.continuous_exp.comp (cw.mul continuous_const)).sub
      (Complex.continuous_exp.comp (cw.mul continuous_const))).div
      ((cw.pow 2).mul continuous_const) (fun y => mul_ne_zero (pow_ne_zero _ (hw y))
        (Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'))
  let P := fun t : ℝ => ∑ i, 1/(u^2+(t-(ρ i).im)^2)
  have cp : Continuous P := continuous_finsetSum _ fun i _ =>
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)))
  have hp := (W2ShiftKernels.actual_shift_kernels (fun i => (ρ i).im) hu (Ioc T (2*T))).2
  calc
    _ ≤ ∫ t in Ioc T (2*T), c*P t := by
      apply setIntegral_mono ((continuous_finsetSum _ fun i _ => hg i).norm.integrableOn_Ioc)
        ((continuous_const.mul cp).integrableOn_Ioc)
      intro t
      apply (actual_zero_kernel_sum d grh j ρ strip hz hx hu t).trans_eq
      change _ = c*∑ i, 1/(u^2+(t-(ρ i).im)^2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [c]
      rw [←neg_sq (t-(ρ i).im),neg_sub]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hp hc

end W3Log
