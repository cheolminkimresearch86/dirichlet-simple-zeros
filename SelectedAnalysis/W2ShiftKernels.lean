module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
namespace W2ShiftKernels
open Real MeasureTheory Set Filter Topology
private def L (t : ℝ) := log (1+1/t^2)
private def F (t : ℝ) := t*log (1+t^2)-2*(t*log t)+2*arctan t
private theorem log_split {t : ℝ} (ht : t≠0) : L t = log (1+t^2)-2*log t := by
  unfold L
  rw [show 1+1/t^2=(1+t^2)/t^2 by field_simp <;> ring,
    Real.log_div (by positivity) (pow_ne_zero _ ht),Real.log_pow]
  norm_num
private theorem F_cont : Continuous F := by
  unfold F
  exact ((continuous_id.mul ((continuous_const.add (continuous_id.pow 2)).log
    (fun x => by change 1 + x^2 ≠ 0; positivity))).sub (continuous_const.mul Real.continuous_mul_log)).add
      (continuous_const.mul Real.continuous_arctan)
private theorem F_deriv (t : ℝ) (ht : 0<t) : HasDerivAt F (L t) t := by
  have h1 := (hasDerivAt_id t).mul ((((hasDerivAt_id t).pow 2).const_add 1).log
    (show 1+(id t)^2≠0 by positivity))
  have h2 := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).const_mul 2
  have hd := (h1.sub h2).add ((Real.hasDerivAt_arctan' t).const_mul 2)
  rw [log_split ht.ne']
  convert hd using 1
  all_goals try funext w
  all_goals simp [F, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq] <;> field_simp [ht.ne']
  <;> ring
private theorem Lpos (x : ℝ) : 0≤L x :=
  Real.log_nonneg (by linarith [show 0≤(1:ℝ)/x^2 by positivity])
private theorem F_atTop : Tendsto F atTop (𝓝 π) := by
  have hx : Tendsto (fun x : ℝ => x*L x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ tendsto_inv_atTop_zero
    · exact (eventually_ge_atTop 0).mono fun x h => mul_nonneg h (Lpos x)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
      have he := Real.log_le_sub_one_of_pos (show 0<1+1/x^2 by positivity)
      calc x*L x ≤ x * (1/x^2) := mul_le_mul_of_nonneg_left (by simpa [L] using he) h.le
           _ = x⁻¹ := by field_simp <;> ring
  have ha := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
  have he := hx.add ha
  rw [show (0:ℝ) + 2*(π/2)=π by ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [log_split ht.ne']; unfold F; ring

theorem horizontal_log_mass {h : ℝ} (hh : 0<h) :
    (∫ x : ℝ, log (1+h^2/x^2)) = 2*π*h := by
  have cone := integral_Ioi_of_hasDerivAt_of_nonneg (a := (0:ℝ)) F_cont.continuousAt.continuousWithinAt
    (fun x hx => F_deriv x hx) (fun x _ => Lpos x) F_atTop
  have e : (∫ x : ℝ, L x) = 2*π := by
    have ha := (integral_comp_abs (f:=L))
    simp only [L,sq_abs] at ha
    change (∫ x : ℝ, L x) = 2*∫ x in Ioi (0:ℝ), L x at ha
    rw [ha,cone]; simp [F]
  have hscale := Measure.integral_comp_div L h
  rw [abs_of_pos hh, smul_eq_mul,e] at hscale
  convert hscale using 1
  · congr 1; funext x; unfold L; congr 2; rw [div_pow,one_div_div]
  · ring

theorem poisson_mass {h : ℝ} (hh : 0<h) :
    (∫ x : ℝ, 1/(h^2+x^2)) = π/h := by
  have hs := Measure.integral_comp_div (fun x : ℝ => (1+x^2)⁻¹) h
  rw [abs_of_pos hh,smul_eq_mul,integral_univ_inv_one_add_sq] at hs
  calc _ = ∫ x : ℝ,(1+(x/h)^2)⁻¹/h^2 := by
            congr 1; funext t; field_simp [hh.ne']
       _ = _ := by rw [integral_div,hs]; field_simp <;> ring

/-- Coincident ordinates are counted independently by the finite occurrence type. -/
theorem window_mass_le {ι : Type*} [Fintype ι] (γ : ι→ℝ) (g : ℝ→ℝ)
    (hpos : ∀ x, 0≤g x) (hg : Integrable g) (B : Set ℝ) :
    (∫ t in B, ∑ i, g (t-γ i)) ≤ Fintype.card ι*(∫ t, g t) := by
  classical
  have hi i : Integrable (fun t => g (t-γ i)) := by
    simpa only [sub_eq_add_neg] using hg.comp_add_right (-γ i)
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  calc _ ≤ ∑ i : ι, ∫ t : ℝ, g (t-γ i) :=
            Finset.sum_le_sum fun i _ => setIntegral_le_integral (hi i) (Eventually.of_forall fun _ => hpos _)
       _ = _ := by simp [sub_eq_add_neg,integral_add_right_eq_self]

theorem actual_shift_kernels {ι : Type*} [Fintype ι] (γ : ι→ℝ) {h : ℝ} (hh : 0<h) (B : Set ℝ) :
    (∫ t in B, ∑ i, log (1+h^2/(t-γ i)^2)) ≤ Fintype.card ι*(2*π*h) ∧
    (∫ t in B, ∑ i, 1/(h^2+(t-γ i)^2)) ≤ Fintype.card ι*(π/h) := by
  constructor
  · rw [←horizontal_log_mass hh]
    apply window_mass_le (g:=fun x => log (1+h^2/x^2))
    · intro x; apply Real.log_nonneg; linarith [show 0≤h^2/x^2 by positivity]
    · by_contra hn; have e := integral_undef hn
      rw [horizontal_log_mass hh] at e
      exact (show 0<2*π*h by positivity).ne' e
  · rw [←poisson_mass hh]
    apply window_mass_le (g:=fun x => 1/(h^2+x^2))
    · intro x; positivity
    · by_contra hn; have e := integral_undef hn
      rw [poisson_mass hh] at e
      exact (div_pos Real.pi_pos hh).ne' e

end W2ShiftKernels
