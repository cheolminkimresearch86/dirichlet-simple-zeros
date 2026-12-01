module

public import SelectedAnalysis.W4CosProfile
public import SelectedAnalysis.W4Fourier

public section

noncomputable section
open Real MeasureTheory Set FourierTransform
open scoped Topology
namespace W4Cos

theorem K0_even (a : ℝ) : Function.Even (K0 a) :=
  W4Four.even_inv (g a) (g_even a)

theorem K0_continuous {a : ℝ} (ha : 0 < a) : Continuous (K0 a) :=
  W4Four.continuous_inv _ (g_int ha)

theorem K0_abs_le (a v : ℝ) : |K0 a v| ≤ ∫ x, |g a x| := by
  apply (Complex.abs_re_le_norm _).trans
  rw [Real.fourierInv_eq_fourier_neg]
  simpa [Real.norm_eq_abs] using Real.norm_fourier_le_integral_norm
    (fun x : ℝ => (g a x : ℂ)) (-v)

/-- The inverse transform in the project's convention, folded onto the positive half of the support. -/
theorem K0_cos_integral {a : ℝ} (ha : 0 < a) (v : ℝ) :
    K0 a v = 2 * ∫ x in (0:ℝ)..a, g a x * cos ((2*π*v)*x) := by
  let F := fun x : ℝ => g a x * cos ((2*π*v)*x)
  let h := fun x : ℝ => Complex.exp (((-2*π*x*(-v) : ℝ):ℂ) * Complex.I) * (g a x : ℂ)
  have gh := g_cont ha
  have cF : Continuous F := by dsimp [F]; fun_prop
  have ch : Continuous h := by dsimp [h]; fun_prop
  have hi : Integrable h := by
    apply (g_int ha).norm.mono' ch.aestronglyMeasurable
    filter_upwards with x
    simp [h,Complex.norm_exp]
  have eq1 : K0 a v = ∫ x, F x := by
    rw [K0,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    change RCLike.re (∫ x, h x) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards with x
    change (Complex.exp _ * (g a x : ℂ)).re = _
    simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,F]
    rw [show -2 * π * x * -v = 2*π*v*x by ring,mul_comm]
  have hs : ∫ x in Icc (-a) a, F x = ∫ x, F x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have out : a < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    simp [F,g_outside out]
  have evenF : Function.Even F := by
    intro x
    simp [F,g_even a x]
  have half : (∫ x in -a..(0:ℝ), F x) = ∫ x in (0:ℝ)..a, F x := by
    have e := intervalIntegral.integral_comp_neg (f:=F) (a:=(0:ℝ)) (b:=a)
    simp only [neg_zero,show (fun x => F (-x)) = F from funext evenF] at e
    exact e.symm
  rw [eq1,←hs,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable (a := -a) (b := 0))
      (cF.intervalIntegrable (a := 0) (b := a)),half]
  change _ = 2 * ∫ x in (0:ℝ)..a, F x
  ring
end W4Cos
