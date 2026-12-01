module

public import W10EPFourCore
public import W8Cost

@[expose] public section

noncomputable section
open Real MeasureTheory FourierTransform
namespace W10CGLNorm

def wave (F : ℝ → ℝ) (x : ℝ) := F (2*π*x^2) * Real.exp (-π*x^2)

theorem even_wave (F : ℝ → ℝ) : Function.Even (wave F) := by
  intro x; simp [wave]

theorem inv_div (w : ℝ → ℝ) (c x : ℝ) :
    W10EPFour.invR (fun u => w u / c) x = W10EPFour.invR w x / c := by
  unfold W10EPFour.invR
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [W10EPFour.liftR,smul_eq_mul,Complex.ofReal_div]
  rw [show (fun v : ℝ => Complex.exp (↑(-2 * π * v * -x) * Complex.I) * (↑(w v) / (c:ℂ))) =
    (fun v : ℝ => c⁻¹ • (Complex.exp (↑(-2 * π * v * -x) * Complex.I) * ↑(w v))) by
      funext v; simp [Complex.real_smul]; ring,integral_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,div_eq_mul_inv,mul_comm]

/-- The normalized positive physical test has inverse profile Q at x/r. -/
theorem inverse_profile (F Q : ℝ → ℝ) {R : ℝ} (hR : 0<R)
    (pair : 𝓕 (W10EPFour.liftR (wave F)) = W10EPFour.liftR (wave Q)) (x : ℝ) :
    W10EPFour.invR (W8Cost.profile F R (Q 0)) x =
      wave Q (x / Real.sqrt (R/(2*π))) / Q 0 := by
  let r := Real.sqrt (R/(2*π))
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = R/(2*π) := Real.sq_sqrt (by positivity)
  have eqn : W8Cost.profile F R (Q 0) =
      fun u => W10EPFour.dilate (wave F) r⁻¹ u / Q 0 := by
    funext u
    simp only [W8Cost.profile,W10EPFour.dilate,wave,div_inv_eq_mul]
    change (r*(F (R*u^2)*Real.exp (-(R*u^2)/2)))/(Q 0) =
      ((F (2*π*(u*r)^2)*Real.exp (-π*(u*r)^2))*r)/(Q 0)
    rw [mul_pow,hr2,show 2*π*(u^2*(R/(2*π)))=R*u^2 by field_simp,
      show -π*(u^2*(R/(2*π)))= -(R*u^2)/2 by field_simp]
    ring
  rw [eqn,inv_div,W10EPFour.inv_dilate _ (inv_pos.mpr hr)]
  unfold W10EPFour.invR
  rw [W10EPFour.even_inv_eq _ (even_wave F),pair]
  simp [W10EPFour.liftR,div_eq_mul_inv,mul_comm,r]

end W10CGLNorm
