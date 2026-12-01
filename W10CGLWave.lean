module

public import W10CGLMatrixFourier
public import W10CGLStrictCost
public import W10CGLNorm
public import W8GaussianProfile

@[expose] public section

noncomputable section
open W8Bernstein W8GaussianFourier W10CGLFourier Real MeasureTheory FourierTransform Filter
open scoped Polynomial FourierTransform Real ContDiff Topology
namespace W10CGL
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def A := costPoly
def Qhalf (z : ℝ) : ℝ := Q (z/2)
def spectrum := certifiedSpectrum

theorem radius_pos : 0 < radius := by norm_num [radius,radiusNum,radiusDen]

theorem cutoff_pos : 0 < cutoff := mul_pos Real.pi_pos (sq_pos_of_pos radius_pos)

theorem Fourier_CGL :
    𝓕 (W10EPFour.liftR (W10CGLNorm.wave A)) = W10EPFour.liftR (W10CGLNorm.wave Qhalf) := by
  have hf : W10EPFour.liftR (W10CGLNorm.wave A) = matrixPrimal := by
    funext x
    simp only [W10EPFour.liftR,W10CGLNorm.wave,A,costPoly,matrixPrimal,originalMatrix_to_gram]
    apply congrArg Complex.ofReal
    change ((cutoff - 2*π*x^2/2)*P (2*π*x^2/2)*exp (-π*x^2) : ℝ) =
      ((cutoff-π*x^2)*gramPoly (π*x^2)*exp (-π*x^2) : ℝ)
    rw [gramPoly_eq_P,show 2*π*x^2/2 = π*x^2 by ring]
  have hq : W10EPFour.liftR (W10CGLNorm.wave Qhalf) = dual := by
    funext x
    simp only [W10EPFour.liftR,W10CGLNorm.wave,Qhalf,dual]
    rw [show 2*π*x^2/2 = π*x^2 by ring]
  rw [hf,hq,fourier_originalMatrix]

theorem inv_spectrum (x : ℝ) : W10EPFour.invR spectrum x =
    W10CGLNorm.wave Qhalf (x/Real.sqrt ((2*cutoff)/(2*π))) / Q 0 := by
  simpa [spectrum,certifiedSpectrum,Qhalf,A] using W10CGLNorm.inverse_profile A Qhalf
    (show 0 < 2*cutoff by linarith only [cutoff_pos]) Fourier_CGL x

theorem spectrum_even : Function.Even spectrum := by
  intro u; simp [spectrum,certifiedSpectrum,W8Cost.profile]

theorem spectrum_smooth : ContDiff ℝ ∞ spectrum := by
  have hp : ContDiff ℝ ∞ P := (W8GaussianProfile.eval_smooth PCoeffs).div_const _
  have ha : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_id.div_const 2)).mul (hp.comp (contDiff_id.div_const 2))
  unfold spectrum certifiedSpectrum W8Cost.profile
  exact (contDiff_const.mul ((ha.comp (contDiff_const.mul (contDiff_id.pow 2))).mul
    (by fun_prop))).div_const _

theorem spectrum_integrable : Integrable spectrum := by
  have h0 := W8GaussianProfile.integrable_eval PCoeffs cutoff cutoff cutoff_pos 0
  have h2 := W8GaussianProfile.integrable_eval PCoeffs cutoff cutoff cutoff_pos 2
  convert ((((h0.sub h2).const_mul cutoff).div_const (PDen : ℝ)).const_mul
    (Real.sqrt ((2*cutoff)/(2*π)))).div_const (Q 0) using 1
  ext u
  simp only [spectrum,certifiedSpectrum,W8Cost.profile,costPoly,P,Pi.sub_apply,pow_zero,one_mul]
  rw [show 2 * cutoff * u^2 / 2 = cutoff*u^2 by ring,
    show -(2 * cutoff * u^2)/2 = -cutoff*u^2 by ring]
  ring

theorem A_on_spectrum (u : ℝ) :
    A (2*cutoff*u^2) = (cutoff * (1-u^2))*P (cutoff*u^2) := by
  unfold A costPoly; rw [show 2*cutoff*u^2/2 = cutoff*u^2 by ring]; ring


end W10CGL
