module

public import W10CGLNorm
public import W10CGLStrictCost
public import W8GaussianProfile

public section

noncomputable section
open MeasureTheory Real
namespace W10CGLWitness
open W10CGL W8Bernstein
theorem wave_integrable : Integrable (W10CGLNorm.wave (fun z => Q (z/2))) := by
  have hp := W8GaussianProfile.integrable_eval qPCoeffs π π Real.pi_pos 0
  have ht := W8GaussianProfile.integrable_eval qtPCoeffs π π Real.pi_pos 0
  convert (((hp.div_const (qPDen:ℝ)).const_mul cutoff).sub (ht.div_const (qtPDen:ℝ))) using 1
  ext x
  simp only [W10CGLNorm.wave,Q,Qp,Qtp,Pi.sub_apply,pow_zero,one_mul]
  rw [show 2 * π * x^2 / 2 = π*x^2 by ring]
  ring


end W10CGLWitness
