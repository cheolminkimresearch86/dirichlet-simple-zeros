module

public import W10EPInfimum
public import Mathlib.Analysis.Fourier.Inversion

public section

noncomputable section
open MeasureTheory FourierTransform
namespace W10EPWitness
open W10EPFour W10EPFirstStage W10EPDensity

/-- The CMR Fourier transform of the inverse real part recovers every value
of a continuous even spectrum, assuming the two required L¹ conditions. -/
theorem hat_inverse (w : ℝ → ℝ) (hc : Continuous w) (he : Function.Even w)
    (hw : Integrable w) (hi : Integrable (invR w)) : hat (invR w) = w := by
  have hcomplex : Continuous (liftR w) := Complex.continuous_ofReal.comp hc
  have hLi : Integrable (𝓕 (liftR w)) := by
    rw [← even_inv_eq w he, ← lift_inv w he]
    exact hi.ofReal
  have hback := hcomplex.fourier_fourierInv_eq hw.ofReal hLi
  funext u
  change (𝓕 (liftR (invR w)) u).re = w u
  rw [lift_inv w he, hback]
  rfl

end W10EPWitness
