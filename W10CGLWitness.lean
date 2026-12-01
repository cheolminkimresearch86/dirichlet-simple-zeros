module

public import W10CGLWave
public import W10CGLWitnessIntegrability
public import W10EPWitnessFourier

@[expose] public section

noncomputable section
open MeasureTheory FourierTransform Real
namespace W10CGLWitness
open W10CGL W8Bernstein W10EPFirstStage W10EPDensity
set_option maxRecDepth 8192

/-- The physical candidate is the inverse transform of the certified spectrum. -/
def test := W10EPFour.invR W10CGL.spectrum

theorem test_integrable : Integrable test := by
  have hr : 0 < (2*cutoff)/(2*π) := div_pos (mul_pos (by norm_num) cutoff_pos)
    (mul_pos (by norm_num) Real.pi_pos)
  have eq : test = fun x => W10CGLNorm.wave Qhalf (x / Real.sqrt ((2*cutoff)/(2*π))) / Q 0 :=
    funext inv_spectrum
  rw [eq]
  exact (wave_integrable.comp_div (Real.sqrt_pos.mpr hr).ne').div_const _

theorem test_origin : test 0 = 1 := by
  rw [test,inv_spectrum]
  simp [W10CGLNorm.wave,Qhalf,Q_zero_pos.ne']

theorem transform_test : hat test = W10CGL.spectrum :=
  W10EPWitness.hat_inverse _ spectrum_smooth.continuous spectrum_even spectrum_integrable test_integrable

theorem test_cost : cost test < 6604/5000 := by
  rw [cost,transform_test]
  exact W10CGL.cost_lt

theorem test_admissible_of_signs (hQ : ∀ t : ℝ, 0 ≤ t → 0 ≤ Q t)
    (ho : ∀ u : ℝ, 1 ≤ |u| → W10CGL.spectrum u ≤ 0) : Admissible test := by
  refine ⟨W10EPFour.continuous_inv _ spectrum_integrable, W10EPFour.even_inv _ spectrum_even,?_,
    test_integrable, by rw [test_origin]; norm_num, ?_⟩
  · intro x
    rw [test,inv_spectrum]
    apply div_nonneg _ Q_zero_pos.le
    apply mul_nonneg _ (Real.exp_pos _).le
    exact hQ _ (by positivity)
  · rw [transform_test]
    exact ho

end W10CGLWitness
