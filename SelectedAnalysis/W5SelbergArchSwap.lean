module

public import SelectedAnalysis.W5SelbergArchSeries
public import SelectedAnalysis.W5FormulaFourier

public section

noncomputable section
open Complex MeasureTheory W3Actual Real
open scoped FourierTransform
namespace W5SelbergArch

/-- Apply Fourier inversion to the Poisson multiplier, keeping the unscaled paper
frequency. Positive support turns the two-sided exponential into an imaginary shift. -/
theorem poisson_evaluate_of_laplace {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hF : Integrable (fun r : ℝ => paperFT k r)) (hone : ∀ v : ℝ, v ≤ 0 → k v = 0)
    {b : ℝ} (hE : Integrable (fun v : ℝ => Real.exp (-b * |v|)))
    (hL : ∀ r : ℝ, (∫ v : ℝ, (Real.exp (-b * |v|) : ℂ) *
      cexp (-I * (r:ℂ) * (v:ℂ))) = (poisson b r : ℂ)) :
    (1/(2*π):ℂ) * (∫ r : ℝ, paperFT k r * (poisson b r : ℂ)) = paperFT k (I*(b:ℂ)) := by
  let F := fun r : ℝ => paperFT k r
  let E := fun v : ℝ => (Real.exp (-b*|v|) : ℂ)
  let wave := fun r v : ℝ => cexp (-I * (r:ℂ) * (v:ℂ))
  have fInt : Integrable (𝓕 k) := by
    have e : (𝓕 k : ℝ → ℂ) = fun w : ℝ => F ((-(2*π))*w) := by
      funext w; rw [W5Formula.fourier_eq_paperFT]; dsimp [F]; congr 2; push_cast; ring
    rw [e]; exact hF.comp_mul_left' (neg_ne_zero.mpr (by positivity))
  have eC : Continuous E := by dsimp [E]; fun_prop
  have wC : Continuous (fun z : ℝ × ℝ => wave z.1 z.2) := by dsimp [wave]; fun_prop
  have mInt : Integrable (Function.uncurry (fun r v : ℝ => E v*(F r*wave r v)))
      ((volume : Measure ℝ).prod volume) := by
    refine (hF.norm.mul_prod hE).mono ((eC.comp continuous_snd).aestronglyMeasurable.mul (hF.1.comp_fst.mul wC.aestronglyMeasurable)) ?_
    apply Filter.Eventually.of_forall
    rintro ⟨r,v⟩
    have wn : ‖wave r v‖ = 1 := by
      dsimp [wave]; rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    simp [Function.uncurry, norm_mul, E, F, wn, Real.exp_pos, abs_of_nonneg, mul_comm, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  calc
    (1/(2*π):ℂ) * (∫ r : ℝ, paperFT k r * (poisson b r : ℂ)) =
        (1/(2*π):ℂ) * ∫ r : ℝ, ∫ v : ℝ, E v*(F r*wave r v) := by
      congr 1; apply integral_congr_ae; filter_upwards with r
      rw [← hL r, ← integral_const_mul]; congr 1; funext v; dsimp [E,F,wave]; ring
    _ = (1/(2*π):ℂ) * ∫ v : ℝ, ∫ r : ℝ, E v*(F r*wave r v) := by
      rw [integral_integral_swap mInt]
    _ = ∫ v : ℝ, E v * k v := by
      rw [← integral_const_mul]; apply integral_congr_ae; filter_upwards with v
      rw [integral_const_mul, W5Formula.paper_inversion hk hki fInt v]; dsimp [F,wave]; ring
    _ = paperFT k (I*(b:ℂ)) := by
      unfold paperFT; apply integral_congr_ae; filter_upwards with v
      by_cases hv : v ≤ 0
      · simp [hone v hv]
      · dsimp [E]; rw [abs_of_nonneg (le_of_not_ge hv), Complex.ofReal_exp]
        have h : I * (I*(b:ℂ)) * v = (-b*v:ℝ) := by push_cast; rw [←mul_assoc I I, I_mul_I]; ring
        rw [h, mul_comm]

end W5SelbergArch
