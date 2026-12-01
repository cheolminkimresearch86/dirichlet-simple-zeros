module

public import SelectedAnalysis.W5SelbergArchSwap
public import SelectedAnalysis.W5SelbergArchLaplace

public section

open MeasureTheory Complex W3Actual
namespace W5SelbergArch

/-- The Fourier transform of the positive-support test against each digamma pole. -/
theorem poisson_evaluate {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hF : Integrable (fun r : ℝ => paperFT k r)) (hone : ∀ v : ℝ, v ≤ 0 → k v=0)
    {b : ℝ} (hb : 0<b) :
    (1/(2*Real.pi):ℂ)*(∫ r : ℝ, paperFT k r * (poisson b r : ℂ)) = paperFT k (I*(b:ℂ)) :=
  poisson_evaluate_of_laplace hk hki hF hone (integrable_laplace_abs hb) (laplace_poisson hb)

end W5SelbergArch
