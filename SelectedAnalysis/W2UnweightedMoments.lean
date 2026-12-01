module

public import SelectedAnalysis.W2CountMoments
public import SelectedAnalysis.W2NearTies

public section

noncomputable section
open Filter MeasureTheory W2Polynomial W2Window W2ComponentCount SelectedEnergy.Analytic
open scoped Topology
namespace W2Selection

theorem law_integrable {q J : ℕ} [NeZero q] (d : Family q J) (T : ℝ) (P : MvPolynomial (Fin J) ℝ) :
    Integrable (fun x => MvPolynomial.eval x P) (law d.χ T : Measure _) := by
  change Integrable _ ((mu T).map (heightU d.χ T))
  rw [integrable_map_measure (poly_continuous P).aestronglyMeasurable (heightU_cont d T).aemeasurable]
  apply continuous_integrable ((poly_continuous P).comp (heightU_cont d T))

theorem law_polynomials {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T : ℝ => ∫ x, MvPolynomial.eval x P ∂(law d.χ T : Measure _)) atTop
      (𝓝 (∫ x, MvPolynomial.eval x P ∂W2GaussianProjection.std J)) := by
  apply (unweighted d j P).congr
  intro T
  change _ = ∫ x, MvPolynomial.eval x P ∂((mu T).map (heightU d.χ T))
  rw [integral_map (heightU_cont d T).aemeasurable (poly_continuous P).aestronglyMeasurable]

end W2Selection
