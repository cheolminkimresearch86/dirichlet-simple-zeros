module

public import SelectedAnalysis.W4RegionBound
public import SelectedAnalysis.W4CosineWinner
public import SelectedAnalysis.W4Decay

public section

noncomputable section
open Set Filter MeasureTheory W2Window W2ComponentCount W2Selection W4Blocks W4Cos W4Envelope
open SelectedEnergy.Analytic W3ClassicalBridge
open scoped Topology
namespace W4Region

/-- The selected cosine energy of the comparison vector on the same kept
region as A7. Only the explicit formula, GRH and the two log estimates enter. -/
theorem cosine {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ j : Fin (n+1)) (ef : ExplicitFormula d j) {A B R a : ℝ}
    (hshift : ShiftBound d A) (hsel : SelbergBound d B)
    (hR : 0<R) (ha : 0<a) (h1 : a<1) :
    Tendsto (fun T => ∫v in region d j₀ T R j, actualD d j (K0 a) T v^2 ∂mu T) atTop
      (𝓝 ((W2CosineCost.A a+W2CosineCost.B a)/((n+1:ℕ):ℝ))) := by
  obtain ⟨w,hn,hs,hk⟩ := W4Decay.K0_cover ha h1
  obtain ⟨M,hM⟩ := fourth_from_cover d grh j ef (K0_continuous ha) hn hs hk
  apply transfer d j₀ j hR hshift hsel (fun T v => actualD d j (K0 a) T v^2)
    (fun T => (actual_cont d j (K0_continuous ha) T).pow 2) (fun _ _ => sq_nonneg _) (M:=M) ?_
    (true_cosine_of_cover d grh j ef hshift hsel ha h1 hn hs hk).1
  simpa only [←pow_mul] using hM

end W4Region
