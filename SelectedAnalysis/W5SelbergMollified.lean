module

public import SelectedAnalysis.W5SelbergMollifier
public import SelectedAnalysis.W5SelbergApproximation

public section

noncomputable section
open Filter Set MeasureTheory W3Actual W5Formula SelectedEnergy.Analytic
namespace W5Selberg
variable {q J : ℕ} [NeZero q]

theorem explicit_compact_continuous (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (E : W3ClassicalBridge.ExplicitFormula d j) {f : ℝ→ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hz : Summable (fun z : carrier d j => (ord d j z : ℝ)*‖paperFT f (gammaOf z)‖))
    (ha : Integrable (fun r : ℝ => ‖paperFT f r‖*|W3Gamma.bracket (d.χ j) r|)) :
    (∑' z, zeroTerm d j f z) = -(∑' n, W3WeilPrime.term (d.χ j) f n) + arch (d.χ j) f :=
  explicit_of_approximation d grh j E f (W5Mollifier.smoothed f) hc
    (W5Mollifier.compact hc) (W5Mollifier.smooth hf) (W5Mollifier.common_support hc)
    (W5Mollifier.point_limit hf) (W5Mollifier.ft_bound hf hc) (W5Mollifier.ft_limit hf hc) hz ha

end W5Selberg
