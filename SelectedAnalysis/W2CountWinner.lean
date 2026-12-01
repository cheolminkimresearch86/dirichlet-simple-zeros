module

public import SelectedAnalysis.W2CountSelector
public import SelectedAnalysis.W2NearTies

public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory W2FourierActual W2Calls W2Polynomial W2Window
open scoped Topology BigOperators ENNReal NNReal symmDiff
namespace W2ComponentCount
open SelectedEnergy.Analytic SelectedEnergy.WeightedGaussian SelectedEnergy.Weights W2Selection
variable {q n : ℕ} [NeZero q]

theorem selected_from_disagreement (d : Family q (n+1)) (j : Fin (n+1)) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0))
    (hweak : Tendsto (finiteCount d j H) atTop (𝓝 ((gauss (n:=n) 0 1).toFiniteMeasure)))
    (hd : Tendsto (fun T => (mu T).real (trueWinner d T j ∆ proxyWinner d T j)) atTop (𝓝 0)) :
    Tendsto (fun T => ∫v in trueWinner d T j,actualD d j H T v ∂mu T) atTop (𝓝 (1/((n+1:ℕ):ℝ))) := by
  let E := fun T => trueWinner d T j ∆ proxyWinner d T j
  apply selected_from_weak d j H hn h0 h1 hs happrox hweak (fun T => trueWinner d T j) E
    (fun T => measurable_trueWinner d T j)
  · intro T
    exact (measurable_trueWinner d T j).symmDiff (measurable_proxyWinner d T j)
  · intro T v hv
    change v ∈ proxyWinner d T j ↔ v ∈ trueWinner d T j
    constructor
    · intro hp
      by_contra ht
      exact hv (Or.inr ⟨hp,ht⟩)
    · intro ht
      by_contra hp
      exact hv (Or.inl ⟨ht,hp⟩)
  · have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
    change Tendsto (fun T => ENNReal.ofReal ((mu T).real (trueWinner d T j ∆ proxyWinner d T j))) atTop (𝓝 (ENNReal.ofReal 0)) at hl
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero,E]
      using hl

end W2ComponentCount
