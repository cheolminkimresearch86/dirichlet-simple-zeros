module

public import SelectedAnalysis.Weights
public import SelectedAnalysis.WinnerMass

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory symmDiff
namespace SelectedEnergy.WeightedGaussian
open Weights WinnerMass

/-- The full unnormalized positive pushforward of a weight through the vector
of proxies, before one restricts to any winner. -/
noncomputable def weightedLaw {α : Type*} [MeasurableSpace α] {J : ℕ}
    (μ : Measure α) (F : α → ℝ≥0∞) (U : α → Fin J → ℝ)
    [IsFiniteMeasure (μ.withDensity F)] : FiniteMeasure (Fin J → ℝ) :=
  ⟨(μ.withDensity F).map U, inferInstance⟩

noncomputable def gauss {n : ℕ} (m : ℝ) (v : NNReal) : ProbabilityMeasure (Fin (n+1) → ℝ) :=
  ⟨Measure.pi fun _ => ProbabilityTheory.gaussianReal m v, inferInstance⟩

/-- No arithmetic moment theorem is assumed in the proof of the Gaussian
event and no convergence of the restricted integral is a hypothesis.
The genuinely arithmetic input here is weak convergence of the FULL positive
weighted laws, before winner selection. C=0 is included. -/
theorem weighted_cone_of_full_weak {α ι : Type*} [MeasurableSpace α] {n : ℕ} {l : Filter ι}
    (j : Fin (n+1)) (μ : ι → Measure α) (F : ι → α → ℝ≥0∞)
    (U : ι → α → Fin (n+1) → ℝ) [∀ t, IsFiniteMeasure ((μ t).withDensity (F t))]
    (hU : ∀ t, Measurable (U t)) (m : ℝ) (v C : NNReal) (hv : v ≠ 0)
    (hweak : Tendsto (fun t => weightedLaw (μ t) (F t) (U t)) l
      (𝓝 (C • (gauss (n:=n) m v).toFiniteMeasure))) :
    Tendsto (fun t => (∫⁻ x in (U t) ⁻¹' winnerCone j, F t x ∂(μ t)).toReal)
      l (𝓝 ((C : ℝ) / ((n+1 : ℕ) : ℝ))) := by
  let G : ProbabilityMeasure (Fin (n+1) → ℝ) := gauss m v
  let L := C • G.toFiniteMeasure
  let ν := fun t => weightedLaw (μ t) (F t) (U t)
  have hw : Tendsto ν l (𝓝 L) := hweak
  have hsel : Tendsto (fun t => ν t (winnerCone j)) l (𝓝 (L (winnerCone j))) := by
    by_cases hL : L = 0
    · rw [hL] at hw ⊢
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw.mass
        (fun _ => zero_le) (fun t => (ν t).apply_le_mass _)
    · apply finite_weighted_winner j hw hL
      intro k hk
      have ht : (G : Measure _) {x : Fin (n+1) → ℝ | x k = x j} = 0 := by
        have ha := ae_distinct_coordinates (ProbabilityTheory.gaussianReal m v)
          (fun x => ProbabilityTheory.gaussianReal_absolutelyContinuous m hv (measure_singleton x)) hk
        simpa [ae_iff, G, gauss] using ha
      rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero L hL]
      simp [L, FiniteMeasure.toMeasure_smul, ht]
  have hselR := NNReal.continuous_coe.tendsto (L (winnerCone j)) |>.comp hsel
  have heval (t) : ((ν t (winnerCone j) : NNReal) : ℝ) =
      (∫⁻ x in (U t) ⁻¹' winnerCone j, F t x ∂(μ t)).toReal := by
    change ((((μ t).withDensity (F t)).map (U t)) (winnerCone j)).toReal = _
    rw [pushforward_winner_mass j _ _ (hU t)]
  have hgauss : ((G (winnerCone j) : NNReal) : ℝ) = 1 / ((n+1 : ℕ) : ℝ) :=
    gaussian_winner m v hv j
  have hel : ((L (winnerCone j) : NNReal) : ℝ) = (C : ℝ) / ((n+1 : ℕ) : ℝ) := by
    dsimp only [L]
    rw [FiniteMeasure.smul_apply, smul_eq_mul, NNReal.coe_mul, G.toFiniteMeasure_apply_eq_apply, hgauss, mul_one_div]
  change Tendsto (fun t => ((ν t (winnerCone j) : NNReal) : ℝ)) l (𝓝 ((L (winnerCone j) : NNReal) : ℝ)) at hselR
  simpa only [heval, hel] using hselR

/-- Transfer to a measurable actual-winner event A. Both the exceptional
set and the window probability may vary with height. All zeroth, linear and
quadratic weights must be supplied as NONNEGATIVE densities. The proof works
unchanged with A4's square and A5's nonnegative counting kernel. -/
theorem actual_winner_of_full_weak_and_moment
    {α ι : Type*} [MeasurableSpace α] {n : ℕ} {l : Filter ι} (j : Fin (n+1))
    (μ : ι → Measure α) (F : ι → α → ℝ≥0∞) (U : ι → α → Fin (n+1) → ℝ)
    [∀ t, IsFiniteMeasure ((μ t).withDensity (F t))] (hU : ∀ t, Measurable (U t))
    (m : ℝ) (v C : NNReal) (hv : v ≠ 0)
    (hweak : Tendsto (fun t => weightedLaw (μ t) (F t) (U t)) l
      (𝓝 (C • (gauss (n:=n) m v).toFiniteMeasure)))
    (A E : ι → Set α) (hA : ∀ t, MeasurableSet (A t)) (hE : ∀ t, MeasurableSet (E t))
    (hagree : ∀ t x, x ∉ E t → ((U t x ∈ winnerCone j) ↔ x ∈ A t))
    (hF : ∀ t, AEMeasurable (F t) (μ t)) (hsmall : Tendsto (fun t => μ t (E t)) l (𝓝 0))
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hbound : ∀ᶠ t in l, (∫⁻ a, F t a ^ (2 : ℝ) ∂μ t) ^ (1 / 2 : ℝ) ≤ M) :
    Tendsto (fun t => (∫⁻ x in A t, F t x ∂(μ t)).toReal)
      l (𝓝 ((C : ℝ) / ((n+1 : ℕ) : ℝ))) := by
  have hw := weighted_cone_of_full_weak j μ F U hU m v C hv hweak
  have hz := exceptional_tendsto_zero μ E F hM hF hsmall hbound
  have hzr : Tendsto (fun t => (∫⁻ x in E t, F t x ∂μ t).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hz
  apply hw.congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzr
  · intro t; exact dist_nonneg
  · intro t
    let ω := (μ t).withDensity (F t)
    let B := U t ⁻¹' winnerCone j
    have hb : MeasurableSet B := hU t (isOpen_winnerCone j).measurableSet
    have hab : B ∆ A t ⊆ E t := by
      intro x hx
      by_contra he
      have h := hagree t x he
      rcases Set.mem_symmDiff.mp hx with h1 | h2
      · exact h1.2 (h.mp h1.1)
      · exact h2.2 (h.mpr h2.1)
    have hdiff : |ω.real B - ω.real (A t)| ≤ ω.real (E t) :=
      (abs_measureReal_sub_le_measureReal_symmDiff hb.nullMeasurableSet (hA t).nullMeasurableSet).trans
        (measureReal_mono hab)
    simpa only [Real.dist_eq, B, ω, Measure.real, withDensity_apply _ hb,
      withDensity_apply _ (hA t), withDensity_apply _ (hE t)] using hdiff

end SelectedEnergy.WeightedGaussian

#print axioms SelectedEnergy.WeightedGaussian.weighted_cone_of_full_weak
#print axioms SelectedEnergy.WeightedGaussian.actual_winner_of_full_weak_and_moment
