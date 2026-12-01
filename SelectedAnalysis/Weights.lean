module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Post-processing of the two positive weighted laws. No assertion about an
arithmetic sequence of Dirichlet zeros is assumed by the geometric lemmas. -/
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SelectedEnergy.Weights

/-- Strict largest coordinate. Ties are excluded. -/
def winnerCone {J : ℕ} (j : Fin J) : Set (Fin J → ℝ) :=
  {x | ∀ k, k ≠ j → x k < x j}

theorem isOpen_winnerCone {J : ℕ} (j : Fin J) : IsOpen (winnerCone j) := by
  have heq : winnerCone j = ⋂ (k : {k : Fin J // k ≠ j}), {x : Fin J → ℝ | x k < x j} := by
    ext x
    simp only [winnerCone, mem_setOf_eq, mem_iInter, Subtype.forall]
  rw [heq]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_apply k.val) (continuous_apply j)

/-- Every boundary point has a tied coordinate with the designated winner. -/
theorem frontier_winnerCone_subset {J : ℕ} (j : Fin J) :
    frontier (winnerCone j) ⊆ ⋃ k : {k : Fin J // k ≠ j}, {x : Fin J → ℝ | x k = x j} := by
  intro x hx
  rw [(isOpen_winnerCone j).frontier_eq] at hx
  by_contra h
  apply hx.2
  intro k hk
  have hne : x k ≠ x j := fun he => h <| mem_iUnion.mpr ⟨⟨k,hk⟩,he⟩
  have hle : x k ≤ x j := by
    exact closure_minimal (fun _ hy => (hy k hk).le)
      (isClosed_le (continuous_apply k) (continuous_apply j)) hx.1
  exact lt_of_le_of_ne hle hne

theorem winnerCone_frontier_null {J : ℕ} (j : Fin J) (μ : Measure (Fin J → ℝ))
    (hTie : ∀ k : Fin J, k ≠ j → μ {x : Fin J → ℝ | x k = x j} = 0) :
    μ (frontier (winnerCone j)) = 0 := by
  exact measure_mono_null (frontier_winnerCone_subset j)
    (measure_iUnion_null fun k => hTie k.val k.property)

/-- Scalar total masses times normalized probability measures. The hypotheses
are weak convergence of full measures, convergence of masses and a no-tie law;
no convergence on the winner event is used as a premise. -/
theorem weighted_winner_limit {ι : Type*} {l : Filter ι} {J : ℕ} (j : Fin J)
    {ν : ι → ProbabilityMeasure (Fin J → ℝ)} {G : ProbabilityMeasure (Fin J → ℝ)}
    {m : ι → ℝ≥0} {C : ℝ≥0} (hν : Tendsto ν l (𝓝 G)) (hm : Tendsto m l (𝓝 C))
    (hTie : ∀ k : Fin J, k ≠ j → (G : Measure _) {x : Fin J → ℝ | x k = x j} = 0) :
    Tendsto (fun t => m t * ν t (winnerCone j)) l (𝓝 (C * G (winnerCone j))) := by
  have hz : G (frontier (winnerCone j)) = 0 := by
    change ((G : Measure _) (frontier (winnerCone j))).toNNReal = 0
    rw [winnerCone_frontier_null j _ hTie]
    rfl
  exact hm.mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hν hz)

/-- Finite positive weighted measures are the natural objects for A4 and A5.
No separate convergence-in-distribution hypothesis for normalized laws is
needed here. The limit's total mass may be any strictly positive value. -/
theorem finite_weighted_winner {ι : Type*} {l : Filter ι} {J : ℕ} (j : Fin J)
    {ν : ι → FiniteMeasure (Fin J → ℝ)} {G : FiniteMeasure (Fin J → ℝ)}
    (hν : Tendsto ν l (𝓝 G)) (hnz : G ≠ 0)
    (hTie : ∀ k : Fin J, k ≠ j → (G.normalize : Measure (Fin J → ℝ))
      {x : Fin J → ℝ | x k = x j} = 0) :
    Tendsto (fun t => ν t (winnerCone j)) l (𝓝 (G (winnerCone j))) := by
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hν hnz
  have hw := weighted_winner_limit j hn hν.mass hTie
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hw

/-- Actual selected-weight integrals are cone masses for the pushforward of
the finite window's nonnegative density. This identity is valid before taking
any height limit. -/
theorem pushforward_winner_mass {α : Type*} [MeasurableSpace α] {J : ℕ} (j : Fin J)
    (μ : Measure α) (F : α → ℝ≥0∞) {U : α → Fin J → ℝ} (hU : Measurable U) :
    ((μ.withDensity F).map U) (winnerCone j) = ∫⁻ a in U ⁻¹' winnerCone j, F a ∂μ := by
  rw [Measure.map_apply hU (isOpen_winnerCone j).measurableSet,
    withDensity_apply _ (hU (isOpen_winnerCone j).measurableSet)]

/-- Cauchy-Schwarz for the contribution of a small exceptional set, with no
boundedness assumption on its individual summands. F is a nonnegative weight;
put F=|D|² for A4 or F=D for A5. -/
theorem exceptional_CS {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (F : α → ℝ≥0∞) (hF : AEMeasurable F μ) :
    ∫⁻ a in E, F a ∂μ ≤ (μ E) ^ (1 / 2 : ℝ) * (∫⁻ a, F a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) hconj
    (f := fun _ => (1 : ℝ≥0∞)) (g := F) aemeasurable_const hF.restrict
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at h
  exact h.trans <| mul_le_mul_right (ENNReal.rpow_le_rpow
    (setLIntegral_le_lintegral E (fun a => F a ^ (2 : ℝ))) (by norm_num)) _

/-- On normalized height windows, exceptional probability tending to zero and
a uniformly bounded second moment of F force vanishing loss. Works for a
filter such as real heights tending to infinity and for varying measures. -/
theorem exceptional_tendsto_zero {α ι : Type*} [MeasurableSpace α] {l : Filter ι}
    (μ : ι → Measure α) (E : ι → Set α) (F : ι → α → ℝ≥0∞)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hF : ∀ i, AEMeasurable (F i) (μ i))
    (hsmall : Tendsto (fun i => μ i (E i)) l (𝓝 0))
    (hbound : ∀ᶠ i in l, (∫⁻ a, F i a ^ (2 : ℝ) ∂μ i) ^ (1/2 : ℝ) ≤ M) :
    Tendsto (fun i => ∫⁻ a in E i, F i a ∂μ i) l (𝓝 0) := by
  have hupper : Tendsto (fun i => M * (μ i (E i)) ^ (1/2 : ℝ)) l (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hM (by norm_num : (0:ℝ) < 1/2)).comp hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [hbound] with i hi
    rw [mul_comm M]
    exact (exceptional_CS (μ i) (E i) (F i) (hF i)).trans <|
      mul_le_mul_right hi _

/-- Replacing the surrogate winner by the actual one costs at most the
weighted mass of the disagreement set, in each direction. -/
theorem winner_replacement {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℝ≥0∞) (A B E : Set α) (agree : ∀ x, x ∉ E → (x ∈ A ↔ x ∈ B)) :
    (∫⁻ a in A, F a ∂μ) ≤ (∫⁻ a in B, F a ∂μ) + (∫⁻ a in E, F a ∂μ) ∧
    (∫⁻ a in B, F a ∂μ) ≤ (∫⁻ a in A, F a ∂μ) + (∫⁻ a in E, F a ∂μ) := by
  have hab : A ⊆ B ∪ E := by
    intro x h
    by_cases hx : x ∈ E
    · exact Or.inr hx
    · exact Or.inl ((agree x hx).mp h)
  have hba : B ⊆ A ∪ E := by
    intro x h
    by_cases hx : x ∈ E
    · exact Or.inr hx
    · exact Or.inl ((agree x hx).mpr h)
  exact ⟨(lintegral_mono_set hab).trans (lintegral_union_le F B E),
    (lintegral_mono_set hba).trans (lintegral_union_le F A E)⟩

end SelectedEnergy.Weights
