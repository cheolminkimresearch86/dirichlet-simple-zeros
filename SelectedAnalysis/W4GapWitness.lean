module

public import SelectedAnalysis.W4Clusters

@[expose] public section

noncomputable section
open Set Filter W2Coeff W2Selection W2Blocks SelectedEnergy.Analytic SelectedAnalysis
open SelectedAnalysis.V3Finite

namespace W4Clusters

theorem mem_ordinates {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    (T : ℝ) (S : Set ℝ) {t : ℝ} (h : t ∈ W4Layout.ordinates d j T S) :
    t ∈ S ∧ t ∈ Ioc T (2*T) := by
  classical
  change t ∈ Multiset.sort _ _ at h
  rw [Multiset.mem_sort,W4Layout.roots,Multiset.mem_sum] at h
  obtain ⟨z,hz,hm⟩ := h
  by_cases hs : z.im ∈ S
  · rw [ite_eq_left hs] at hm
    have := (W2ComponentCount.zeros_finite d j T).mem_toFinset.mp hz
    rw [Multiset.eq_of_mem_replicate hm]
    exact ⟨hs,this.2.2.1,this.2.2.2.1⟩
  · simp [hs] at hm

variable {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J) (T R : ℝ)

theorem ord_spec (b i : ℕ) (hi : i < (slots d j₀ T R b).length) :
    ord d j₀ T R b i = (slots d j₀ T R b)[i] := by
  simp [ord,List.getElem?_eq_getElem hi]

theorem ord_in (b i : ℕ) (hi : i < (slots d j₀ T R b).length) :
    ord d j₀ T R b i ∈ physicalBlock d T R b ∧ ord d j₀ T R b i ∈ Ioc T (2*T) := by
  rw [ord_spec d j₀ T R b i hi]
  exact mem_ordinates _ _ _ _ (List.getElem_mem hi)

theorem ord_mono (b i j : ℕ) (hij : i ≤ j) (hj : j < (slots d j₀ T R b).length) :
    ord d j₀ T R b i ≤ ord d j₀ T R b j := by
  rcases eq_or_lt_of_le hij with h|h
  · rw [h]
  have hi := h.trans hj
  rw [ord_spec d j₀ T R b i hi,ord_spec d j₀ T R b j hj]
  exact (W4Layout.sorted _ _ _ _).rel_getElem_of_lt hi hj h

def strictlyDominates (d : Family q J) (j : Fin J) (t : ℝ) : Prop :=
  (∑ k ∈ Finset.univ.erase j, ‖component d k (crit t)‖) < ‖component d j (crit t)‖

/-- One physical strict-dominance witness inside every actual long gap in
each retained array, simultaneously. Both endpoints are indexed occurrences. -/
theorem actual_witness {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ b ∈ W4Blocks.keptIndices d T R, ∀ i j : ℕ,
      i ≤ j → j < (slots d j₀ T R b).length →
      tau T < |cT T*ord d j₀ T R b i - cT T*ord d j₀ T R b j| →
      ∃ t ∈ Ioo (ord d j₀ T R b i) (ord d j₀ T R b j),
        strictlyDominates d (W4Blocks.winner d j₀ T R b) t := by
  filter_upwards [W4Blocks.winner_gap_witness d j₀ hr,eventually_gt_atTop (1:ℝ)]
    with T hw ht b hb i j hij hj hgap
  have hpos : 0 < cT T := div_pos (Real.log_pos ht) (by positivity)
  let u := ord d j₀ T R b i
  let v := ord d j₀ T R b j
  have hmon : cT T*u ≤ cT T*v := mul_le_mul_of_nonneg_left (ord_mono _ _ _ _ _ _ _ hij hj) hpos.le
  have hleft := (ord_in d j₀ T R b i (hij.trans_lt hj)).1
  have hright := (ord_in d j₀ T R b j hj).1
  change tau T < |cT T*u-cT T*v| at hgap
  rw [abs_of_nonpos (sub_nonpos.mpr hmon),neg_sub] at hgap
  obtain ⟨x,hx,_,hm⟩ := hw b hb (cT T*u) (cT T*v) hleft.1.le hright.2 hgap
  refine ⟨x/cT T,⟨(lt_div_iff₀ hpos).mpr ?_, (div_lt_iff₀ hpos).mpr ?_⟩,hm⟩
  · simpa [mul_comm] using hx.1
  · simpa [mul_comm] using hx.2

end W4Clusters
