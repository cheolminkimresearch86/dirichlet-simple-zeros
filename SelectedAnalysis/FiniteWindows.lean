module

public import SelectedAnalysis.OriginalStatement
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith

public section

/-! Finiteness of actual zero locations and tagged occurrences on bounded
windows. Within each ordinate range we use a closed disk as a compact
majorant. The special identically-zero case is accounted for explicitly
because the underlying statement defines infinite order converted to ℕ as 0.
This lemma does not assert that the original V3 family is identically zero. -/
namespace SelectedEnergy.Analytic

open Set Filter Topology
variable {q J : ℕ} [NeZero q]

private theorem finite_zeros_in_ball (d : Family q J) (R : ℝ)
    (hn : ∃ z, familySum d z ≠ 0) :
    ({z | z ∈ Metric.closedBall (0:ℂ) R ∧ familySum d z = 0} : Set ℂ).Finite := by
  by_contra h
  let Z : Set ℂ := {z | z ∈ Metric.closedBall (0:ℂ) R ∧ familySum d z = 0}
  have hi : Z.Infinite := h
  obtain ⟨x, _, hx⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0:ℂ) R)
    (show Z ⊆ Metric.closedBall (0:ℂ) R from fun _ hz => hz.1)
  have hfreq : ∃ᶠ y in 𝓝[≠] x, familySum d y = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hx).mono fun y hy => ⟨hy.2.2, hy.1⟩
  have hA : AnalyticOnNhd ℂ (familySum d) univ := fun z _ => analytic_familySum d z
  have heq := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hfreq
  obtain ⟨z, hz⟩ := hn
  exact hz (heq (mem_univ z))

/-- One enclosing disk for the real strip and for the critical line, at all
nonnegative heights; the two sets are empty at nonpositive heights. -/
theorem finite_window_data (d : Family q J) (l r H : ℝ) :
    (occurrences d l r H).Finite ∧ (oddLocations d H).Finite := by
  classical
  by_cases hn : ∃ z, familySum d z ≠ 0
  · let R := |l| + |r| + |H| + 1
    let Z : Set ℂ := {z | z ∈ Metric.closedBall (0:ℂ) R ∧ familySum d z = 0}
    have hZ : Z.Finite := finite_zeros_in_ball d R hn
    have hball (z : ℂ) (hpos : 0 < z.im) (hhi : z.im ≤ H)
        (hre : |z.re| ≤ |l| + |r| + 1) : z ∈ Metric.closedBall (0:ℂ) R := by
      change dist z 0 ≤ R
      rw [dist_zero_right]
      have hnorm := z.norm_le_abs_re_add_abs_im
      rw [abs_of_pos hpos] at hnorm
      dsimp [R]
      linarith [le_abs_self H]
    have hre (z : ℂ) (hl : l < z.re) (hr : z.re < r) : |z.re| ≤ |l|+|r|+1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le l,le_abs_self r,abs_nonneg l,abs_nonneg r]
    have htags : (⋃ z ∈ Z, (fun k : ℕ => (z,k)) '' Set.Iio (multiplicity d z)).Finite :=
      hZ.biUnion fun z _ => (Set.finite_Iio _).image _
    constructor
    · apply htags.subset
      rintro ⟨z,k⟩ ⟨hl,hr,hpos,hhi,hzero,hk⟩
      exact Set.mem_iUnion₂.mpr ⟨z, ⟨hball z hpos hhi (hre z hl hr), hzero⟩, ⟨k,hk,rfl⟩⟩
    · apply hZ.subset
      rintro z ⟨hr,hpos,hhi,hzero,_⟩
      apply And.intro _ hzero
      apply hball z hpos hhi
      rw [hr,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [abs_nonneg l,abs_nonneg r]
  · push_neg at hn
    have hm (z : ℂ) : multiplicity d z = 0 := by
      have h := (analytic_familySum d z).order_eq_top_iff.mpr (Eventually.of_forall hn)
      simp [multiplicity,h]
    constructor
    · apply Set.finite_empty.subset
      rintro ⟨z,k⟩ ⟨_,_,_,_,_,hk⟩
      simp [hm] at hk
    · apply Set.finite_empty.subset
      rintro z ⟨_,_,_,_,ho⟩
      simp [hm] at ho

end SelectedEnergy.Analytic
