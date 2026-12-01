module

public import SelectedAnalysis.FiniteWindows
public import SelectedAnalysis.SimpleLimit

public section

/-! Instantiation of the simple-position consequence for the V3 family's
actual complex zero sets. The odd-position density is an explicit premise.
No claim of a proof of OriginalV3 is made. -/
namespace SelectedEnergy.Analytic

open Filter

theorem simple_density_of_window_data {q J : ℕ} [NeZero q] (d : Family q J)
    (l r : ℝ) (hl : l < (1:ℝ)/2) (hr : (1:ℝ)/2 < r)
    (hfinite : ∀ H : ℝ, (occurrences d l r H).Finite ∧ (oddLocations d H).Finite)
    (b : ℝ) (ho : b ≤ liminf (oddProportion d l r) atTop) :
    (3*b-1)/2 ≤ liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop := by
  apply Multiplicity.liminf_transfer (wholeCount d l r) (oddCount d) (simpleCount d) _ _ b ho
  · intro H
    have h := simple_multiplicity_bound d l r H hl hr (hfinite H).1 (hfinite H).2
    omega
  · intro H
    have h := simple_multiplicity_bound d l r H hl hr (hfinite H).1 (hfinite H).2
    have hs : simpleCount d H ≤ oddCount d H :=
      Set.ncard_le_ncard (simple_subset_odd d H) (hfinite H).2
    omega

/-- The exact finite inequality for the actual family's distinct odd/simple
locations and multiplicity-counted zeros. Compactness supplies both
finiteness requirements, at every real height. -/
theorem finite_simple_bound {q J : ℕ} [NeZero q] (d : Family q J) (l r H : ℝ)
    (hl : l < (1:ℝ)/2) (hr : (1:ℝ)/2 < r) :
    simpleCount d H + 3*(oddCount d H - simpleCount d H) ≤ wholeCount d l r H :=
  simple_multiplicity_bound d l r H hl hr
    (finite_window_data d l r H).1 (finite_window_data d l r H).2

theorem simple_density_of_odd {q J : ℕ} [NeZero q] (d : Family q J) (l r : ℝ)
    (hl : l < (1:ℝ)/2) (hr : (1:ℝ)/2 < r) (b : ℝ)
    (ho : b ≤ liminf (oddProportion d l r) atTop) :
    (3*b-1)/2 ≤ liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  simple_density_of_window_data d l r hl hr (finite_window_data d l r) b ho

theorem simple_density_of_originalV3 (hv : OriginalV3) {q J : ℕ} [NeZero q]
    (d : Family q J) (hg : ComponentGRH d) (l r : ℝ) (hf : FixedStrip d l r) :
    (3*bStar-1)/2 ≤ liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop := by
  obtain ⟨_, _, hodd⟩ := (hv q J d hg).2.2 l r hf
  exact simple_density_of_odd d l r hf.1 hf.2.1 bStar hodd

end SelectedEnergy.Analytic
