module

public import SelectedAnalysis.W4GapWitness

@[expose] public section

noncomputable section
open Set SelectedAnalysis
namespace W4Clusters

private theorem multiplicity_append (x : ℝ) (a b : List ℝ) :
    CarrierParity.multiplicity x (a++b) =
    CarrierParity.multiplicity x a + CarrierParity.multiplicity x b := by
  induction a with
  | nil => simp [CarrierParity.multiplicity]
  | cons z zs ih => simp [CarrierParity.multiplicity,ih,Nat.add_assoc]

private theorem multiplicity_zero {x : ℝ} (a : List ℝ) (h : x ∉ a) :
    CarrierParity.multiplicity x a = 0 := by
  induction a with
  | nil => rfl
  | cons z zs ih =>
    have he : x ≠ z ∧ x ∉ zs := by simp only [List.mem_cons,not_or] at h; exact h
    simp [CarrierParity.multiplicity,he.1,ih he.2]

def slice (xs : List ℝ) (s m : ℕ) : List ℝ := (xs.drop s).take m

theorem slice_get (xs : List ℝ) (s m : ℕ) (hf : s+m ≤ xs.length) :
    slice xs s m = (List.range m).map (fun i => xs[s+i]?.getD 0) := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro i h1 h2
    have hi : i<m := by simpa only [List.length_map,List.length_range] using h2
    simp [slice,List.getElem?_eq_getElem (show s+i<xs.length by omega)]

/-- A bracket cutting strictly between consecutive positions contains each
occurrence at its true multiplicity, even if some positions are repeated. -/
theorem slice_multiplicity (xs : List ℝ) (sorted : xs.Pairwise (· ≤ ·)) {s m : ℕ}
    (hs : 0<s) (hf : s+m < xs.length) (t : ℝ)
    (hl : xs[s-1] < t) (hr : t < xs[s+m]) :
    CarrierParity.multiplicity t xs = CarrierParity.multiplicity t (slice xs s m) := by
  have absent1 : t ∉ xs.take s := by
    intro ht
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
    have h' : i<s := by simp at hi; omega
    simp only [List.getElem_take] at he
    have hmono : xs[i] ≤ xs[s-1] := by
      rcases eq_or_lt_of_le (show i≤s-1 by omega) with heq|hh
      · simp [heq]
      · exact sorted.rel_getElem_of_lt _ _ hh
    linarith
  have absent2 : t ∉ (xs.drop s).drop m := by
    rw [List.drop_drop]
    intro ht
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
    simp only [List.getElem_drop] at he
    have bound : s+m+i < xs.length := by simp only [List.length_drop] at hi; omega
    have hmono : xs[s+m] ≤ xs[s+m+i] := by
      cases i with
      | zero => simp
      | succ j => exact sorted.rel_getElem_of_lt _ _ (by omega)
    linarith
  have he : xs.take s ++ ((xs.drop s).take m ++ (xs.drop s).drop m) = xs := by simp
  calc
    CarrierParity.multiplicity t xs = CarrierParity.multiplicity t
      (xs.take s ++ ((xs.drop s).take m ++ (xs.drop s).drop m)) := congrArg _ he.symm
    _ = _ := by simp only [multiplicity_append,multiplicity_zero _ absent1,multiplicity_zero _ absent2,slice,zero_add,add_zero]

end W4Clusters
