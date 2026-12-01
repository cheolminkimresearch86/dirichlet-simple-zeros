module

public import SelectedAnalysis.W4LayoutArray
public import SelectedAnalysis.W4BlockWinner

@[expose] public section

noncomputable section
open Set SelectedEnergy.Analytic SelectedEnergy.Finite SelectedEnergy.RealTransfer
open W2Blocks W2Coeff

namespace W4Clusters

/-- Positive consecutive runs, cut precisely at gaps larger than the
threshold. Coordinates are indexed by occurrence, including coincident roots. -/
def Runs (x : ℕ → ℝ) (τ : ℝ) (i : ℕ) : List ℕ → Prop
  | [] => True
  | m :: ms => 0 < m ∧
      (∀ r, r+1 < m → |x (i+r) - x (i+r+1)| ≤ τ) ∧
      (ms ≠ [] → τ < |x (i+m-1) - x (i+m)|) ∧
      Runs x τ (i+m) ms

/-- A finite scan of the exact indexed array, starting at i. -/
def partition (x : ℕ → ℝ) (τ : ℝ) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    match partition x τ (i+1) n with
    | [] => [1]
    | m :: ms =>
      if |x i - x (i+1)| ≤ τ then (m+1) :: ms else 1 :: m :: ms

theorem partition_spec (x : ℕ → ℝ) (τ : ℝ) (i n : ℕ) :
    count (partition x τ i n) = n ∧ Runs x τ i (partition x τ i n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    obtain ⟨hc, hs⟩ := ih (i+1)
    cases eq : partition x τ (i+1) n with
    | nil =>
      rw [eq] at hc hs
      change 0 = n at hc
      subst n
      simp [partition, Runs, count, sumList]
    | cons m ms =>
      rw [eq] at hc hs
      change m + count ms = n at hc
      obtain ⟨hm, hinside, hbound, htail⟩ := hs
      simp only [partition,eq]
      by_cases h : |x i - x (i+1)| ≤ τ
      · rw [ite_eq_left h]
        refine ⟨?_, by omega, ?_, ?_, ?_⟩
        · change m+1+count ms=n+1
          omega
        · intro r hr
          cases r with
          | zero => simpa using h
          | succ r =>
            have e : i+(r+1) = i+1+r := by omega
            rw [e]
            exact hinside r (by omega)
        · intro hne
          simpa only [show i+(m+1)=i+1+m by omega] using hbound hne
        · simpa only [show i+(m+1)=i+1+m by omega] using htail
      · rw [ite_eq_right h]
        refine ⟨?_, by decide, ?_, ?_, ?_⟩
        · change 1+(m+count ms)=n+1
          omega
        · intro r hr
          omega
        · intro _
          simpa using lt_of_not_ge h
        · exact ⟨hm,hinside,hbound,htail⟩

theorem runs_short {x : ℕ → ℝ} {τ : ℝ} (i : ℕ) (cs : List ℕ)
    (hs : Runs x τ i cs) : shortGaps x τ i cs := by
  induction cs generalizing i with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨_,hgap,_,ht⟩ := hs
    exact ⟨fun r hr => hgap (2*r) (by omega),ih _ ht⟩

/-- Physical coordinates for the actual winner's normalized grid block. -/
def physicalBlock {q J : ℕ} [NeZero q] (d : Family q J) (T R : ℝ) (b : ℕ) : Set ℝ :=
  (fun t => cT T*t) ⁻¹' W2Selection.block (W4Blocks.left d T R b) R

def slots {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    (T R : ℝ) (b : ℕ) : List ℝ :=
  W4Layout.ordinates d (W4Blocks.winner d j₀ T R b) T (physicalBlock d T R b)

def ord {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    (T R : ℝ) (b i : ℕ) : ℝ := (slots d j₀ T R b)[i]?.getD 0

def sizes {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    (T R : ℝ) (b : ℕ) : List ℕ :=
  partition (fun i => cT T*ord d j₀ T R b i) (tau T) 0 (slots d j₀ T R b).length

theorem actual_spec {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J) (T R : ℝ) (b : ℕ) :
    count (sizes d j₀ T R b) = (slots d j₀ T R b).length ∧
    Runs (fun i => cT T*ord d j₀ T R b i) (tau T) 0 (sizes d j₀ T R b) :=
  partition_spec _ _ _ _


/-- Enumerate the retained finite set in increasing original grid index.
The extension outside its card is unused by all layout operations. -/
def blockId (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem active_id (S : Finset ℕ) (i : Fin S.card) :
    blockId S i = S.orderEmbOfFin rfl i := by simp [blockId,i.isLt]

def makeLayout (f : ℕ → List ℕ) (i : ℕ) : ℕ → Layout
  | 0 => []
  | m+1 => f i :: makeLayout f (i+1) m

theorem make_length (f : ℕ → List ℕ) (i m : ℕ) : (makeLayout f i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [makeLayout,ih]

theorem make_count (f : ℕ → List ℕ) (i m : ℕ) :
    n (makeLayout f i m) = ∑ t : Fin m, count (f (i+t)) := by
  induction m generalizing i with
  | zero => simp [makeLayout,n,sumList]
  | succ m ih =>
    change count (f i) + n (makeLayout f (i+1) m) = _
    rw [ih,Fin.sum_univ_succ]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem make_gaps (f : ℕ → List ℕ) (x : ℕ → ℕ → ℝ) (τ : ℝ)
    (hf : ∀ z, shortGaps (x z) τ 0 (f z)) (i m : ℕ) :
    gaps x τ i (makeLayout f i m) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact ⟨hf i,ih _⟩

theorem rows_as_sum (f : ℕ → ℝ) (i m : ℕ) :
    rows f i m = ∑ t : Fin m, f (i+t) := by
  induction m generalizing i with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows,ih,Fin.sum_univ_succ]
    simp [Nat.add_assoc,Nat.add_comm 1]

def squareSum (K : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, K i j

theorem make_energy (f : ℕ → List ℕ) (K : SelectedEnergy.RealTransfer.Kernels) (i m : ℕ) :
    SelectedEnergy.RealTransfer.energy K i (makeLayout f i m) =
    ∑ b : Fin m, squareSum (K (i+b)) (count (f (i+b))) := by
  induction m generalizing i with
  | zero => simp [makeLayout,SelectedEnergy.RealTransfer.energy]
  | succ m ih =>
    rw [makeLayout,SelectedEnergy.RealTransfer.energy,rows_as_sum,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.add_zero,Nat.zero_add,Fin.val_succ]
    congr 1
    · exact Fin.sum_univ_eq_sum_range (fun j : ℕ => SelectedEnergy.RealTransfer.row (K i j) (count (f i))) (count (f i))
    · apply Finset.sum_congr rfl
      intro b _
      rw [show i+1+(b:ℕ)=i+((b:ℕ)+1) by omega]

section
variable {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J) (T R : ℝ)

abbrev kept := W4Blocks.keptIndices d T R
abbrev retainedId := blockId (kept d T R)
abbrev rowsizes (i : ℕ) := sizes d j₀ T R (retainedId d T R i)
abbrev actualOrd (i : ℕ) := ord d j₀ T R (retainedId d T R i)
abbrev layout := makeLayout (rowsizes d j₀ T R) 0 (kept d T R).card

theorem actual_length : (layout d j₀ T R).length = (kept d T R).card := make_length _ _ _

theorem actual_count : n (layout d j₀ T R) =
    ∑ b : Fin (kept d T R).card, (slots d j₀ T R (retainedId d T R b)).length := by
  rw [layout,make_count]
  exact Finset.sum_congr rfl fun b _ => by simpa using (actual_spec d j₀ T R (retainedId d T R b)).1

theorem actual_gaps :
    gaps (fun b i => cT T * actualOrd d j₀ T R b i) (tau T) 0 (layout d j₀ T R) := by
  apply make_gaps
  intro b
  exact runs_short _ _ (actual_spec d j₀ T R _).2

/-- The same list on both axes, including every occurrence on the diagonal. -/
theorem actual_energy (K : ℝ → ℝ) :
    SelectedEnergy.RealTransfer.energy (fun b i j => K (cT T * actualOrd d j₀ T R b i -
                             cT T * actualOrd d j₀ T R b j)) 0 (layout d j₀ T R) =
    ∑ b : Fin (kept d T R).card, squareSum
      (fun i j => K (cT T * actualOrd d j₀ T R b i - cT T * actualOrd d j₀ T R b j))
      (slots d j₀ T R (retainedId d T R b)).length := by
  rw [layout,make_energy]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro b _
  change squareSum _ (count (sizes d j₀ T R (retainedId d T R b))) = _
  rw [(actual_spec d j₀ T R (retainedId d T R b)).1]

theorem actual_length_bound (hr : 0 < R) (hv : R ≤ W2Selection.V T) :
    ((layout d j₀ T R).length : ℝ) ≤ W2Selection.V T / R := by
  rw [actual_length]
  exact W4Blocks.card_bound d hr hv

end
end W4Clusters
