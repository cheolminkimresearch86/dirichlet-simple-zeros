module

public import SelectedEnergy.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace SelectedEnergy.RealTransfer
open SelectedEnergy.Finite

/-- Any finite family of disjoint brackets with an odd zero in each bracket
injects into the distinct odd sites. A shared boundary is fine for open brackets. -/
theorem disjoint_witness_count {α : Type*} {a : ℕ} (sites : Finset α)
    (bracket : Fin a → Set α)
    (disjoint : Pairwise fun i j => Disjoint (bracket i) (bracket j))
    (hit : ∀ i, ∃ x ∈ sites, x ∈ bracket i) : a ≤ sites.card := by
  classical
  choose z hz hb using hit
  let f (i : Fin a) : ↥sites := ⟨z i, hz i⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra hij
    have e : z i = z j := congrArg Subtype.val eq
    exact Set.disjoint_left.mp (disjoint hij) (hb i) (e.symm ▸ hb j)
  simpa using Fintype.card_le_of_injective f inj

def row (f : ℕ → ℝ) (b : ℕ) : ℝ := ∑ j ∈ Finset.range b, f j
theorem row_one (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (i b : ℕ) (hi : i < b) :
    f i ≤ row f b :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr hi)
theorem row_two (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (i j b : ℕ)
    (hi : i < b) (hj : j < b) (hne : i ≠ j) : f i + f j ≤ row f b := by
  classical
  have sub : ({i,j} : Finset ℕ) ⊆ Finset.range b := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_range.mpr hi
    · exact Finset.mem_range.mpr hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun t _ _ => hf t)
  simpa [hne,row] using h

def rows (f : ℕ → ℝ) (lo : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => f lo + rows f (lo+1) m

def close (k : ℕ → ℕ → ℝ) (lo m : ℕ) (d : ℝ) : Prop :=
  ∀ r, r < m/2 → d ≤ k (lo+2*r) (lo+2*r+1) ∧ d ≤ k (lo+2*r+1) (lo+2*r)

theorem cluster_energy (k : ℕ → ℕ → ℝ) (b : ℕ) (d : ℝ)
    (hn : ∀ i j, 0 ≤ k i j) (hd : ∀ i, i < b → 1 ≤ k i i) (lo m : ℕ)
    (fit : lo + m ≤ b) (hc : close k lo m d) :
    (m:ℝ) + (↑(m/2 : ℕ):ℝ)*(2*d) ≤ rows (fun i => row (k i) b) lo m := by
  match m with
  | 0 => simp [rows]
  | 1 =>
    have h := row_one (k lo) (hn lo) lo b (by omega)
    have h' := hd lo (by omega)
    simpa [rows] using h'.trans h
  | m+2 =>
    have h0 := row_two (k lo) (hn lo) lo (lo+1) b (by omega) (by omega) (by omega)
    have h1 := row_two (k (lo+1)) (hn _) (lo+1) lo b (by omega) (by omega) (by omega)
    have h2 := hd lo (by omega)
    have h3 := hd (lo+1) (by omega)
    have ⟨ha,hb⟩ := hc 0 (by omega)
    simp at ha hb
    have tail : close k (lo+2) m d := by
      intro r hr
      have h := hc (r+1) (by omega)
      have e : lo+2*(r+1) = lo+2+2*r := by omega
      simpa only [e] using h
    have ih := cluster_energy k b d hn hd (lo+2) m (by omega) tail
    have hhalf : (m+2)/2=m/2+1 := by omega
    simp only [rows, hhalf, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_mul, one_mul]
    rw [show lo+1+1 = lo+2 by omega]
    linarith
termination_by m

def closeList (k : ℕ → ℕ → ℝ) (d : ℝ) (lo : ℕ) : List ℕ → Prop
  | [] => True
  | m::ms => close k lo m d ∧ closeList k d (lo+m) ms

theorem rows_add (f : ℕ → ℝ) (lo m a : ℕ) :
    rows f lo (m+a) = rows f lo m + rows f (lo+m) a := by
  induction m generalizing lo with
  | zero => simp [rows]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [rows]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 m, add_assoc]

/-- Cut only the outer row range at cluster boundaries; every row retains all
columns of the block. -/
theorem block_energy (k : ℕ → ℕ → ℝ) (b : ℕ) (d : ℝ)
    (hn : ∀ i j, 0 ≤ k i j) (hd : ∀ i, i<b → 1≤k i i)
    (cs : List ℕ) (lo : ℕ) (fit : lo+count cs≤b) (hc : closeList k d lo cs) :
    (count cs:ℝ) + (pairs cs:ℝ)*(2*d) ≤ rows (fun i => row (k i) b) lo (count cs) := by
  induction cs generalizing lo with
  | nil => simp [count,pairs,sumList,rows]
  | cons m ms ih =>
    change lo+(m+count ms)≤b at fit
    have h1 := cluster_energy k b d hn hd lo m (by omega) hc.1
    have h2 := ih (lo+m) (by omega) hc.2
    change (↑(m+count ms):ℝ) + ↑(m/2+pairs ms)*(2*d) ≤ rows _ lo (m+count ms)
    rw [rows_add]
    push_cast
    linarith

abbrev Kernels := ℕ → ℕ → ℕ → ℝ
def admissible (K : Kernels) (d : ℝ) (idx : ℕ) : Layout → Prop
  | [] => True
  | cs::bs => (∀ i, i<count cs → 1 ≤ K idx i i) ∧
       closeList (K idx) d 0 cs ∧ admissible K d (idx+1) bs

/-- Full ordered square sum on each block, including self terms. -/
def energy (K : Kernels) (idx : ℕ) : Layout → ℝ
  | [] => 0
  | cs::bs => rows (fun i => row (K idx i) (count cs)) 0 (count cs) + energy K (idx+1) bs

theorem selected_energy (K : Kernels) (d : ℝ) (bs : Layout) (idx : ℕ)
    (hn : ∀ b i j, 0≤K b i j) (h : admissible K d idx bs) :
    (n bs:ℝ) + (P bs:ℝ)*(2*d) ≤ energy K idx bs := by
  induction bs generalizing idx with
  | nil => simp [n,P,sumList,energy]
  | cons cs bs ih =>
    have h1 := block_energy (K idx) (count cs) d (hn idx) h.1 cs 0 (by omega) h.2.1
    have h2 := ih (idx+1) h.2.2
    change (↑(count cs + n bs):ℝ) + ↑(pairs cs + P bs)*(2*d) ≤ _ + _
    push_cast
    linarith

theorem finite_transfer {α : Type*} (bs : Layout) (K : Kernels) (err : ℝ)
    (sites : Finset α) (bracket : Fin (internal bs) → Set α)
    (disjoint : Pairwise fun i j => Disjoint (bracket i) (bracket j))
    (hit : ∀ i, ∃ x ∈ sites, x ∈ bracket i)
    (hn : ∀ b i j, 0≤K b i j) (h : admissible K (1-err) 0 bs) :
    2*(n bs:ℝ) - energy K 0 bs - 2*(bs.length:ℝ) - 2*(P bs:ℝ)*err ≤ (sites.card:ℝ) := by
  have hs := selected_energy K (1-err) bs 0 hn h
  have hw := disjoint_witness_count sites bracket disjoint hit
  have hc := retained_count bs
  have hN : (n bs : ℝ) ≤ (sites.card : ℝ) + 2*(P bs:ℝ) + 2*(bs.length:ℝ) := by
    exact_mod_cast (show n bs ≤ sites.card + 2*P bs + 2*bs.length by omega)
  linarith

def shortGaps (x : ℕ → ℝ) (tau : ℝ) (lo : ℕ) : List ℕ → Prop
  | [] => True
  | m::ms => (∀ r, r<m/2 → |x (lo+2*r) - x (lo+2*r+1)| ≤ tau) ∧
      shortGaps x tau (lo+m) ms

theorem short_closeList (x : ℕ → ℝ) (k : ℝ → ℝ) (d tau : ℝ)
    (hk : ∀ t, |t|≤tau → d≤k t) (cs : List ℕ) (lo : ℕ) (hs : shortGaps x tau lo cs) :
    closeList (fun i j => k (x i-x j)) d lo cs := by
  induction cs generalizing lo with
  | nil => trivial
  | cons m ms ih =>
    constructor
    · intro r hr
      exact ⟨hk _ (hs.1 r hr),hk _ (by rw [abs_sub_comm]; exact hs.1 r hr)⟩
    · exact ih _ hs.2

def gaps (x : ℕ → ℕ → ℝ) (tau : ℝ) (idx : ℕ) : Layout → Prop
  | [] => True
  | cs::bs => shortGaps (x idx) tau 0 cs ∧ gaps x tau (idx+1) bs

theorem admissible_of_gaps (x : ℕ → ℕ → ℝ) (k : ℝ → ℝ) (tau d : ℝ)
    (h0 : k 0 = 1) (hk : ∀ t, |t|≤tau → d≤k t) (bs : Layout) (idx : ℕ)
    (hs : gaps x tau idx bs) :
    admissible (fun b i j => k (x b i - x b j)) d idx bs := by
  induction bs generalizing idx with
  | nil => trivial
  | cons cs bs ih =>
    refine ⟨?_,short_closeList _ k d tau hk cs 0 hs.1,ih _ hs.2⟩
    intro i hi
    simp [h0]

/-- The finite formula for an actual real-valued kernel. Positions need not be
injective; coincident zero occurrences still have distinct integer labels. -/
theorem kernel_transfer {α : Type*} (bs : Layout) (x : ℕ → ℕ → ℝ) (k : ℝ → ℝ)
    (tau err : ℝ) (h0 : k 0 = 1) (hn : ∀ t, 0≤k t)
    (hk : ∀ t, |t|≤tau → 1-err≤k t) (hs : gaps x tau 0 bs)
    (sites : Finset α) (bracket : Fin (internal bs) → Set α)
    (disjoint : Pairwise fun i j => Disjoint (bracket i) (bracket j))
    (hit : ∀ i, ∃ t ∈ sites, t ∈ bracket i) :
    2*(n bs:ℝ) - energy (fun b i j => k (x b i-x b j)) 0 bs -
      2*(bs.length:ℝ) - 2*(P bs:ℝ)*err ≤ (sites.card:ℝ) :=
  finite_transfer bs _ err sites bracket disjoint hit (fun _ _ _ => hn _)
    (admissible_of_gaps x k tau (1-err) h0 hk bs 0 hs)

/-- The shrinking-gap credit follows from continuity at zero of the fixed kernel. -/
theorem short_kernel_credit (k : ℝ → ℝ) (h0 : k 0 = 1) (hc : ContinuousAt k 0)
    (err : ℝ) (herr : 0 < err) :
    ∃ tau > (0 : ℝ), ∀ t : ℝ, |t|≤tau → 1-err≤k t := by
  obtain ⟨delta,hdelta,h⟩ := Metric.continuousAt_iff.mp hc err herr
  refine ⟨delta/2, by linarith, ?_⟩
  intro t ht
  have d : dist t 0 < delta := by rw [Real.dist_eq,sub_zero]; linarith
  have v := h d
  rw [Real.dist_eq,h0] at v
  linarith [(abs_lt.mp v).1]

#print axioms short_kernel_credit
#print axioms disjoint_witness_count
#print axioms selected_energy
#print axioms finite_transfer
#print axioms admissible_of_gaps
#print axioms kernel_transfer
end SelectedEnergy.RealTransfer
