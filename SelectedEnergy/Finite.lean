module

public import Lean

@[expose] public section

/-! Finite selected-energy transfer. Occurrences have local indices, not just
ordinate values; a kernel may take the same value on distinct indices. -/
namespace SelectedEnergy.Finite

/-- Slots of the greedy adjacent matching are (edge number, endpoint). -/
def endpoint (m : Nat) (r : Fin (m / 2)) (right : Bool) : Fin m :=
  ⟨2 * r.val + (if right then 1 else 0), by
    have := r.isLt
    cases right <;> simp <;> omega⟩

theorem endpoint_injective (m : Nat) (i j : Fin (m/2)) (s t : Bool)
    (h : endpoint m i s = endpoint m j t) : i = j ∧ s = t := by
  have eqv := congrArg Fin.val h
  cases s <;> cases t <;>
    simp [endpoint] at eqv ⊢ <;> first | omega | exact Fin.ext (by omega)

/-- Enumerating Fin (m/2) gives exactly floor(m/2) edges. -/
def matching (m : Nat) : List (Nat × Nat) :=
  (List.range (m/2)).map (fun r => (2*r, 2*r+1))

theorem matching_length (m : Nat) : (matching m).length = m/2 := by
  simp [matching]

theorem matching_edges (m x y : Nat) :
    (x,y) ∈ matching m ↔ ∃ r : Fin (m/2),
       x = (endpoint m r false).val ∧ y = (endpoint m r true).val := by
  simp only [matching, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, hx, hy⟩
    exact ⟨⟨r,hr⟩, by simpa [endpoint] using hx.symm, by simpa [endpoint] using hy.symm⟩
  · rintro ⟨r, hx, hy⟩
    exact ⟨r.val,r.isLt, by simpa [endpoint] using hx.symm, by simpa [endpoint] using hy.symm⟩

/-- One block is a list of cluster sizes; the full layout is a list of blocks. -/
abbrev Layout := List (List Nat)
def sumList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => f a + sumList f xs
def count (cs : List Nat) := sumList id cs
def pairs (cs : List Nat) := sumList (fun m => m/2) cs
def odds (cs : List Nat) := sumList (fun m => m%2) cs
def inside (cs : List Nat) := odds cs.tail.dropLast

theorem odds_filter (cs : List Nat) :
    odds cs = (cs.filter (fun m => m%2 == 1)).length := by
  induction cs with
  | nil => rfl
  | cons m cs ih =>
    by_cases h : m%2 = 1
    · simp [odds, sumList, List.filter, h] at ih ⊢
      omega
    · have hz : m%2 = 0 := by omega
      simp [odds, sumList, List.filter, hz] at ih ⊢
      omega

theorem count_split (cs : List Nat) : count cs = 2*pairs cs + odds cs := by
  induction cs with
  | nil => rfl
  | cons m cs ih => simp [count, pairs, odds, sumList] at ih ⊢; omega

theorem odd_dropLast (cs : List Nat) : odds cs ≤ odds cs.dropLast + 1 := by
  induction cs with
  | nil => decide
  | cons m cs ih =>
    cases cs with
    | nil => simp [odds, sumList, List.dropLast]; omega
    | cons b bs =>
      simp [List.dropLast, odds, sumList] at ih ⊢
      omega

theorem endpoint_budget (cs : List Nat) : odds cs ≤ inside cs + 2 := by
  cases cs with
  | nil => decide
  | cons m cs =>
    have h := odd_dropLast cs
    change m%2 + odds cs ≤ odds cs.dropLast + 2
    omega

def n (bs : Layout) := sumList count bs
def P (bs : Layout) := sumList pairs bs
def oddTotal (bs : Layout) := sumList odds bs
def internal (bs : Layout) := sumList inside bs

theorem parity (bs : Layout) : n bs - 2*P bs = oddTotal bs := by
  suffices h : n bs = 2*P bs + oddTotal bs by omega
  induction bs with
  | nil => rfl
  | cons cs bs ih =>
    have h := count_split cs
    change count cs + n bs = 2*(pairs cs + P bs) + (odds cs + oddTotal bs)
    omega

theorem retained_count (bs : Layout) : n bs ≤ internal bs + 2*P bs + 2*bs.length := by
  induction bs with
  | nil => decide
  | cons cs bs ih =>
    have h := count_split cs
    have h' := endpoint_budget cs
    change count cs + n bs ≤ (inside cs + internal bs) +
      2*(pairs cs + P bs) + 2*(bs.length+1)
    omega

/-- Rank of the distinct odd zero in the bracket, in increasing ordinate order.
    Analytic existence in each internal odd bracket is a separate obligation. -/
structure WitnessRanks (a O : Nat) where
  rank : Nat → Nat
  bounded : ∀ i, i < a → rank i < O
  ordered : ∀ i, i+1 < a → rank i < rank (i+1)

theorem witness_count {a O : Nat} (w : WitnessRanks a O) : a ≤ O := by
  have aux : ∀ i, i < a → i ≤ w.rank i := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro hi
      have hu := ih (by omega)
      have hv := w.ordered i hi
      omega
  cases a with
  | zero => omega
  | succ k =>
    have hl := aux k (by omega)
    have hr := w.bounded k (by omega)
    omega

theorem bracket_transfer (bs : Layout) {O : Nat} (w : WitnessRanks (internal bs) O) :
    n bs ≤ O + 2*P bs + 2*bs.length := by
  have := witness_count w
  have := retained_count bs
  omega

/-- Sum of the first b entries of a column-indexed row. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b+1 => sumTo f b + f b

theorem one_le_row (f : Nat → Nat) (i b : Nat) (hi : i < b) : f i ≤ sumTo f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : i = b
    · subst i; simp [sumTo]
    · have := ih (by omega)
      simp only [sumTo]; omega

theorem two_le_row (f : Nat → Nat) (i j b : Nat)
    (hi : i < b) (hj : j < b) (hne : i ≠ j) : f i + f j ≤ sumTo f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [sumTo]
    by_cases e : i = b
    · subst i
      have := one_le_row f j b (by omega)
      omega
    · by_cases e' : j = b
      · subst j
        have := one_le_row f i b (by omega)
        omega
      · have := ih (by omega) (by omega)
        omega

def sumFrom (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => f lo + sumFrom f (lo+1) m

def close (k : Nat → Nat → Nat) (lo m d : Nat) : Prop :=
  ∀ r, r < m/2 →
    d ≤ k (lo+2*r) (lo+2*r+1) ∧ d ≤ k (lo+2*r+1) (lo+2*r)

theorem cluster_energy (k : Nat → Nat → Nat) (b diag d : Nat)
    (hd : ∀ i, i < b → diag ≤ k i i) (lo m : Nat)
    (fit : lo + m ≤ b) (hc : close k lo m d) :
    m*diag + (m/2)*(2*d) ≤ sumFrom (fun i => sumTo (k i) b) lo m := by
  match m with
  | 0 => simp [sumFrom]
  | 1 =>
    have h := one_le_row (k lo) lo b (by omega)
    have h' := hd lo (by omega)
    simp [sumFrom]; omega
  | m+2 =>
    have h0 := two_le_row (k lo) lo (lo+1) b (by omega) (by omega) (by omega)
    have h1 := two_le_row (k (lo+1)) (lo+1) lo b (by omega) (by omega) (by omega)
    have h2 := hd lo (by omega)
    have h3 := hd (lo+1) (by omega)
    have ⟨ha, hb⟩ := hc 0 (by omega)
    simp at ha hb
    have tail : close k (lo+2) m d := by
      intro r hr
      have h := hc (r+1) (by omega)
      have e : lo + 2*(r+1) = lo+2+2*r := by omega
      simpa only [e] using h
    have ih := cluster_energy k b diag d hd (lo+2) m (by omega) tail
    have hhalf : (m+2)/2=m/2+1 := by omega
    simp only [sumFrom, hhalf, Nat.add_mul, Nat.one_mul]
    rw [show lo+1+1 = lo+2 by omega]
    omega
termination_by m

def closeList (k : Nat → Nat → Nat) (d lo : Nat) : List Nat → Prop
  | [] => True
  | m::ms => close k lo m d ∧ closeList k d (lo+m) ms

/-- Cluster boundaries partition the rows; every row uses ALL b columns of its
block, including all cross-cluster pairs and both orientations. -/
def energyRows (k : Nat → Nat → Nat) (b lo : Nat) : List Nat → Nat
  | [] => 0
  | m::ms => sumFrom (fun i => sumTo (k i) b) lo m + energyRows k b (lo+m) ms

theorem sumFrom_add (f : Nat → Nat) (lo m a : Nat) :
    sumFrom f lo (m+a) = sumFrom f lo m + sumFrom f (lo+m) a := by
  induction m generalizing lo with
  | zero => simp [sumFrom]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [sumFrom]
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 m]

theorem energyRows_eq (k : Nat → Nat → Nat) (b lo : Nat) (cs : List Nat) :
    energyRows k b lo cs = sumFrom (fun i => sumTo (k i) b) lo (count cs) := by
  induction cs generalizing lo with
  | nil => rfl
  | cons m ms ih =>
    change _ + energyRows k b (lo+m) ms = sumFrom _ lo (m+count ms)
    rw [ih, sumFrom_add]

theorem block_energy (k : Nat → Nat → Nat) (b diag d : Nat)
    (hd : ∀ i, i<b → diag≤k i i) (cs : List Nat) (lo : Nat)
    (fit : lo+count cs≤b) (hc : closeList k d lo cs) :
    count cs *diag + pairs cs*(2*d) ≤ energyRows k b lo cs := by
  induction cs generalizing lo with
  | nil => simp [count, pairs, sumList, energyRows]
  | cons m ms ih =>
    change lo+(m+count ms)≤b at fit
    have h1 := cluster_energy k b diag d hd lo m (by omega) hc.1
    have h2 := ih (lo+m) (by omega) hc.2
    change (m+count ms)*diag + (m/2+pairs ms)*(2*d) ≤ _ + _
    simp only [Nat.add_mul]
    omega

/-- One kernel may be supplied per block; its arguments are occurrence indices. -/
abbrev Kernels := Nat → Nat → Nat → Nat
def admissible (K : Kernels) (diag d idx : Nat) : Layout → Prop
  | [] => True
  | cs::bs => (∀ i, i<count cs → diag ≤ K idx i i) ∧
       closeList (K idx) d 0 cs ∧ admissible K diag d (idx+1) bs

def energy (K : Kernels) (idx : Nat) : Layout → Nat
  | [] => 0
  | cs::bs => energyRows (K idx) (count cs) 0 cs + energy K (idx+1) bs

theorem selected_energy (K : Kernels) (diag d : Nat) (bs : Layout) (idx : Nat)
    (h : admissible K diag d idx bs) :
    n bs*diag + P bs*(2*d) ≤ energy K idx bs := by
  induction bs generalizing idx with
  | nil => simp [n,P,sumList,energy]
  | cons cs bs ih =>
    have h1 := block_energy (K idx) (count cs) diag d h.1 cs 0 (by omega) h.2.1
    have h2 := ih (idx+1) h.2.2
    change (count cs + n bs)*diag + (pairs cs + P bs)*(2*d) ≤ _ + _
    simp only [Nat.add_mul]
    omega

/-- Homogeneous, denominator-cleared finite version. diag is the unit weight;
err controls the shortfall of ONE oriented matched entry. -/
theorem finite_transfer (bs : Layout) (K : Kernels) (diag d err O : Nat)
    (h : admissible K diag d 0 bs) (hd : diag ≤ d+err)
    (w : WitnessRanks (internal bs) O) :
    (2*n bs)*diag ≤ energy K 0 bs + (O+2*bs.length)*diag + P bs*(2*err) := by
  have h1 := selected_energy K diag d bs 0 h
  have h2 := Nat.mul_le_mul_right diag (bracket_transfer bs w)
  have h3 := Nat.mul_le_mul_left (P bs*2) hd
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at h1 h2 h3 ⊢
  have eq : P bs*(2*diag) = 2*(P bs*diag) := by rw [← Nat.mul_assoc, Nat.mul_comm (P bs) 2, Nat.mul_assoc]
  omega

#print axioms endpoint_injective
#print axioms matching_length
#print axioms matching_edges
#print axioms odds_filter
#print axioms parity
#print axioms endpoint_budget
#print axioms retained_count
#print axioms bracket_transfer
#print axioms cluster_energy
#print axioms energyRows_eq
#print axioms block_energy
#print axioms selected_energy
#print axioms finite_transfer

end SelectedEnergy.Finite
