module

public import SelectedAnalysis.W4WindowFromRoots
public import SelectedAnalysis.W4WindowBudgets

public section

noncomputable section
open scoped BigOperators Topology
open Set MeasureTheory Filter SelectedEnergy.Analytic W2Selection W2Coeff

namespace W7Filter

private theorem finite_cs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) s (fun _ => (1:ℝ)) f

/-- A finite partition by labels charges every occurrence in its own fibre, with multiplicity. -/
theorem bin_energy {n M : ℕ} (bin : Fin n → Fin M) (e : Fin n → Fin n → ℝ)
    (he : ∀ i j, 0 ≤ e i j) (hbin : ∀ i j, bin i = bin j → 1/2 ≤ e i j) :
    (n:ℝ)^2 ≤ 2*(M:ℝ)*(∑ i, ∑ j, e i j) := by
  classical
  let a (b : Fin M) (i : Fin n) : ℝ := if b = bin i then 1 else 0
  have split : (∑ b, ∑ i, a b i) = (n:ℝ) := by rw [Finset.sum_comm]; simp [a]
  have point (i j : Fin n) : (∑ b, a b i * a b j) ≤ 2*e i j := by
    by_cases h : bin i = bin j
    · have hh := hbin i j h
      simp only [a,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,h]
      linarith
    · simp [a,Ne.symm h]
      exact he i j
  have ebound : (∑ b, (∑ i, a b i)^2) ≤ 2*(∑ i, ∑ j, e i j) := by
    calc _ = ∑ b, ∑ i, ∑ j, a b i * a b j := by
            apply Finset.sum_congr rfl; intro b _
            rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
         _ = ∑ i, ∑ j, ∑ b, a b i * a b j := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
         _ ≤ ∑ i, ∑ j, 2*e i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j
         _ = _ := by simp only [←Finset.mul_sum]
  have cs := finite_cs Finset.univ (fun b => ∑ i, a b i)
  rw [split] at cs
  simp only [Finset.card_univ, Fintype.card_fin] at cs
  exact cs.trans ((mul_le_mul_of_nonneg_left ebound (Nat.cast_nonneg M)).trans_eq (by ring))

/-- Work with the scaled ordinates in a whole width R row. The number of bins depends
only on R and the kernel. The right endpoint is included in the final bin. -/
theorem row_coercivity (k : ℝ → ℝ) (hk : ContinuousAt k 0) (hk0 : k 0 = 1)
    (hn : ∀ x, 0 ≤ k x) (R : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (x : Fin n → ℝ) (l : ℝ),
      (∀ i, x i ∈ Icc l (l+R)) →
      (n:ℝ)^2 ≤ 2*(M:ℝ)*∑ i, ∑ j, k (x i - x j) := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hk (1/2) (by norm_num)
  refine ⟨⌊R/δ⌋₊+1,by omega,?_⟩
  intro n x l hx
  let u (i : Fin n) := (x i-l)/δ
  have hpos i : 0 ≤ u i := div_nonneg (sub_nonneg.mpr (hx i).1) hδ.le
  let bin (i : Fin n) : Fin (⌊R/δ⌋₊+1) :=
    ⟨⌊u i⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(hx i).2]) hδ.le))⟩
  apply bin_energy bin _ (fun i j => hn _) 
  intro i j eq
  have same : ⌊u i⌋₊ = ⌊u j⌋₊ := congrArg Fin.val eq
  have li := Nat.floor_le (hpos i)
  have lj := Nat.floor_le (hpos j)
  have ui := Nat.lt_floor_add_one (u i)
  have uj := Nat.lt_floor_add_one (u j)
  rw [same] at li ui
  have h1 : u i-u j < 1 := by linarith
  have h2 : u j-u i < 1 := by linarith
  dsimp [u] at h1 h2
  rw [←sub_div,div_lt_iff₀ hδ] at h1 h2
  have hh := hcont (show dist (x i-x j) 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,hk0,abs_lt] at hh
  linarith [hh.1]

/-- R5 on actual slots and the actual pair cost. S can be any discarded subfamily
of the Work 6 grid. There is no hypothesis on the number of distinct ordinates. -/
theorem actual_lost_slots {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    (k : ℝ → ℝ) (hk : ContinuousAt k 0) (hk0 : k 0 = 1) (hn : ∀ x, 0 ≤ k x)
    (R : ℝ) : ∃ M : ℕ, 0 < M ∧ ∀ T : ℝ, ∀ S K : Finset ℕ, S ⊆ K →
    (∑ b ∈ S, ((W4Clusters.slots d j₀ T R b).length:ℝ)) ≤ Real.sqrt
      (2*(M:ℝ)*S.card * ∑ b ∈ K,
        W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T)) := by
  obtain ⟨M,hM,hrow⟩ := row_coercivity k hk hk0 hn R
  refine ⟨M,hM,?_⟩
  intro T S K hS
  let slots := W4Clusters.slots d j₀ T R
  let cost (b : ℕ) := W4Row.pairCost (slots b) k (cT T)
  have hcost b : 0 ≤ cost b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn _
  have each (b : ℕ) : ((slots b).length:ℝ)^2 ≤ 2*(M:ℝ)*cost b := by
    apply hrow _ (fun (i : Fin (slots b).length) => cT T * (slots b)[i.val]) (W4Blocks.left d T R b)
    intro i
    have hu := (W4Clusters.ord_in d j₀ T R b i.val i.isLt).1
    rw [W4Clusters.ord_spec d j₀ T R b i.val i.isLt] at hu
    exact ⟨hu.1.le,hu.2⟩
  have cs := finite_cs S (fun b => ((slots b).length:ℝ))
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) hS (fun i _ _ => hcost i)
  apply Real.le_sqrt_of_sq_le
  calc _ ≤ _ := cs
       _ ≤ (S.card:ℝ) * ∑ b ∈ S, (2*(M:ℝ)*cost b) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b _ => each b) (Nat.cast_nonneg _)
       _ = 2*(M:ℝ)*S.card * ∑ b ∈ S, cost b := by rw [←Finset.mul_sum]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left sub (by positivity)

/-- An anchor with simultaneous quarter-error and a quarter-oscillation estimate
gives the claimed three-halves error across the original kept cell. -/
theorem retained_error {q J : ℕ} [NeZero q] {d : Family q J} {T R : ℝ} {i : ℕ}
    (hi : i ∈ W4Blocks.keptIndices d T R)
    (Y : Fin J → ℝ → ℝ)
    (anchor : ∃ z ∈ block (W4Blocks.left d T R i) R, ∀ j,
        |Y j z-proxy (d.χ j) T z| ≤ eps T/4)
    (var : ∀ j x y, x ∈ Icc (W4Blocks.left d T R i) (W4Blocks.left d T R i+R) →
       y ∈ Icc (W4Blocks.left d T R i) (W4Blocks.left d T R i+R) → |Y j x-Y j y| ≤ eps T/4) :
    ∀ v ∈ Icc (W4Blocks.left d T R i) (W4Blocks.left d T R i+R), ∀ j,
      |Y j v - proxy (d.χ j) T v| ≤ 3*eps T/2 := by
  classical
  obtain ⟨z,hz,herror⟩ := anchor
  obtain ⟨his,hnot⟩ := Finset.mem_sdiff.mp hi
  have smooth : i ∈ W4Blocks.indices T R \ rough d T (W4Blocks.indices T R) (W4Blocks.left d T R) R :=
    Finset.mem_sdiff.mpr ⟨his,fun h => hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))⟩
  intro v hv j
  have a := abs_le.mp (herror j)
  have b := abs_le.mp (var j v z hv (Ioc_subset_Icc_self hz))
  have c := abs_le.mp (smooth_retained smooth j hv (Ioc_subset_Icc_self hz))
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]

end W7Filter
