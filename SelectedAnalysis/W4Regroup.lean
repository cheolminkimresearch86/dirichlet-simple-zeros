module

public import SelectedAnalysis.W4Clusters
public import SelectedAnalysis.W4Won
public import SelectedAnalysis.W4Row

public section

noncomputable section
open Set SelectedEnergy.Analytic W4Blocks W2Coeff
open scoped Classical Function
namespace W4Regroup

private theorem enum_sum {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    (∑ i : Fin s.card, f (s.orderEmbOfFin rfl i)) = ∑ i ∈ s, f i := by
  calc _ = ∑ x ∈ Finset.univ.map (s.orderEmbOfFin rfl).toEmbedding, f x := (Finset.sum_map _ _ _).symm
       _ = _ := by rw [Finset.map_orderEmbOfFin_univ]

variable {q J : ℕ} [NeZero q]

theorem rows_by_winner {M : Type*} [AddCommMonoid M] (d : Family q J) (j₀ : Fin J)
    (T R : ℝ) (f : Fin J → ℝ → M) :
    (∑ b : Fin (keptIndices d T R).card, f (winner d j₀ T R (W4Clusters.retainedId d T R b))
      (left d T R (W4Clusters.retainedId d T R b))) =
    ∑ j, ∑ i : Fin (W4Won.won d j₀ T R j).card, f j (W4Won.edges d j₀ T R j i) := by
  classical
  let S := keptIndices d T R
  let w := winner d j₀ T R
  let ell := left d T R
  have e0 : (∑ b : Fin S.card, f (w (W4Clusters.blockId S b)) (ell (W4Clusters.blockId S b))) =
       ∑ b ∈ S, f (w b) (ell b) := by
    simp_rw [W4Clusters.active_id]
    exact enum_sum S (fun b => f (w b) (ell b))
  apply e0.trans
  calc _ = ∑ j, ∑ i ∈ W4Won.won d j₀ T R j, f j (ell i) := by
          unfold W4Won.won
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          simp [w]
       _ = _ := Finset.sum_congr rfl fun j _ => (enum_sum _ (fun i => f j (ell i))).symm

private theorem list_length_as_sum (l : List ℝ) : (l.map (fun _ => (1:ℝ))).sum = (l.length:ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih,add_comm]

private theorem row_count (d : Family q J) (j : Fin J) (T u R : ℝ) :
    ((W4Row.row d j T u R).length:ℝ) = ∑ z ∈ (W2ComponentCount.zeros_finite d j T).toFinset,
       ((analyticOrderAt (d.χ j).LFunction z).toNat:ℝ) * (if cT T*z.im ∈ Ioc u (u+R) then 1 else 0) := by
  let S := (fun t : ℝ => cT T*t) ⁻¹' Ioc u (u+R)
  have h := W4Layout.sum_slots d j T S (fun _ => (1:ℝ))
  rw [list_length_as_sum] at h
  refine h.trans (Finset.sum_congr rfl fun z _ => ?_)
  by_cases hz : cT T*z.im ∈ Ioc u (u+R) <;> simp [hz,S,W4Layout.orderAt]

private theorem tag_sum {n : ℕ} (a : Fin n → ℝ) (R v : ℝ)
    (hd : Pairwise (Disjoint on W2Boundary.block a R)) :
    (∑ i, if v ∈ W2Boundary.block a R i then (1:ℝ) else 0) = W2Boundary.mask a R v := by
  classical
  by_cases h : ∃ i, v ∈ W2Boundary.block a R i
  · rw [W2Boundary.mask,if_pos h]
    obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i,if_pos hi]
    · intro k _ hki
      exact if_neg (fun hk => Set.disjoint_left.mp (hd hki) hk hi)
    · simp
  · rw [W2Boundary.mask,if_neg h]
    push_neg at h
    simp [h]

theorem won_count (d : Family q J) (j₀ j : Fin J) (T : ℝ) {R : ℝ} (hr : 0<R) :
    (∑ i : Fin (W4Won.won d j₀ T R j).card,
      ((W4Row.row d j T (W4Won.edges d j₀ T R j i) R).length:ℝ)) =
    ((W4Won.slots d j₀ j T R).length:ℝ) := by
  simp_rw [row_count]
  rw [Finset.sum_comm,W4Won.slot_count]
  apply Finset.sum_congr rfl
  intro z _
  rw [←Finset.mul_sum, ←tag_sum _ _ _ (W4Won.edges_disjoint d j₀ j T hr)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : cT T*z.im ∈ W2Boundary.block (W4Won.edges d j₀ T R j) R i
  · have hh : cT T*z.im ∈ Ioc (W4Won.edges d j₀ T R j i) (W4Won.edges d j₀ T R j i+R) := h
    simp [h,hh]
  · have hh : cT T*z.im ∉ Ioc (W4Won.edges d j₀ T R j i) (W4Won.edges d j₀ T R j i+R) := h
    simp [h,hh]

theorem layout_count (d : Family q J) (j₀ : Fin J) (T : ℝ) {R : ℝ} (hr : 0<R) :
    (SelectedEnergy.Finite.n (W4Clusters.layout d j₀ T R) : ℝ) =
    ∑ j, ((W4Won.slots d j₀ j T R).length : ℝ) := by
  rw [W4Clusters.actual_count,Nat.cast_sum]
  exact (rows_by_winner d j₀ T R (fun j u => ((W4Row.row d j T u R).length:ℝ))).trans
    (Finset.sum_congr rfl fun j _ => won_count d j₀ j T hr)

private theorem cost_as_square (l : List ℝ) (k : ℝ → ℝ) (c : ℝ) :
    W4Clusters.squareSum (fun i j => k (c*l[i]?.getD 0 - c*l[j]?.getD 0)) l.length = W4Row.pairCost l k c := by
  unfold W4Clusters.squareSum W4Row.pairCost
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [List.getElem?_eq_getElem, i.isLt,j.isLt]

theorem layout_energy (d : Family q J) (j₀ : Fin J) (T R : ℝ) (k : ℝ → ℝ) :
    SelectedEnergy.RealTransfer.energy
      (fun b i j => k (cT T * W4Clusters.actualOrd d j₀ T R b i - cT T * W4Clusters.actualOrd d j₀ T R b j))
      0 (W4Clusters.layout d j₀ T R) =
    ∑ j, ∑ i : Fin (W4Won.won d j₀ T R j).card,
      W4Row.pairCost (W4Row.row d j T (W4Won.edges d j₀ T R j i) R) k (cT T) := by
  rw [W4Clusters.actual_energy]
  apply Eq.trans _ (rows_by_winner d j₀ T R (fun j u => W4Row.pairCost (W4Row.row d j T u R) k (cT T)))
  apply Finset.sum_congr rfl
  intro b _
  exact cost_as_square _ _ _

end W4Regroup
