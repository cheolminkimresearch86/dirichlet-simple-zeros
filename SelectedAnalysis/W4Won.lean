module

public import SelectedAnalysis.W4BlockWinner
public import SelectedAnalysis.W4LayoutArray
public import SelectedAnalysis.W2Boundary

@[expose] public section

noncomputable section
open Set Filter MeasureTheory SelectedEnergy.Analytic W2Selection W4Blocks W2Coeff
open scoped Topology Classical Function
namespace W4Won
variable {q J : ℕ} [NeZero q]

def won (d : Family q J) (j₀ : Fin J) (T R : ℝ) (j : Fin J) :=
  (keptIndices d T R).filter fun i => winner d j₀ T R i = j

def edges (d : Family q J) (j₀ : Fin J) (T R : ℝ) (j : Fin J) :
    Fin (won d j₀ T R j).card → ℝ :=
  fun h => left d T R (((won d j₀ T R j).orderIsoOfFin rfl h).val)

theorem edges_disjoint (d : Family q J) (j₀ j : Fin J) (T : ℝ) {R : ℝ} (hr : 0<R) :
    Pairwise (Disjoint on W2Boundary.block (edges d j₀ T R j) R) := by
  let e := (won d j₀ T R j).orderIsoOfFin rfl
  have inside (k) : (e k).val ∈ indices T R :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (e k).property).1).1
  intro i k hik
  apply grid_disjoint d T hr (inside i) (inside k)
  intro h
  exact hik (e.injective (Subtype.ext h))

theorem card_le (d : Family q J) (j₀ j : Fin J) (T : ℝ) {R : ℝ} (hr : 0<R) (hv : R ≤ V T) :
    ((won d j₀ T R j).card : ℝ) ≤ V T / R :=
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans (card_bound d hr hv)

theorem mem_region (d : Family q J) (j₀ j : Fin J) (T R v : ℝ) :
    v ∈ region d j₀ T R j ↔ ∃ i, v ∈ W2Boundary.block (edges d j₀ T R j) R i := by
  let e := (won d j₀ T R j).orderIsoOfFin rfl
  constructor
  · intro h
    obtain ⟨k,hk,hv⟩ := Set.mem_iUnion₂.mp h
    let l : won d j₀ T R j := ⟨k,hk⟩
    refine ⟨e.symm l,?_⟩
    change v ∈ block (left d T R (e (e.symm l)).val) R
    rw [e.apply_symm_apply]
    exact hv
  · rintro ⟨i,h⟩
    exact mem_iUnion₂.mpr ⟨(e i).val,(e i).property,h⟩

theorem mask_region (d : Family q J) (j₀ j : Fin J) (T R v : ℝ) :
    W2Boundary.mask (edges d j₀ T R j) R v =
      (region d j₀ T R j).indicator (fun _ => (1:ℝ)) v := by
  classical
  unfold W2Boundary.mask
  by_cases h : v ∈ region d j₀ T R j
  · simp [h,(mem_region d j₀ j T R v).mp h]
  · simp [h,mt (mem_region d j₀ j T R v).mpr h]

theorem region_inside (d : Family q J) (j₀ j : Fin J) {T R : ℝ}
    (ht : 1<T) (hr : 0<R) (hv : R≤V T) : region d j₀ T R j ⊆ omega T := by
  intro v h
  obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp h
  exact kept_inside d ht hr hv (Finset.mem_filter.mp hi).1 hv'

/-- The physical root list selected by the normalized mask. -/
def slots (d : Family q J) (j₀ j : Fin J) (T R : ℝ) : List ℝ :=
  W4Layout.ordinates d j T ((fun t => cT T*t) ⁻¹' region d j₀ T R j)

theorem slot_count (d : Family q J) (j₀ j : Fin J) (T R : ℝ) :
    ((slots d j₀ j T R).length:ℝ) =
      ∑ z ∈ (W2ComponentCount.zeros_finite d j T).toFinset,
        ((analyticOrderAt (d.χ j).LFunction z).toNat:ℝ) *
           W2Boundary.mask (edges d j₀ T R j) R (cT T*z.im) := by
  classical
  let S := (fun t : ℝ => cT T*t) ⁻¹' region d j₀ T R j
  have h := W4Layout.sum_slots d j T S (fun _ : ℝ => (1:ℝ))
  have len (l : List ℝ) : (l.map (fun _ => (1:ℝ))).sum = (l.length:ℝ) := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih,add_comm]
  rw [len] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  rw [mask_region]
  by_cases hz : cT T*z.im ∈ region d j₀ T R j <;> simp [S,hz,W4Layout.orderAt]

end W4Won
