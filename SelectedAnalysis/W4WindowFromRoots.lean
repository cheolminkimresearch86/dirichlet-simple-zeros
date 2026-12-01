module

public import SelectedAnalysis.W4RecordGeometry
public import SelectedAnalysis.W4Slice

@[expose] public section

noncomputable section
open scoped Classical
open Set Filter W2Coeff W2Selection W2Blocks SelectedEnergy.Analytic SelectedEnergy.Finite
open SelectedAnalysis SelectedAnalysis.V3Finite

namespace W4Clusters
variable {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
/-- One shared physical witness per long gap: two neighboring brackets can
use exactly the same witness as their common endpoint. -/
def cut (T R : ℝ) (b n : ℕ) : ℝ :=
  if h : ∃ t ∈ Ioo (ord d j₀ T R b (n-1)) (ord d j₀ T R b n),
      strictlyDominates d (W4Blocks.winner d j₀ T R b) t then h.choose else 0

theorem cut_spec {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ b ∈ kept d T R, ∀ n : ℕ, 0<n →
      n < (slots d j₀ T R b).length →
      tau T < |cT T*ord d j₀ T R b (n-1) - cT T*ord d j₀ T R b n| →
      cut d j₀ T R b n ∈ Ioo (ord d j₀ T R b (n-1)) (ord d j₀ T R b n) ∧
      strictlyDominates d (W4Blocks.winner d j₀ T R b) (cut d j₀ T R b n) := by
  filter_upwards [actual_witness d j₀ hr] with T hw b hb n _ hn hg
  have h := hw b hb (n-1) n (by omega) hn hg
  simpa only [cut,dif_pos h] using h.choose_spec

abbrev actualWin (T R : ℝ) (b : ℕ) := W4Blocks.winner d j₀ T R (retainedId d T R b)
abbrev ctag (T R : ℝ) (i : Fin (internal (layout d j₀ T R))) :=
  tag (layout d j₀ T R) i
abbrev blo (T R : ℝ) (i : Fin (internal (layout d j₀ T R))) :=
  let c := ctag d j₀ T R i
  cut d j₀ T R (retainedId d T R c.block) c.start
abbrev bhi (T R : ℝ) (i : Fin (internal (layout d j₀ T R))) :=
  let c := ctag d j₀ T R i
  cut d j₀ T R (retainedId d T R c.block) (c.start+c.size)

/-- Exact geometry for each internal odd run. The terminal cluster start
and size are the indices used by V3Finite.tag. -/
structure GoodBracket (T R : ℝ) (i : Fin (internal (layout d j₀ T R))) : Prop where
  active : (ctag d j₀ T R i).block < (kept d T R).card
  first_pos : 0 < (ctag d j₀ T R i).start
  size_pos : 0 < (ctag d j₀ T R i).size
  top_lt : (ctag d j₀ T R i).start + (ctag d j₀ T R i).size <
    (slots d j₀ T R (retainedId d T R (ctag d j₀ T R i).block)).length
  left_spec : let c := ctag d j₀ T R i
              blo d j₀ T R i ∈ Ioo (actualOrd d j₀ T R c.block (c.start-1))
                                       (actualOrd d j₀ T R c.block c.start)
  right_spec : let c := ctag d j₀ T R i
               bhi d j₀ T R i ∈ Ioo (actualOrd d j₀ T R c.block (c.start+c.size-1))
                                        (actualOrd d j₀ T R c.block (c.start+c.size))
  strict_left : strictlyDominates d (actualWin d j₀ T R (ctag d j₀ T R i).block) (blo d j₀ T R i)
  strict_right : strictlyDominates d (actualWin d j₀ T R (ctag d j₀ T R i).block) (bhi d j₀ T R i)

theorem good_brackets {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ i, GoodBracket d j₀ T R i := by
  filter_upwards [cut_spec d j₀ hr] with T hcut i
  let c := ctag d j₀ T R i
  let b := retainedId d T R c.block
  have hs (z : ℕ) := (actual_spec d j₀ T R (retainedId d T R z)).2
  obtain ⟨hact,hs0,hm0,hend,hleft,hright⟩ := valid_tag hs i
  change c.block < (kept d T R).card at hact
  change 0<c.start at hs0
  change 0<c.size at hm0
  have hb : b ∈ kept d T R := by
    rw [show b = (kept d T R).orderEmbOfFin rfl ⟨c.block,hact⟩ from active_id (kept d T R) ⟨c.block,hact⟩]
    exact Finset.orderEmbOfFin_mem _ _ _
  have e := (actual_spec d j₀ T R b).1
  change c.start+c.size < count (sizes d j₀ T R b) at hend
  rw [e] at hend
  obtain ⟨hl,hl'⟩ := hcut b hb c.start hs0 (by omega) hleft
  obtain ⟨hr,hr'⟩ := hcut b hb (c.start+c.size) (by omega) hend hright
  exact ⟨hact,hs0,hm0,hend,hl,hr,hl',hr'⟩


theorem physical_bracket (grh : ComponentGRH d) {T R : ℝ} (ht : 1<T)
    (b s m : ℕ) (hs : 0<s) (hm : 0<m) (hf : s+m < (slots d j₀ T R b).length)
    (l r : ℝ) (hl : l ∈ Ioo (ord d j₀ T R b (s-1)) (ord d j₀ T R b s))
    (hr : r ∈ Ioo (ord d j₀ T R b (s+m-1)) (ord d j₀ T R b (s+m))) :
    l<r ∧ (T ≤ l ∧ r ≤ 2*T) ∧ Ioo l r ⊆ physicalBlock d T R b ∧
    (∀ z ∈ (List.range m).map (fun i => ord d j₀ T R b (s+i)), z ∈ Ioo l r) ∧
    (∀ t ∈ Ioo l r, W4Layout.orderAt d (W4Blocks.winner d j₀ T R b) (crit t) =
      (CarrierParity.multiplicity t ((List.range m).map (fun i => ord d j₀ T R b (s+i))) : ℕ∞)) := by
  have hmon := ord_mono d j₀ T R b s (s+m-1) (by omega) (by omega)
  have hlo := ord_in d j₀ T R b (s-1) (by omega)
  have hhi := ord_in d j₀ T R b (s+m) hf
  have hpos : 0 < cT T := div_pos (Real.log_pos ht) (by positivity)
  have sub : Ioo l r ⊆ physicalBlock d T R b := by
    intro z hz
    exact ⟨hlo.1.1.trans (mul_lt_mul_of_pos_left (hl.1.trans hz.1) hpos),
      (mul_lt_mul_of_pos_left (hz.2.trans hr.2) hpos).le.trans hhi.1.2⟩
  refine ⟨hl.2.trans (hmon.trans_lt hr.1), ⟨hlo.2.1.le.trans hl.1.le,hr.2.le.trans hhi.2.2⟩,
    sub,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hi := List.mem_range.mp hi
    exact ⟨hl.2.trans_le (ord_mono d j₀ T R b _ _ (by omega) (by omega)),
      (ord_mono d j₀ T R b _ _ (by omega) (by omega)).trans_lt hr.1⟩
  · intro t ht'
    have wint : t ∈ Ioc T (2*T) := ⟨hlo.2.1.trans (hl.1.trans ht'.1),(ht'.2.trans hr.2).le.trans hhi.2.2⟩
    have eq := W4Layout.complete d grh (W4Blocks.winner d j₀ T R b) T _ wint (sub ht')
    let xs := slots d j₀ T R b
    have low : xs[s-1] < t := by
      change (slots d j₀ T R b)[s-1] < t
      rw [←ord_spec _ _ _ _ _ _ (by omega)]
      exact hl.1.trans ht'.1
    have up : t < xs[s+m] := by
      change t < (slots d j₀ T R b)[s+m]
      rw [←ord_spec _ _ _ _ _ _ hf]
      exact ht'.2.trans hr.2
    have h := slice_multiplicity xs (W4Layout.sorted _ _ _ _) hs hf t low up
    rw [slice_get _ _ _ hf.le] at h
    exact eq.trans (congrArg (fun n : ℕ => (n : ℕ∞)) h)

theorem tag_data (grh : ComponentGRH d) {T R : ℝ} (ht : 1<T)
    (i : Fin (internal (layout d j₀ T R))) (g : GoodBracket d j₀ T R i) :
    blo d j₀ T R i < bhi d j₀ T R i ∧
    (T ≤ blo d j₀ T R i ∧ bhi d j₀ T R i ≤ 2*T) ∧
    Ioo (blo d j₀ T R i) (bhi d j₀ T R i) ⊆ physicalBlock d T R (retainedId d T R (ctag d j₀ T R i).block) ∧
    (∀ z ∈ clusterZeros (layout d j₀ T R) (actualOrd d j₀ T R) i, z ∈ Ioo (blo d j₀ T R i) (bhi d j₀ T R i)) ∧
    (∀ t ∈ Ioo (blo d j₀ T R i) (bhi d j₀ T R i),
      W4Layout.orderAt d (actualWin d j₀ T R (ctag d j₀ T R i).block) (crit t) =
      (CarrierParity.multiplicity t (clusterZeros (layout d j₀ T R) (actualOrd d j₀ T R) i) : ℕ∞)) :=
  physical_bracket _ _ grh ht _ _ _ g.first_pos g.size_pos g.top_lt _ _ g.left_spec g.right_spec


theorem disjoint_brackets (grh : ComponentGRH d) {T R : ℝ} (ht : 1<T) (hr : 0<R)
    (G : ∀ i, GoodBracket d j₀ T R i) :
    Pairwise (fun i j => Disjoint (Ioo (blo d j₀ T R i) (bhi d j₀ T R i))
                                  (Ioo (blo d j₀ T R j) (bhi d j₀ T R j))) := by
  suffices sep : ∀ i j, i<j → Disjoint (Ioo (blo d j₀ T R i) (bhi d j₀ T R i))
                                            (Ioo (blo d j₀ T R j) (bhi d j₀ T R j)) by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact sep _ _ h
    · exact (sep _ _ h).symm
  intro i j hij
  let c := ctag d j₀ T R i
  let e := ctag d j₀ T R j
  let f := retainedId d T R
  have hi : c.block < (kept d T R).card := (G i).active
  have hj : e.block < (kept d T R).card := (G j).active
  have horder : Before c e := tag_order hij
  rcases horder with h|⟨hb,hs⟩
  · let g := (kept d T R).orderEmbOfFin rfl
    have fi : f c.block = g ⟨c.block,hi⟩ := active_id (kept d T R) ⟨c.block,hi⟩
    have fj : f e.block = g ⟨e.block,hj⟩ := active_id (kept d T R) ⟨e.block,hj⟩
    have neq : f c.block ≠ f e.block := by
      rw [fi,fj]
      apply g.injective.ne
      exact fun eq => h.ne (congrArg Fin.val eq)
    have hfi : f c.block ∈ W4Blocks.indices T R := by
      rw [fi]; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl _)).1
    have hfj : f e.block ∈ W4Blocks.indices T R := by
      rw [fj]; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl _)).1
    have dis := W4Blocks.grid_disjoint d T hr hfi hfj neq
    exact Set.disjoint_left.mpr (fun z h1 h2 => Set.disjoint_left.mp dis
      ((tag_data d j₀ grh ht i (G i)).2.2.1 h1) ((tag_data d j₀ grh ht j (G j)).2.2.1 h2))
  · have hbounds : bhi d j₀ T R i ≤ blo d j₀ T R j := by
      rcases eq_or_lt_of_le hs with he|hl
      · change cut d j₀ T R (f c.block) (c.start+c.size) ≤ cut d j₀ T R (f e.block) e.start
        rw [hb,he]
      · have h1 : bhi d j₀ T R i < ord d j₀ T R (f c.block) (c.start+c.size) := (G i).right_spec.2
        have h2 : ord d j₀ T R (f e.block) (e.start-1) < blo d j₀ T R j := (G j).left_spec.1
        rw [hb] at h1
        have htop : e.start+e.size < (slots d j₀ T R (f e.block)).length := (G j).top_lt
        have hmono := ord_mono d j₀ T R (f e.block) (c.start+c.size) (e.start-1) (by omega) (by omega)
        exact (h1.trans_le hmono).le.trans h2.le
    exact Set.disjoint_left.mpr fun z h1 h2 => (h1.2.trans_le hbounds).not_gt h2.1

/-- Existence on the actual dataset under component GRH. All frequencies and
four-input costs can use this very layout and this very array of ordinates. -/
theorem window_exists (grh : ComponentGRH d) {R : ℝ} (hr : 0<R) (K : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∃ w : W2LayoutCost.Window d T K,
      w.bs = layout d j₀ T R ∧ w.ord = actualOrd d j₀ T R := by
  filter_upwards [good_brackets d j₀ hr,eventually_gt_atTop (1:ℝ)] with T hgood ht
  have hdata := fun i => tag_data d j₀ grh ht i (hgood i)
  refine ⟨{ bs := layout d j₀ T R
            ord := actualOrd d j₀ T R
            winner := actualWin d j₀ T R
            small := actual_gaps _ _ _ _
            left := blo d j₀ T R
            right := bhi d j₀ T R
            ordered := fun i => (hdata i).1
            inside := fun i => (hdata i).2.1
            disjoint := disjoint_brackets d j₀ grh ht hr hgood
            listed := fun i => (hdata i).2.2.2.1
            complete := fun i => (hdata i).2.2.2.2
            dominance := ?_ },rfl,rfl⟩
  intro i t ht'
  rcases Set.mem_insert_iff.mp ht' with hl|hr
  · exact hl ▸ (hgood i).strict_left
  · exact (Set.mem_singleton_iff.mp hr) ▸ (hgood i).strict_right

end W4Clusters
