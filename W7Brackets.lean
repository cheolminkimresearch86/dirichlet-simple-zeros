module

public import SelectedAnalysis.W4WindowFromRoots

@[expose] public section
noncomputable section
open scoped Classical
open Set Filter W2Coeff W2Selection W2Blocks SelectedEnergy.Analytic SelectedEnergy.Finite
open SelectedAnalysis SelectedAnalysis.V3Finite W4Clusters
namespace W7Brackets
variable {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)

def cut (T R : ℝ) (b n : ℕ) : ℝ :=
  if h : ∃ t ∈ Ioo (ord d j₀ T R b (n-1)) (ord d j₀ T R b n),
      cT T * t ∉ W2Selection.bad d T ∧ strictlyDominates d (W4Blocks.winner d j₀ T R b) t
    then h.choose else 0

theorem cut_spec {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ b ∈ kept d T R, ∀ n : ℕ, 0<n →
      n < (slots d j₀ T R b).length →
      tau T < |cT T*ord d j₀ T R b (n-1) - cT T*ord d j₀ T R b n| →
      cut d j₀ T R b n ∈ Ioo (ord d j₀ T R b (n-1)) (ord d j₀ T R b n) ∧
      cT T * cut d j₀ T R b n ∉ W2Selection.bad d T ∧
      strictlyDominates d (W4Blocks.winner d j₀ T R b) (cut d j₀ T R b n) := by
  filter_upwards [W4Blocks.winner_gap_witness d j₀ hr,eventually_gt_atTop (1:ℝ)]
    with T hw ht b hb n _ hn hgap
  let u := ord d j₀ T R b (n-1)
  let v := ord d j₀ T R b n
  have hh : 0 < cT T := div_pos (Real.log_pos ht) (by positivity)
  have hmon := mul_le_mul_of_nonneg_left
    (ord_mono d j₀ T R b (n-1) n (by omega) hn) hh.le
  have hleft := (ord_in d j₀ T R b (n-1) (by omega)).1
  have hright := (ord_in d j₀ T R b n hn).1
  rw [abs_of_nonpos (sub_nonpos.mpr hmon),neg_sub] at hgap
  obtain ⟨x,hx,hgood,hm⟩ := hw b hb (cT T*u) (cT T*v) hleft.1.le hright.2 hgap
  have ex : ∃ t ∈ Ioo u v, cT T*t ∉ W2Selection.bad d T ∧
      strictlyDominates d (W4Blocks.winner d j₀ T R b) t := by
    refine ⟨x/cT T,⟨(lt_div_iff₀ hh).mpr ?_, (div_lt_iff₀ hh).mpr ?_⟩,?_,hm⟩
    · simpa [mul_comm] using hx.1
    · simpa [mul_comm] using hx.2
    · simpa only [show cT T*(x/cT T)=x by field_simp] using hgood
  dsimp only [u,v] at ex
  simpa only [cut,dite_eq_left ex] using ex.choose_spec

abbrev rawOrd (T R : ℝ) (S : Finset ℕ) (i : ℕ) := ord d j₀ T R (blockId S i)
abbrev rows (T R : ℝ) (S : Finset ℕ) (i : ℕ) := sizes d j₀ T R (blockId S i)
abbrev layoutS (T R : ℝ) (S : Finset ℕ) := makeLayout (rows d j₀ T R S) 0 S.card
abbrev actualWin (T R : ℝ) (S : Finset ℕ) (b : ℕ) := W4Blocks.winner d j₀ T R (blockId S b)
abbrev ctag (T R : ℝ) (S : Finset ℕ) (i : Fin (internal (layoutS d j₀ T R S))) :=
  tag (layoutS d j₀ T R S) i
abbrev blo (T R : ℝ) (S : Finset ℕ) (i : Fin (internal (layoutS d j₀ T R S))) :=
  let c := ctag d j₀ T R S i
  cut d j₀ T R (blockId S c.block) c.start
abbrev bhi (T R : ℝ) (S : Finset ℕ) (i : Fin (internal (layoutS d j₀ T R S))) :=
  let c := ctag d j₀ T R S i
  cut d j₀ T R (blockId S c.block) (c.start+c.size)

/-- Exact geometry for each internal odd run. The terminal cluster start
and size are the indices used by V3Finite.tag. -/
structure GoodBracket (T R : ℝ) (S : Finset ℕ) (i : Fin (internal (layoutS d j₀ T R S))) : Prop where
  active : (ctag d j₀ T R S i).block < S.card
  first_pos : 0 < (ctag d j₀ T R S i).start
  size_pos : 0 < (ctag d j₀ T R S i).size
  top_lt : (ctag d j₀ T R S i).start + (ctag d j₀ T R S i).size <
    (slots d j₀ T R (blockId S (ctag d j₀ T R S i).block)).length
  left_spec : let c := ctag d j₀ T R S i
              blo d j₀ T R S i ∈ Ioo (rawOrd d j₀ T R S c.block (c.start-1))
                                       (rawOrd d j₀ T R S c.block c.start)
  right_spec : let c := ctag d j₀ T R S i
               bhi d j₀ T R S i ∈ Ioo (rawOrd d j₀ T R S c.block (c.start+c.size-1))
                                        (rawOrd d j₀ T R S c.block (c.start+c.size))
  clean_left : cT T * blo d j₀ T R S i ∉ W2Selection.bad d T
  clean_right : cT T * bhi d j₀ T R S i ∉ W2Selection.bad d T
  strict_left : strictlyDominates d (actualWin d j₀ T R S (ctag d j₀ T R S i).block) (blo d j₀ T R S i)
  strict_right : strictlyDominates d (actualWin d j₀ T R S (ctag d j₀ T R S i).block) (bhi d j₀ T R S i)

theorem good_brackets {R : ℝ} (hr : 0<R) :
    ∀ᶠ T : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ kept d T R → ∀ i, GoodBracket d j₀ T R S i := by
  filter_upwards [cut_spec d j₀ hr] with T hcut S hsub i
  let c := ctag d j₀ T R S i
  let b := blockId S c.block
  have hs (z : ℕ) := (actual_spec d j₀ T R (blockId S z)).2
  obtain ⟨hact,hs0,hm0,hend,hleft,hright⟩ := valid_tag hs i
  change c.block < S.card at hact
  change 0<c.start at hs0
  change 0<c.size at hm0
  have hb : b ∈ S := by
    rw [show b = S.orderEmbOfFin rfl ⟨c.block,hact⟩ from active_id S ⟨c.block,hact⟩]
    exact Finset.orderEmbOfFin_mem _ _ _
  have e := (actual_spec d j₀ T R b).1
  change c.start+c.size < count (sizes d j₀ T R b) at hend
  rw [e] at hend
  obtain ⟨hl,cl,hl'⟩ := hcut b (hsub hb) c.start hs0 (by omega) hleft
  obtain ⟨hr,cr,hr'⟩ := hcut b (hsub hb) (c.start+c.size) (by omega) hend hright
  exact ⟨hact,hs0,hm0,hend,hl,hr,cl,cr,hl',hr'⟩


theorem tag_data (grh : ComponentGRH d) {T R : ℝ} {S : Finset ℕ} (ht : 1<T)
    (i : Fin (internal (layoutS d j₀ T R S))) (g : GoodBracket d j₀ T R S i) :
    blo d j₀ T R S i < bhi d j₀ T R S i ∧
    (T ≤ blo d j₀ T R S i ∧ bhi d j₀ T R S i ≤ 2*T) ∧
    Ioo (blo d j₀ T R S i) (bhi d j₀ T R S i) ⊆ physicalBlock d T R (blockId S (ctag d j₀ T R S i).block) ∧
    (∀ z ∈ clusterZeros (layoutS d j₀ T R S) (rawOrd d j₀ T R S) i, z ∈ Ioo (blo d j₀ T R S i) (bhi d j₀ T R S i)) ∧
    (∀ t ∈ Ioo (blo d j₀ T R S i) (bhi d j₀ T R S i),
      W4Layout.orderAt d (actualWin d j₀ T R S (ctag d j₀ T R S i).block) (crit t) =
      (CarrierParity.multiplicity t (clusterZeros (layoutS d j₀ T R S) (rawOrd d j₀ T R S) i) : ℕ∞)) :=
  physical_bracket _ _ grh ht _ _ _ g.first_pos g.size_pos g.top_lt _ _ g.left_spec g.right_spec


theorem disjoint_brackets (grh : ComponentGRH d) {T R : ℝ} {S : Finset ℕ} (ht : 1<T) (hr : 0<R)
    (hsub : S ⊆ kept d T R) (G : ∀ i, GoodBracket d j₀ T R S i) :
    Pairwise (fun i j => Disjoint (Ioo (blo d j₀ T R S i) (bhi d j₀ T R S i))
                                  (Ioo (blo d j₀ T R S j) (bhi d j₀ T R S j))) := by
  suffices sep : ∀ i j, i<j → Disjoint (Ioo (blo d j₀ T R S i) (bhi d j₀ T R S i))
                                            (Ioo (blo d j₀ T R S j) (bhi d j₀ T R S j)) by
    intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact sep _ _ h
    · exact (sep _ _ h).symm
  intro i j hij
  let c := ctag d j₀ T R S i
  let e := ctag d j₀ T R S j
  let f := blockId S
  have hi : c.block < S.card := (G i).active
  have hj : e.block < S.card := (G j).active
  have horder : Before c e := tag_order hij
  rcases horder with h|⟨hb,hs⟩
  · let g := S.orderEmbOfFin rfl
    have fi : f c.block = g ⟨c.block,hi⟩ := active_id S ⟨c.block,hi⟩
    have fj : f e.block = g ⟨e.block,hj⟩ := active_id S ⟨e.block,hj⟩
    have neq : f c.block ≠ f e.block := by
      rw [fi,fj]
      apply g.injective.ne
      exact fun eq => h.ne (congrArg Fin.val eq)
    have hfi : f c.block ∈ W4Blocks.indices T R := by
      rw [fi]; exact (Finset.mem_sdiff.mp (hsub (Finset.orderEmbOfFin_mem _ rfl _))).1
    have hfj : f e.block ∈ W4Blocks.indices T R := by
      rw [fj]; exact (Finset.mem_sdiff.mp (hsub (Finset.orderEmbOfFin_mem _ rfl _))).1
    have dis := W4Blocks.grid_disjoint d T hr hfi hfj neq
    exact Set.disjoint_left.mpr (fun z h1 h2 => Set.disjoint_left.mp dis
      ((tag_data d j₀ grh ht i (G i)).2.2.1 h1) ((tag_data d j₀ grh ht j (G j)).2.2.1 h2))
  · have hbounds : bhi d j₀ T R S i ≤ blo d j₀ T R S j := by
      rcases eq_or_lt_of_le hs with he|hl
      · change cut d j₀ T R (f c.block) (c.start+c.size) ≤ cut d j₀ T R (f e.block) e.start
        rw [hb,he]
      · have h1 : bhi d j₀ T R S i < ord d j₀ T R (f c.block) (c.start+c.size) := (G i).right_spec.2
        have h2 : ord d j₀ T R (f e.block) (e.start-1) < blo d j₀ T R S j := (G j).left_spec.1
        rw [hb] at h1
        have htop : e.start+e.size < (slots d j₀ T R (f e.block)).length := (G j).top_lt
        have hmono := ord_mono d j₀ T R (f e.block) (c.start+c.size) (e.start-1) (by omega) (by omega)
        exact (h1.trans_le hmono).le.trans h2.le
    exact Set.disjoint_left.mpr fun z h1 h2 => (h1.2.trans_le hbounds).not_gt h2.1



theorem closed_cell {T R : ℝ} {S : Finset ℕ} (ht : 1<T)
    (i : Fin (internal (layoutS d j₀ T R S))) (g : GoodBracket d j₀ T R S i) :
    Set.Icc (blo d j₀ T R S i) (bhi d j₀ T R S i) ⊆
      physicalBlock d T R (blockId S (ctag d j₀ T R S i).block) := by
  let c := ctag d j₀ T R S i
  let b := blockId S c.block
  have hpos : 0 < cT T := div_pos (Real.log_pos ht) (by positivity)
  have endlt : c.start+c.size < (slots d j₀ T R b).length := g.top_lt
  have hlo := (ord_in d j₀ T R b (c.start-1) (by omega)).1
  have hhi := (ord_in d j₀ T R b (c.start+c.size) endlt).1
  intro t h
  exact ⟨hlo.1.trans (mul_lt_mul_of_pos_left (g.left_spec.1.trans_le h.1) hpos),
    (mul_lt_mul_of_pos_left (h.2.trans_lt g.right_spec.2) hpos).le.trans hhi.2⟩

/-- On every subset of the retained indices, the same rows and winners give a
window with one shared clean cut per long gap and disjoint open brackets. -/
theorem window_exists (grh : ComponentGRH d) {R : ℝ} (hr : 0<R) (K : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ S : Finset ℕ, S ⊆ kept d T R →
    ∃ w : W2LayoutCost.Window d T K,
      w.bs = layoutS d j₀ T R S ∧ w.ord = rawOrd d j₀ T R S ∧
      w.winner = actualWin d j₀ T R S ∧
      ∀ i, let b := blockId S (tag w.bs i).block
           b ∈ S ∧ cT T * w.left i ∉ W2Selection.bad d T ∧
           cT T * w.right i ∉ W2Selection.bad d T ∧
           Set.Icc (w.left i) (w.right i) ⊆ physicalBlock d T R b := by
  filter_upwards [good_brackets d j₀ hr,eventually_gt_atTop (1:ℝ)] with T hall ht S hsub
  have good := hall S hsub
  have data := fun i => tag_data d j₀ grh ht i (good i)
  let w : W2LayoutCost.Window d T K :=
    { bs := layoutS d j₀ T R S
      ord := rawOrd d j₀ T R S
      winner := actualWin d j₀ T R S
      small := make_gaps _ _ _ (fun z => runs_short _ _ (actual_spec d j₀ T R (blockId S z)).2) 0 S.card
      left := blo d j₀ T R S
      right := bhi d j₀ T R S
      ordered := fun i => (data i).1
      inside := fun i => (data i).2.1
      disjoint := disjoint_brackets d j₀ grh ht hr hsub good
      listed := fun i => (data i).2.2.2.1
      complete := fun i => (data i).2.2.2.2
      dominance := by
        intro i t ht'
        rcases Set.mem_insert_iff.mp ht' with hl|hr
        · exact hl ▸ (good i).strict_left
        · exact (Set.mem_singleton_iff.mp hr) ▸ (good i).strict_right }
  refine ⟨w,rfl,rfl,rfl,?_⟩
  intro i
  have ha := (good i).active
  refine ⟨?_,(good i).clean_left,(good i).clean_right,closed_cell d j₀ ht i (good i)⟩
  change blockId S (ctag d j₀ T R S i).block ∈ S
  rw [active_id S ⟨_,ha⟩]
  exact Finset.orderEmbOfFin_mem _ _ _

end W7Brackets
