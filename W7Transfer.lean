module

public import W7Arrays
public import W7SingletonRectangle
public import W7Specification
public import W7Analytic

@[expose] public section

noncomputable section
open Filter Set Topology SelectedEnergy.Analytic SelectedEnergy.Finite SelectedAnalysis.V3Finite
open W7Limits W7Arrays W2Denominator W2CosineCost W2Blocks W5Residue
namespace W7Transfer
variable {q J : ℕ} [NeZero q]

/-- Geometry on the actual surviving layout. No count or density of F occurs in this input. -/
def BorderSupply (d : Family q J) (j₀ : Fin J) (Y : ℝ → Fin J → ℝ → ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∀ᶠ T : ℝ in atTop,
    let S := W7Filter.remaining d (Y T) T R
    ∃ w : W2LayoutCost.Window d T k,
      w.bs = layout d j₀ T R S ∧ w.ord = ord d j₀ T R S ∧
      0 < W7Analytic.shift T ∧ W7Analytic.shift T < 1/2 ∧
      ∀ i ∈ W7Singleton.interiorTags w.bs, ∀ s ∈
        RectangleBorder (W7Singleton.ll w i (W7Analytic.shift T)) (W7Singleton.ur w i (W7Analytic.shift T)),
        ‖W5Den.completed d s - W7Boundary.term d (w.winner (tag w.bs i).block) s‖ <
        ‖W7Boundary.term d (w.winner (tag w.bs i).block) s‖

def Rare (d : Family q J) (Y : ℝ → Fin J → ℝ → ℝ) : Prop :=
  ∀ R>0, Tendsto (fun T => ((W7Filter.discarded d (Y T) T R).card:ℝ)/W2Selection.V T) atTop (𝓝 0)

theorem simple_count (d : Family q J) (hg : ComponentGRH d) {T : ℝ} (hT : 0<T)
    {k : ℝ → ℝ} (w : W2LayoutCost.Window d T k) {D : ℝ} (hD : 0<D) (hsmall : D<1/2)
    (dom : ∀ i ∈ W7Singleton.interiorTags w.bs, ∀ s ∈
        RectangleBorder (W7Singleton.ll w i D) (W7Singleton.ur w i D),
        ‖W5Den.completed d s - W7Boundary.term d (w.winner (tag w.bs i).block) s‖ <
        ‖W7Boundary.term d (w.winner (tag w.bs i).block) s‖) :
    ((W7Singleton.interiorTags w.bs).card:ℝ) ≤
      (simpleCount d (2*T):ℝ) - simpleCount d T := by
  classical
  let I := W7Singleton.interiorTags w.bs
  let idx := I.orderEmbOfFin rfl
  have good (i : Fin I.card) : idx i ∈ I := I.orderEmbOfFin_mem rfl i
  choose z hz using fun i : Fin I.card =>
    W7Singleton.simple_hit w hg hT hD hsmall (idx i) (good i) (dom (idx i) (good i))
  apply W7Limits.count_injection d hT.le z
  · intro i j h
    by_contra hne
    have dis := Set.disjoint_left.mp (w.disjoint (idx.injective.ne hne))
    exact dis ⟨(hz i).1,(hz i).2.1⟩ (h ▸ ⟨(hz j).1,(hz j).2.1⟩)
  · intro i
    obtain ⟨hl,hr,re,zero,mult⟩ := hz i
    obtain ⟨low,high⟩ := w.inside (idx i)
    exact ⟨⟨re,hT.trans (low.trans_lt hl),hr.le.trans high,zero,mult⟩,low.trans_lt hl⟩

/-- Exactly five finite budget errors. The displayed kernel remainder is
o(scale T) for fixed C and epsilon and makes no height-uniformity claim in J. -/
theorem finite_R8 (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    {T R : ℝ} (hT : 0<T) (S : Finset ℕ)
    (k : ℝ → ℝ) (hk : Continuous k) (h0 : k 0=1) (hn : ∀ z, 0≤k z)
    (w : W2LayoutCost.Window d T k) (eBs : w.bs = layout d j₀ T R S)
    (_eOrd : w.ord = ord d j₀ T R S) {D : ℝ} (hD : 0<D) (hsm : D<1/2)
    (hd : ∀ i ∈ W7Singleton.interiorTags w.bs, ∀ s ∈
        RectangleBorder (W7Singleton.ll w i D) (W7Singleton.ur w i D),
        ‖W5Den.completed d s - W7Boundary.term d (w.winner (tag w.bs i).block) s‖ <
        ‖W7Boundary.term d (w.winner (tag w.bs i).block) s‖)
    (C ε : ℝ) (hτ : 0 ≤ tau T) (hη : kernelErr k (tau T) < 1)
    (cnt : (1-ε)*scale T ≤ (n (layout d j₀ T R S) : ℝ))
    (en : cost d j₀ T R S k ≤ (C+ε)*scale T)
    (nb : ((layout d j₀ T R S).length : ℝ) ≤ ε*scale T) :
    (2-C-5*ε)*scale T - (kernelErr k (tau T)/(1-kernelErr k (tau T))*(C+ε))*scale T ≤
      (simpleCount d (2*T):ℝ) - simpleCount d T := by
  let bs := layout d j₀ T R S
  let N' := (n bs : ℝ)
  let E' := cost d j₀ T R S k
  let η := kernelErr k (tau T)
  have sc := simple_count d hg hT w hD hsm hd
  change w.bs = bs at eBs
  rw [eBs] at sc
  have edges : (W7Singleton.singles bs : ℝ) ≤ (W7Singleton.interiorTags bs).card + 2*(bs.length:ℝ) := by
    exact_mod_cast W7Singleton.interior_count_bound bs
  have rr := (W7Singleton.actual_R7 d j₀ T R S k h0 hn hk hη).2
  change 2*N'-E'-η/(1-η)*(E'-N') ≤ _ at rr
  have ηp : 0 ≤ η/(1-η) := div_nonneg (err_nonneg hk hτ) (sub_nonneg.mpr hη.le)
  have em : E'-N' ≤ (C+ε)*scale T := (sub_le_self _ (Nat.cast_nonneg _)).trans en
  have loss := mul_le_mul_of_nonneg_left em ηp
  rw [← mul_assoc] at loss
  change (1-ε)*scale T ≤ N' at cnt
  change E' ≤ (C+ε)*scale T at en
  change (bs.length : ℝ) ≤ ε*scale T at nb
  change (2-C-5*ε)*scale T - (η/(1-η)*(C+ε))*scale T ≤ _
  linarith only [rr,sc,edges,loss,cnt,en,nb]

theorem dyadic (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J) (Y : ℝ → Fin J → ℝ → ℝ)
    (k : ℝ → ℝ) (hk : Continuous k) (h0 : k 0=1) (hn : ∀ z, 0≤k z) (C : ℝ)
    (bud : W7Limits.Budgets d j₀ k C) (rare : Rare d Y) (border : BorderSupply d j₀ Y k) :
    Dyadic d (2-C) := by
  intro y hy
  let δ := (2-C-y)/7
  have hδ : 0<δ := by dsimp [δ]; linarith
  obtain ⟨R,hr,hb⟩ := filter_budget d j₀ Y k hk h0 hn C bud rare δ hδ
  let η := fun T => kernelErr k (tau T)
  have he : Tendsto η atTop (𝓝 0) := err_tendsto hk h0
  have lim : Tendsto (fun T => η T/(1-η T)*(C+δ)) atTop (𝓝 0) := by
    simpa using (he.div (tendsto_const_nhds (x:=(1:ℝ)) |>.sub he) (by norm_num)).mul_const (C+δ)
  filter_upwards [hb,border R hr,W2Denominator.scale_eventually_pos,eventually_gt_atTop (0:ℝ),
    tau_nonneg_eventually,he.eventually_lt_const (by norm_num : (0:ℝ)<1),lim.eventually_lt_const hδ]
    with T hb hw hV hT hτ hη hηC
  let S := W7Filter.remaining d (Y T) T R
  rcases hw with ⟨w,eBs,eOrd,hD,hsm,hd⟩
  have finite := finite_R8 d hg j₀ hT S k hk h0 hn w eBs eOrd hD hsm hd C δ
    hτ hη hb.1 hb.2.1 hb.2.2
  have bounded := mul_le_mul_of_nonneg_right hηC.le hV.le
  have finite_lower : (2-C-6*δ)*scale T ≤
      (simpleCount d (2*T):ℝ) - simpleCount d T := by
    change (2-C-5*δ)*scale T - (η T/(1-η T)*(C+δ))*scale T ≤ _ at finite
    linarith only [bounded,finite]
  exact (lt_div_iff₀ hV).mpr ((mul_lt_mul_of_pos_right
    (show y < 2-C-6*δ by dsimp [δ]; linarith) hV).trans_le finite_lower)

theorem general_transfer (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J) (Y : ℝ → Fin J → ℝ → ℝ)
    (k : ℝ → ℝ) (hk : Continuous k) (h0 : k 0=1) (hn : ∀ z, 0≤k z) (C : ℝ)
    (bud : Budgets d j₀ k C) (rare : Rare d Y) (border : BorderSupply d j₀ Y k)
    {l r : ℝ} (hs : FixedStrip d l r) :
    2-C ≤ liminf (fun H => (simpleCount d H : ℝ)/(wholeCount d l r H : ℝ)) atTop :=
  density_of_dyadic d hg hs (dyadic d hg j₀ Y k hk h0 hn C bud rare border)

abbrev Yplus (d : Family q J) (T : ℝ) (j : Fin J) := W7Analytic.shifted (d.χ j) T

theorem cosine_of_geometry (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    (rare : Rare d (Yplus d))
    (borders : ∀ a ∈ Ioo (0:ℝ) 1, BorderSupply d j₀ (Yplus d) (W4Cos.pair a))
    {l r : ℝ} (hs : FixedStrip d l r) :
    bStar ≤ liminf (fun H => (simpleCount d H : ℝ)/(wholeCount d l r H : ℝ)) atTop := by
  apply le_of_forall_lt
  intro y hy
  have left : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), a<1 := self_mem_nhdsWithin
  have right : ∀ᶠ a : ℝ in nhdsWithin 1 (Iio 1), 0<a :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨a,hlt,hp,hcost⟩ := (left.and (right.and (scaled_cost_limit.eventually_const_lt hy))).exists
  exact hcost.trans_le (general_transfer d hg j₀ (Yplus d) (W4Cos.pair a) (W4Cos.pair_cont a)
    (W4Cos.pair_zero hp) (W4Cos.pair_nonneg a) _ (cosine_budgets d hg j₀ ⟨hp,hlt⟩) rare
    (borders a ⟨hp,hlt⟩) hs)

end W7Transfer
