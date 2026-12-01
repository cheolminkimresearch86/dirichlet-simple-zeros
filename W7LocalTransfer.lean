module

public import W7Rouche
public import SelectedAnalysis.W5DenVertical
public import SelectedAnalysis.W5DenHeight

public section
open Set Filter Complex W5Residue SelectedEnergy.Analytic
open scoped BigOperators ComplexConjugate
noncomputable section
namespace W7LocalTransfer
variable {q J : ℕ} [NeZero q]

/-- A zero of the completed linear combination at positive height carries a positive slot. -/
theorem order_pos (d : Family q J) {p : ℂ} (hp : 0 < p.im)
    (hz : W5Den.completed d p = 0) : 0 < analyticOrderNatAt (W5Den.completed d) p := by
  have h0 := (W5Den.completed_eq_zero_iff d hp.ne').mp hz
  have ht := order_finite d p
  unfold analyticOrderNatAt
  rw [W5Den.order_completed d hp.ne']
  apply Nat.pos_of_ne_zero
  intro hn
  have hcast := ENat.natCast_toNat ht
  change ((analyticOrderAt (familySum d) p).toNat : ℕ) = 0 at hn
  change ((analyticOrderAt (familySum d) p).toNat : ℕ∞) = _ at hcast
  rw [hn, Nat.cast_zero] at hcast
  exact ((analytic_familySum d p).order_eq_zero_iff.mp hcast.symm) h0

/-- A one-slot winning zero enclosed by a symmetric contour transfers to an actual
simple line zero of the linear combination in the open height interval. -/
theorem simple_in_rectangle (d : Family q J) {z w p : ℂ} {g : ℂ → ℂ}
    (hx : z.re ≤ w.re) (hy : z.im ≤ w.im) (hpos : 0 < z.im)
    (hsym : z.re + w.re = 1)
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hdom : ∀ s ∈ RectangleBorder z w, ‖W5Den.completed d s - g s‖ < ‖g s‖)
    (hwin : ∀ s, (s ∈ Rectangle z w ∧ g s = 0) ↔ s = p)
    (hord : analyticOrderNatAt g p = 1) :
    ∃ s, z.im < s.im ∧ s.im < w.im ∧ s.re = 1/2 ∧ familySum d s = 0 ∧ multiplicity d s = 1 := by
  classical
  have bounds {s : ℂ} (hr : s ∈ Rectangle z w) :
      s.re ∈ Icc z.re w.re ∧ s.im ∈ Icc z.im w.im := by
    simpa only [Rectangle, mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy] using hr
  have hf : AnalyticOnNhd ℂ (W5Den.completed d) (Rectangle z w) := by
    intro s hs
    exact (W5Den.factor_analytic d (hpos.trans_le (bounds hs).2.1).ne').mul (analytic_familySum d s)
  obtain ⟨Z,G,hZ,hG,he⟩ := W7Rouche.rectangle_rouche hx hy hf hg hdom
  have eg : G = {p} := by ext x; simp [hG, hwin]
  rw [eg, Finset.sum_singleton, hord] at he
  have hcard : Z.card ≤ 1 := by
    calc Z.card = ∑ _s ∈ Z, (1 : ℕ) := by simp
         _ ≤ ∑ s ∈ Z, analyticOrderNatAt (W5Den.completed d) s := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨hr,hzero⟩ := (hZ s).mp hs
          exact order_pos d (hpos.trans_le (bounds hr).2.1) hzero
         _ = 1 := he
  have hne : Z.Nonempty := by
    by_contra! h
    simp [h] at he
  obtain ⟨s, es⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
  have uniq (x : ℂ) : (x ∈ Rectangle z w ∧ W5Den.completed d x = 0) ↔ x = s := by
    rw [← hZ, es, Finset.mem_singleton]
  obtain ⟨hr,hzero⟩ := (uniq s).mpr rfl
  have b := bounds hr
  have hp := hpos.trans_le b.2.1
  have reflmem : 1 - conj s ∈ Rectangle z w := by
    simp only [Rectangle, mem_reProdIm,uIcc_of_le hx,uIcc_of_le hy,sub_re,one_re,conj_re,
      sub_im,one_im,conj_im,zero_sub,neg_neg]
    exact ⟨⟨by linarith [b.1.2], by linarith [b.1.1]⟩, b.2⟩
  have eqs := (uniq _).mp ⟨reflmem,by rw [W5Den.reflected d hp.ne', hzero, map_zero]⟩
  have realEq := congrArg Complex.re eqs
  simp only [sub_re, one_re,conj_re] at realEq
  have nb : s ∉ RectangleBorder z w := fun h => (W7Rouche.boundary_nonzero (hdom s h)).1 hzero
  have bot : s.im ≠ z.im := fun e => nb (Or.inl (Or.inl (Or.inl ⟨hr.1,e⟩)))
  have top' : s.im ≠ w.im := fun e => nb (Or.inl (Or.inr ⟨hr.1,e⟩))
  refine ⟨s, lt_of_le_of_ne b.2.1 bot.symm, lt_of_le_of_ne b.2.2 top',by linarith,
    (W5Den.completed_eq_zero_iff d hp.ne').mp hzero, ?_⟩
  rw [es, Finset.sum_singleton] at he
  change (analyticOrderAt (familySum d) s).toNat = 1
  simpa only [analyticOrderNatAt,W5Den.order_completed d hp.ne'] using he

end W7LocalTransfer
