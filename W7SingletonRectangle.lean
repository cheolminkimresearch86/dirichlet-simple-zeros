module

public import W7Singleton
public import W7Boundary
public import W7LocalTransfer

@[expose] public section

noncomputable section
open Set SelectedEnergy.Finite SelectedEnergy.Analytic SelectedAnalysis SelectedAnalysis.V3Finite
open Complex W5Residue
open scoped Classical

namespace W7Singleton
variable {q J : ℕ} [NeZero q] {d : Family q J}

theorem term_analytic (j : Fin J) {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ (W7Boundary.term d j) s :=
  (W5Den.factor_analytic d hs).mul
    (analyticAt_const.mul ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt s))

theorem weight_nonzero (d : Family q J) (j : Fin J) : W2FixedStrip.weight d j ≠ 0 :=
  mul_ne_zero (by exact_mod_cast d.coeff_ne_zero j) (Complex.exp_ne_zero _)

theorem term_zero_iff (j : Fin J) {s : ℂ} (hs : s.im ≠ 0) :
    W7Boundary.term d j s = 0 ↔ (d.χ j).LFunction s = 0 := by
  simp [W7Boundary.term, W5Den.factor_nonreal (d:=d) hs,weight_nonzero d j]

theorem term_order (j : Fin J) {s : ℂ} (hs : s.im ≠ 0) :
    analyticOrderAt (W7Boundary.term d j) s = analyticOrderAt (d.χ j).LFunction s := by
  have hf := W5Den.factor_analytic d hs
  have hc : AnalyticAt ℂ (fun _ : ℂ => W2FixedStrip.weight d j) s := analyticAt_const
  have hL := (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt s
  change (hf.mul (hc.mul hL)).order = hL.order
  rw [hf.order_mul (hc.mul hL),hc.order_mul hL,
    hf.order_eq_zero_iff.mpr (W5Den.factor_nonreal (d:=d) hs),
    hc.order_eq_zero_iff.mpr (weight_nonzero d j),zero_add,zero_add]

def ll {T : ℝ} {K : ℝ→ℝ} (w : W2LayoutCost.Window d T K) (i : Fin (internal w.bs))
    (a : ℝ) : ℂ := ⟨1/2-a, w.left i⟩

def ur {T : ℝ} {K : ℝ→ℝ} (w : W2LayoutCost.Window d T K) (i : Fin (internal w.bs))
    (a : ℝ) : ℂ := ⟨1/2+a, w.right i⟩

/-- Closed-rectangle boundary domination and a singleton tag of the
same window transfer one genuine simple critical-line zero into its open bracket. -/
theorem simple_hit {T : ℝ} {K : ℝ→ℝ} (w : W2LayoutCost.Window d T K)
    (hg : ComponentGRH d) (hT : 0<T) {a : ℝ} (ha : 0<a) (hsmall : a < 1/2)
    (i : Fin (internal w.bs)) (hs : i ∈ interiorTags w.bs)
    (hd : ∀ s ∈ RectangleBorder (ll w i a) (ur w i a),
      ‖W5Den.completed d s-W7Boundary.term d (w.winner (tag w.bs i).block) s‖ <
      ‖W7Boundary.term d (w.winner (tag w.bs i).block) s‖) :
    ∃ z : ℂ, w.left i < z.im ∧ z.im < w.right i ∧ z.re = 1/2 ∧
      familySum d z = 0 ∧ multiplicity d z = 1 := by
  let j := w.winner (tag w.bs i).block
  let lo := ll w i a
  let hi := ur w i a
  have leX : lo.re ≤ hi.re := by change 1/2-a ≤ 1/2+a; linarith
  have leY : lo.im ≤ hi.im := (w.ordered i).le
  have hp : 0<w.left i := hT.trans_le (w.inside i).1
  have bounds {z : ℂ} (h : z ∈ Rectangle lo hi) :
      z.re ∈ Icc (1/2-a) (1/2+a) ∧ z.im ∈ Icc (w.left i) (w.right i) := by
    have e : z.re ∈ Icc lo.re hi.re ∧ z.im ∈ Icc lo.im hi.im := by
      simpa only [Rectangle,mem_reProdIm,uIcc_of_le leX,uIcc_of_le leY] using h
    exact e
  obtain ⟨t,ht,ord⟩ := winner_orders hg w i hs
  let p := crit t
  have pre : p.re=1/2 := by simp [p,crit]
  have pim : p.im=t := by simp [p,crit]
  have pR : p ∈ Rectangle lo hi := by
    simp only [Rectangle,mem_reProdIm,uIcc_of_le leX,uIcc_of_le leY]
    exact ⟨⟨by change 1/2-a ≤ p.re; linarith,by change p.re ≤ 1/2+a; linarith⟩,
      ⟨by change w.left i ≤ p.im; simpa [pim] using ht.1.le,by change p.im ≤ w.right i; simpa [pim] using ht.2.le⟩⟩
  have pL : analyticOrderAt (d.χ j).LFunction p = 1 := by
    simpa [p] using ord p (by linarith) (by linarith) (pim ▸ ht)
  have pT : analyticOrderAt (W7Boundary.term d j) p = 1 :=
    (term_order j (pim ▸ (hp.trans ht.1).ne')).trans pL
  have pz : W7Boundary.term d j p = 0 := by
    by_contra hn
    have z := (term_analytic j (pim ▸ (hp.trans ht.1).ne')).order_eq_zero_iff.mpr hn
    change analyticOrderAt _ _ = 0 at z
    rw [pT] at z
    contradiction
  apply W7LocalTransfer.simple_in_rectangle d (z:=lo) (w:=hi) (p:=p) (g:=W7Boundary.term d j)
    leX leY hp (by change (1/2-a)+(1/2+a)=1; ring) (fun z hz => term_analytic _ (hp.trans_le (bounds hz).2.1).ne') hd
  · intro z
    constructor
    · rintro ⟨hR,hz⟩
      have hb := bounds hR
      have nb : z ∉ RectangleBorder lo hi := fun h => (W7Rouche.boundary_nonzero (hd z h)).2 hz
      have bot : z.im ≠ lo.im := fun e => nb (Or.inl (Or.inl (Or.inl ⟨hR.1,e⟩)))
      have top' : z.im ≠ hi.im := fun e => nb (Or.inl (Or.inr ⟨hR.1,e⟩))
      have hY : z.im ∈ Ioo (w.left i) (w.right i) :=
        ⟨lt_of_le_of_ne hb.2.1 bot.symm,lt_of_le_of_ne hb.2.2 top'⟩
      have ho := ord z (by linarith [hb.1.1]) (by linarith [hb.1.2]) hY
      by_contra hn
      rw [ite_eq_right hn] at ho
      have hf := (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z
      exact (hf.order_eq_zero_iff.mp ho) ((term_zero_iff j (hp.trans hY.1).ne').mp hz)
    · rintro rfl
      exact ⟨pR,pz⟩
  · simp [analyticOrderNatAt,pT]

end W7Singleton
