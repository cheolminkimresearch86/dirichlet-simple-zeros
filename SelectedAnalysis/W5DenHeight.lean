module

public import SelectedAnalysis.W3End
public import SelectedAnalysis.W4EndpointInputs

@[expose] public section

noncomputable section
open Filter Topology Set Complex MeasureTheory SelectedEnergy.Analytic W2Denominator
open scoped Classical
namespace W5Den
variable {q J : ℕ} [NeZero q]

def upperAt (d : Family q J) (l r : ℝ) : Prop :=
  ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/scale H < z

/-- Only heights on the closed horizontal segment are tested. -/
def good (d : Family q J) (l r H : ℝ) : Prop :=
  ∀ z : ℂ, l ≤ z.re → z.re ≤ r → z.im=H → familySum d z≠0

theorem count_mono (d : Family q J) (l r : ℝ) : Monotone (wholeCount d l r) := by
  intro A B h
  apply ncard_le_ncard _ (finite_window_data d l r B).1
  rintro ⟨z,i⟩ ⟨hl,hr,h₀,ha,hz,hi⟩
  exact ⟨hl,hr,h₀,ha.trans h,hz,hi⟩

/-- Exact half-open increments, preserving every analytic multiplicity tag. -/
theorem count_diff (d : Family q J) (l r : ℝ) {A B : ℝ} (h : A≤B) :
    (occurrences d l r B \ occurrences d l r A).ncard + wholeCount d l r A =
      wholeCount d l r B := by
  apply ncard_sdiff_add_ncard_of_subset _ (finite_window_data d l r B).1
  rintro ⟨z,i⟩ ⟨hl,hr,h₀,ha,hz,hi⟩
  exact ⟨hl,hr,h₀,ha.trans h,hz,hi⟩

theorem tag_incr (d : Family q J) (l r : ℝ) {A B : ℝ} (hp : 0≤A)
    {p : ℂ×ℕ} : p ∈ occurrences d l r B \ occurrences d l r A ↔
      l<p.1.re ∧ p.1.re<r ∧ A<p.1.im ∧ p.1.im≤B ∧ familySum d p.1=0 ∧ p.2<multiplicity d p.1 := by
  rcases p with ⟨z,i⟩
  constructor
  · rintro ⟨⟨hl,hr,h₀,hb,hz,hi⟩,hn⟩
    refine ⟨hl,hr,?_,hb,hz,hi⟩
    exact lt_of_not_ge (fun ha => hn ⟨hl,hr,h₀,ha,hz,hi⟩)
  · rintro ⟨hl,hr,ha,hb,hz,hi⟩
    exact ⟨⟨hl,hr,hp.trans_lt ha,hb,hz,hi⟩, fun hm => ha.not_ge hm.2.2.2.1⟩

/-- A contour can close in each unit interval. The expanded strip guards the
two vertical endpoints, and the set of distinct heights is finite. -/
theorem exists_good (d : Family q J) (l r : ℝ) {H : ℝ} (hH : 0<H) :
    ∃ h ∈ Ioo H (H+1), good d l r h := by
  let P := (occurrences d (l-1) (r+1) (H+1))
  let S : Set ℝ := (fun p : ℂ×ℕ => p.1.im) '' P
  have hfin : S.Finite := (finite_window_data d (l-1) (r+1) (H+1)).1.image _
  have hnot : ¬ Ioo H (H+1) ⊆ S := by
    intro hsub
    have hzero := measure_mono_null hsub (hfin.countable.measure_zero volume)
    simpa [Real.volume_Ioo] using hzero
  obtain ⟨h,hh,hs⟩ := Set.not_subset.mp hnot
  refine ⟨h,hh,?_⟩
  intro z hl hr he hz
  have hu := order_finite d z
  have ho : (analytic_familySum d z).order ≠ 0 := fun hzero =>
    ((analytic_familySum d z).order_eq_zero_iff.mp hzero) hz
  have hm : 0<multiplicity d z := by
    apply Nat.pos_of_ne_zero
    intro hzero
    change (analytic_familySum d z).order.toNat = 0 at hzero
    have hcast := ENat.natCast_toNat hu
    rw [hzero,Nat.cast_zero] at hcast
    exact ho hcast.symm
  apply hs
  exact ⟨(z,0),⟨by linarith,by linarith,he ▸ hH.trans hh.1,he ▸ hh.2.le,hz,hm⟩,he⟩

/-- The retained baseline strip result is reused directly. -/
theorem all_strips (hD : W4End.DenominatorInput) (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) : upperAt d l r := by
  obtain ⟨s,t,hst,hu⟩ := hD q J d hg
  exact W3End.upper_transfer d hst hu l r


/-- A bounded move to a zero-free height only costs O(H), uniformly over
where inside the next unit interval the contour is closed. -/
theorem scale_shoulder {H G : ℝ} (ht : 1≤H) (h₁ : H≤G) (h₂ : G≤H+1) :
    2*Real.pi*scale G ≤ 2*Real.pi*scale H + 3*H := by
  have hH : 0<H := by linarith
  have hG : 0<G := hH.trans_le h₁
  have h2 : G≤2*H := by linarith
  have hlog := Real.log_le_log hG h2
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hH.ne'] at hlog
  have hl1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hl2 := Real.log_le_sub_one_of_pos hH
  have hmul := mul_le_mul h₂ hlog (Real.log_nonneg (ht.trans h₁)) (by linarith : (0:ℝ)≤H+1)
  have hf (u : ℝ) : 2*Real.pi*scale u = u*Real.log u := by unfold scale; field_simp
  rw [hf,hf]
  nlinarith [mul_le_mul_of_nonneg_left hl1 hH.le]

/-- A contour bound with a first-order error on all good heights yields exactly
the eventual strict, real-height upper envelope in the denominator contract. -/
theorem upper_from_good_linear (d : Family q J) (l r : ℝ) {C : ℝ}
    (hC : 0≤C) (h : ∀ᶠ G : ℝ in atTop, good d l r G →
      (wholeCount d l r G:ℝ)* (2*Real.pi) ≤ G*Real.log G+C*G) : upperAt d l r := by
  obtain ⟨G₀,hG₀⟩ := eventually_atTop.mp h
  intro z hz
  have hlim := Real.tendsto_log_atTop.const_div_atTop (3+2*C)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop G₀,scale_eventually_pos,
    hlim.eventually_lt_const (sub_pos.mpr hz),eventually_gt_atTop (1:ℝ)] with H hh hH hs he h1
  obtain ⟨G,hG,hgood⟩ := exists_good d l r (by linarith : 0<H)
  have hnum := hG₀ G (hH.trans hG.1.le) hgood
  have hnext := scale_shoulder hh hG.1.le hG.2.le
  have hcm : C*G ≤ 2*C*H := by nlinarith [mul_le_mul_of_nonneg_left hG.2.le hC]
  have hc : (wholeCount d l r H:ℝ) ≤ wholeCount d l r G := by exact_mod_cast count_mono d l r hG.1.le
  have hf (u : ℝ) : 2*Real.pi*scale u = u*Real.log u := by unfold scale; field_simp
  rw [hf,hf] at hnext
  have hln := Real.log_pos h1
  have herr := (div_lt_iff₀ hln).mp he
  apply (div_lt_iff₀ hs).mpr
  apply (mul_lt_mul_iff_right₀ (by positivity : 0<2*Real.pi)).mp
  rw [show 2*Real.pi*(z*scale H) = z*(2*Real.pi*scale H) by ring,hf]
  nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0≤2*Real.pi),
    mul_lt_mul_of_pos_right herr (by linarith : 0<H)]

end W5Den
