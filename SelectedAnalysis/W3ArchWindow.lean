module

public import SelectedAnalysis.W2ExplicitBridge

@[expose] public section

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace W3ArchWindow
open W2Coeff W2Window W2Calls

/-- Real archimedean integral after evaluating the literal paper transform on ℝ. -/
def arch (B K : ℝ → ℝ) (T v : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ r : ℝ, K (v - cT T * r) * B r

private theorem one_sided_log {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hle : b ≤ a) :
    log a - log b ≤ a-b := by
  have hb0 : 0 < b := by linarith
  have ha0 := hb0.trans_le hle
  rw [←Real.log_div ha0.ne' hb0.ne']
  calc log (a/b) ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
       _ = (a-b)/b := by field_simp
       _ ≤ a-b := div_le_self (sub_nonneg.mpr hle) hb

private theorem log_lip {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |log a - log b| ≤ |a-b| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by linarith) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact one_sided_log ha hb h
  · rw [abs_sub_comm,abs_sub_comm a b]
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (by linarith) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact one_sided_log hb ha h

private theorem bracket_shift {B : ℝ → ℝ} {C T c t : ℝ}
    (hb : ∀ r, |B r - log (3+|r|)| ≤ C) (hT : 1 ≤ T) (hc : 1 ≤ c)
    (ht : T ≤ t) (h2 : t ≤ 2*T) (x : ℝ) :
    |B (t-x/c) - log T| ≤ (C+4) + |x| := by
  let r := t-x/c
  have ht0 : 0 ≤ t := by linarith
  have hd : |log (3+|r|) - log (3+|t|)| ≤ |x| := by
    apply (log_lip (by linarith [abs_nonneg r]) (by linarith [abs_nonneg t])).trans
    rw [show 3+|r|-(3+|t|)=|r|-|t| by ring]
    apply (abs_abs_sub_abs_le_abs_sub r t).trans
    rw [show r-t= -(x/c) by dsimp [r]; ring,abs_neg,abs_div,abs_of_pos (by linarith : 0<c)]
    exact div_le_self (abs_nonneg _) hc
  have hT0 : 0<T := by linarith
  have h3 : 0<3+|t| := by positivity
  have hl : |log (3+|t|)-log T| ≤ 4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hT0 (by rw [abs_of_nonneg ht0]; linarith))),
      ← Real.log_div h3.ne' hT0.ne']
    have hx := Real.log_le_sub_one_of_pos (div_pos h3 hT0)
    have hy : (3+|t|)/T ≤ 5 := (div_le_iff₀ hT0).mpr (by rw [abs_of_nonneg ht0]; linarith)
    linarith
  calc
    _ ≤ |B r-log (3+|r|)| + |log (3+|r|)-log T| := abs_sub_le _ _ _
    _ ≤ C + (|log (3+|r|)-log (3+|t|)|+|log (3+|t|)-log T|) :=
      add_le_add (hb _) (abs_sub_le _ _ _)
    _ ≤ _ := by linarith

private theorem rescale (B K : ℝ→ℝ) {T : ℝ} (hT : 1 < T) (v : ℝ) :
    arch B K T v = (log T)⁻¹ * ∫ x : ℝ, K x * B (v / cT T - x / cT T) := by
  let c := cT T
  have hc : 0<c := div_pos (Real.log_pos hT) (by positivity)
  let f := fun x : ℝ => K x * B (v/c - x/c)
  have e : (∫ r : ℝ, K (v-c*r) * B r) = ∫ r : ℝ, f (v-c*r) := by
    congr 1
    funext r
    simp only [f, sub_div, mul_div_cancel_left₀ r hc.ne']
    ring_nf
  have tr : (∫ y : ℝ, f (v-y)) = ∫ x : ℝ, f x := by
    simpa only [sub_eq_add_neg,add_comm] using
      (integral_neg_eq_self (fun y => f (y+v)) volume).trans (integral_add_right_eq_self f v)
  unfold arch
  change (2*π)⁻¹ * (∫ r : ℝ, K (v-c*r)*B r) = _
  rw [e, Measure.integral_comp_mul_left (fun y => f (v-y)) c, tr,
    smul_eq_mul,abs_of_pos (inv_pos.mpr hc)]
  change _ = (log T)⁻¹ * ∫ x : ℝ, f x
  dsimp only [c,cT]
  field_simp

theorem bound (B : ℝ→ℝ) (hcont : Continuous B) {C : ℝ}
    (hb : ∀ r, |B r-log (3+|r|)| ≤ C) (K : SchwartzMap ℝ ℝ)
    {T v : ℝ} (hT : 1 < T) (hc : 1 ≤ cT T) (hl : T ≤ v / cT T) (hu : v / cT T ≤ 2*T) :
    |arch B K T v - ∫ x : ℝ, K x| ≤
      (log T)⁻¹ * (∫ x : ℝ, |K x| *((C+4)+|x|)) := by
  let c := cT T
  let b := fun x : ℝ => B (v/c-x/c)-log T
  let g := fun x : ℝ => |K x| *((C+4)+|x|)
  have hg : Integrable g := by
    have h1 : Integrable (fun x : ℝ => |K x| *(C+4)) := K.integrable.norm.mul_const _
    have h2 : Integrable (fun x : ℝ => |x| *|K x|) := by
      simpa [Real.norm_eq_abs] using K.integrable_pow_mul volume 1
    convert h1.add h2 using 1
    funext x
    change |K x| * ((C+4)+|x|) = |K x| * (C+4) + |x| * |K x|
    ring
  have hp x : |K x*b x| ≤ g x := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact bracket_shift hb hT.le hc hl hu x
  have hbcont : Continuous b := (hcont.comp (continuous_const.sub (continuous_id.div_const _))).sub continuous_const
  have hf : Integrable (fun x => K x*b x) := hg.mono' (K.continuous.mul hbcont).aestronglyMeasurable
    (Eventually.of_forall hp)
  have hmass := K.integrable (μ := volume)
  have hconst := hmass.mul_const (log T)
  have hx : (∫ x : ℝ, K x * B (v/c-x/c)) =
        (∫ x : ℝ, K x*b x) + (∫ x : ℝ, K x) * log T := by
    rw [←integral_mul_const, ← integral_add hf hconst]
    congr 1
    funext x
    dsimp only [b]
    ring
  rw [rescale B K hT, hx, show (log T)⁻¹ * ((∫ x : ℝ, K x*b x) + (∫ x : ℝ, K x)*log T)
        - ∫ x : ℝ, K x = (log T)⁻¹*(∫ x : ℝ, K x*b x) by field_simp [(log_pos hT).ne'] <;> ring]
  rw [abs_mul,abs_of_pos (inv_pos.mpr (log_pos hT))]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (log_pos hT)).le
  have le := (norm_integral_le_integral_norm (μ:=volume) (fun x : ℝ => K x*b x)).trans
    (integral_mono hf.norm hg hp)
  simpa only [Real.norm_eq_abs] using le

/-- One bound for any physical centre and all scales c_T≥1. -/
theorem scaled_growth (B : ℝ→ℝ) {C : ℝ} (hb : ∀ r, |B r-log (3+|r|)| ≤ C)
    (K : SchwartzMap ℝ ℝ) :
    ∃ A D : ℝ, 0≤D ∧ ∀ {T : ℝ}, 1<T → 1≤cT T → ∀ v : ℝ,
      arch B K T v ≤ (log T)⁻¹ * (A+D*log (3+|v/cT T|)) := by
  let I0 := ∫ x : ℝ, |K x|
  let I1 := ∫ x : ℝ, |x| * |K x|
  have h0 : Integrable (fun x : ℝ => |K x|) := K.integrable.norm
  have h1 : Integrable (fun x : ℝ => |x| * |K x|) := by
    simpa only [pow_one,Real.norm_eq_abs] using K.integrable_pow_mul volume 1
  have hn : 0≤I0 := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨I0*C+I1,I0,hn,?_⟩
  intro T hT hc v
  have hi := (inv_pos.mpr (log_pos hT)).le
  let L := log (3+|v/cT T|)
  have hl (x : ℝ) : |B (v/cT T-x/cT T)| ≤ C+L+|x| := by
    let y := v/cT T-x/cT T
    have e : |log (3+|y|)-log (3+|v/cT T|)| ≤ |x| := by
      apply (log_lip (by linarith [abs_nonneg y]) (by linarith [abs_nonneg (v/cT T)])).trans
      rw [show 3+|y|-(3+|v/cT T|)=|y|-|v/cT T| by ring]
      apply (abs_abs_sub_abs_le_abs_sub y (v/cT T)).trans
      rw [show y - v/cT T = -(x/cT T) by dsimp [y]; ring,abs_neg,abs_div,abs_of_pos (by linarith : 0<cT T)]
      exact div_le_self (abs_nonneg _) hc
    have z := abs_sub_le (B y) (log (3+|y|)) 0
    rw [sub_zero,sub_zero, abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg y]))] at z
    have e' := (le_abs_self _).trans e
    dsimp only [L]
    linarith [hb y]
  have ig := (h0.mul_const (C+L)).add h1
  have fbound : (∫ x:ℝ,K x * B (v/cT T-x/cT T)) ≤ I0*(C+L)+I1 := by
    apply (le_abs_self _).trans
    have b := norm_integral_le_of_norm_le (f:=fun x : ℝ => K x*B (v/cT T-x/cT T)) ig
      (Eventually.of_forall (fun x => (by
        change |K x*B (v/cT T-x/cT T)| ≤ |K x| *(C+L)+|x| * |K x|
        rw [abs_mul]
        calc _ ≤ |K x| *(C+L+|x|) := mul_le_mul_of_nonneg_left (hl x) (abs_nonneg _)
             _ = _ := by ring)))
    simpa [Pi.add_apply,integral_add (h0.mul_const (C+L)) h1,integral_mul_const,I0,I1,
      Real.norm_eq_abs] using b
  rw [rescale B K hT v]
  exact (mul_le_mul_of_nonneg_left fbound hi).trans_eq (by dsimp only [L]; ring)

theorem fixed_growth (B : ℝ→ℝ) {C : ℝ} (hb : ∀ r, |B r-log (3+|r|)| ≤ C)
    (K : SchwartzMap ℝ ℝ) {T : ℝ} (hT : 1<T) (hc : cT T=1) :
    ∃ A D : ℝ, 0≤D ∧ ∀ v : ℝ, arch B K T v ≤ A + D * log (3+|v|) := by
  obtain ⟨A,D,hD,b⟩ := scaled_growth B hb K
  refine ⟨(log T)⁻¹*A,(log T)⁻¹*D,mul_nonneg (inv_pos.mpr (log_pos hT)).le hD,?_⟩
  intro v
  have h := b hT (by rw [hc]) v
  simpa [hc,mul_add,mul_assoc] using h

theorem expanded_bound (B : ℝ→ℝ) {C : ℝ} (hb : ∀ r, |B r-log (3+|r|)| ≤ C)
    (K : SchwartzMap ℝ ℝ) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc (T-1) (2*T+1),
      arch B K T (cT T*t) ≤ M := by
  obtain ⟨A,D,hD,b⟩ := scaled_growth B hb K
  refine ⟨|A|+2*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*π),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hc hl
  have ht : 1<T := by linarith
  have hp := log_pos ht
  have hn : 1≤cT T := (le_div_iff₀ (by positivity : (0:ℝ)<2*π)).2 (by simpa using hc)
  have hcn : cT T ≠ 0 := by linarith
  intro t h
  have hx : log (3+|t|) ≤ 2*log T := by
    rw [abs_of_nonneg (by linarith [h.1] : 0≤t)]
    have e := log_le_log (show 0<3+t by linarith [h.1]) (show 3+t≤T^2 by nlinarith [h.2,sq_nonneg (T-2)])
    simpa only [log_pow,Nat.cast_ofNat] using e
  have e := b ht hn (cT T*t)
  rw [mul_div_cancel_left₀ t hcn] at e
  refine e.trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hx hD,le_abs_self A,mul_le_mul_of_nonneg_left hl (abs_nonneg A)]

end W3ArchWindow
