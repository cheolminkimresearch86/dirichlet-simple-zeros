module

public import SelectedAnalysis.W2Denominator
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

noncomputable section
namespace W2Dyadic
open W2Denominator Filter Topology SelectedEnergy.Analytic

theorem half_scale :
    Tendsto (fun H : ℝ => scale (H/2) / scale H) atTop (𝓝 (1/2)) := by
  have hz := (Real.tendsto_log_atTop.const_div_atTop (Real.log 2))
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  have h' := h.div_const 2
  simp only [sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with H hH
  have h0 : H ≠ 0 := by linarith
  have hL := (Real.log_pos hH).ne'
  simp only [scale,Real.log_div h0 (by norm_num : (2:ℝ)≠0)]
  field_simp [Real.pi_ne_zero]
  <;> ring

private def lower (f : ℝ → ℝ) (c : ℝ) :=
  ∀ y<c, ∀ᶠ H : ℝ in atTop, y < f H / scale H

private theorem half_top : Tendsto (fun H : ℝ => H/2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

private theorem step {f : ℝ → ℝ} {b c : ℝ} (hb : 0<b) (hc : 0≤c)
    (previous : lower f c) (delta : lower (fun T => f (2*T)-f T) b) :
    lower f ((b+c)/2) := by
  intro y hy
  obtain ⟨z,hz,hzb⟩ := exists_between (show max (2*y) 0 < b+c by
    exact max_lt (by linarith) (by linarith))
  let e := (b+c-z)/2
  have he : 0 < e := by dsimp [e]; linarith
  have hsum : b-e + (c-e) = z := by dsimp [e]; ring
  have hpos : 0<z := (le_max_right _ _).trans_lt hz
  have hlim := half_scale.const_mul z
  have hgreater : ∀ᶠ H : ℝ in atTop, y < z * (scale (H/2)/scale H) :=
    hlim.eventually_const_lt (by linarith [ (le_max_left (2*y) 0).trans_lt hz ])
  filter_upwards [half_top.eventually (previous (c-e) (by linarith)),
    half_top.eventually (delta (b-e) (by linarith)),half_top.eventually scale_eventually_pos,
    scale_eventually_pos,hgreater] with H hp hd hs hh hbound
  rw [show 2*(H/2)=H by ring] at hd
  rw [sub_div] at hd
  have ho : z < f H / scale (H/2) := by rw [←hsum]; linarith
  have hrat := mul_lt_mul_of_pos_right ho (div_pos hs hh)
  calc y < z * (scale (H/2)/scale H) := hbound
       _ < _ := hrat
       _ = f H / scale H := by field_simp [hs.ne',hh.ne']

/-- All real heights, with finitely many backward halvings chosen before the height limit. -/
theorem sum_windows (f : ℝ → ℝ) (h0 : ∀ x, 0≤f x) {b : ℝ} (hb : 0<b)
    (delta : ∀ y<b, ∀ᶠ T : ℝ in atTop, y < (f (2*T)-f T)/scale T) :
    ∀ y<b, ∀ᶠ H : ℝ in atTop, y < f H / scale H := by
  let c := fun k : ℕ => b*(1-(1/2:ℝ)^k)
  have hp : ∀ k, 0 ≤ c k := fun k => mul_nonneg hb.le (sub_nonneg.mpr
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have hh : ∀ k, lower f (c k) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp [c] at hy
      exact scale_eventually_pos.mono fun x hx => hy.trans_le (div_nonneg (h0 x) hx.le)
    | succ k ih =>
      have e : c (k+1) = (b+c k)/2 := by dsimp [c]; rw [pow_succ]; ring
      rw [e]
      exact step hb (hp k) ih delta
  have hc : Tendsto c atTop (𝓝 b) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
    simpa [c] using ht.const_mul b
  intro y hy
  obtain ⟨k,hk⟩ := (hc.eventually_const_lt hy).exists
  exact hh k y hk

theorem family_from_dyadic {q J : ℕ} [NeZero q] (d : Family q J) (l r b : ℝ)
    (hl : l<1/2) (hr : 1/2<r) (hb : 0<b)
    (hd : ∀ y<b, ∀ᶠ T : ℝ in atTop, y < ((oddCount d (2*T):ℝ) - oddCount d T)/scale T)
    (hn : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/scale H < z) :
    (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) ∧
      b ≤ liminf (oddProportion d l r) atTop :=
  family_ratio d l r b hl hr hb (sum_windows _ (fun _ => Nat.cast_nonneg _) hb hd) hn

end W2Dyadic
