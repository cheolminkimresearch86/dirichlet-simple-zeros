module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace W2Scales
open Filter Real Topology
noncomputable section

def W (T : ℝ) := log (log T)
def X (T : ℝ) := T ^ (W T ^ (-(1/8 : ℝ)))
def Z (T : ℝ) := T ^ (W T ^ (-(1/16 : ℝ)))

theorem W_atTop : Tendsto W atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

theorem fixed_length {a a' : ℝ} (ha : a < a') (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, T ^ a * X T ^ (2*r) ≤ T ^ a' := by
  have hz := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8 : ℝ))).comp W_atTop
  have he : Tendsto (fun T : ℝ => a + W T ^ (-(1/8 : ℝ)) * ((2*r:ℕ):ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add (hz.mul_const ((2*r:ℕ):ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ), he.eventually_lt_const ha] with T hT he'
  unfold X
  rw [← Real.rpow_mul_natCast (by linarith : 0≤T), ← Real.rpow_add (by linarith : 0<T)]
  exact Real.rpow_le_rpow_of_exponent_le hT he'.le

theorem length_loss_fixed {a' : ℝ} (ha : a' < 1) :
    Tendsto (fun T : ℝ => T^a' * (1+log T) / T) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  have h2 := (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).tendsto_div_nhds_zero
  have hh : Tendsto (fun T : ℝ => T ^ (-(1-a')) + log T / T ^ (1-a')) atTop (𝓝 0) := by
    simpa using h1.add h2
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [Real.rpow_neg hT.le, Real.rpow_sub hT, Real.rpow_one]
  field_simp [hT.ne', (Real.rpow_pos_of_pos hT a').ne']
  all_goals ring

theorem length_loss {a : ℝ} (ha : a < 1) (r : ℕ) (N : ℝ → ℕ)
    (hlen : ∀ᶠ T : ℝ in atTop, (N T:ℝ) ≤ T ^ a * X T ^ (2*r)) :
    Tendsto (fun T : ℝ => (N T:ℝ) * (1 + log (N T)) / T) atTop (𝓝 0) := by
  let a' := (a+1)/2
  have haa : a<a' := by dsimp [a']; linarith
  have hb : a'<1 := by dsimp [a']; linarith
  apply squeeze_zero' _ _ (length_loss_fixed hb)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    by_cases hn : N T=0
    · simp [hn]
    · have hn' : 1≤(N T:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_nonneg (mul_nonneg (by positivity) (by linarith [Real.log_nonneg hn'])) (by linarith)
  · filter_upwards [eventually_ge_atTop (1:ℝ), hlen, fixed_length haa r] with T hT hN hfix
    have hNp := hN.trans hfix
    have hNT := hNp.trans (show T ^ a' ≤ T from
      (Real.rpow_le_rpow_of_exponent_le hT hb.le).trans (Real.rpow_one T).le)
    apply div_le_div_of_nonneg_right _ (by linarith)
    by_cases hn : N T=0
    · simp only [hn,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith [Real.log_nonneg hT])
    · have hn' : 1 ≤ (N T:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      apply mul_le_mul hNp _ (by linarith [Real.log_nonneg hn']) (Real.rpow_nonneg (by linarith) _)
      linarith [Real.log_le_log (by linarith : 0 < (N T:ℝ)) hNT]

theorem log_power_atTop (c : ℝ) :
    Tendsto (fun T : ℝ => log T * W T ^ (-c)) atTop atTop := by
  apply ((tendsto_exp_div_rpow_atTop c).comp W_atTop).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),W_atTop.eventually_ge_atTop 0] with T ht hw
  change exp (log (log T)) / _ = _
  rw [exp_log (log_pos ht), rpow_neg hw, div_eq_mul_inv]

theorem X_atTop : Tendsto X atTop atTop := by
  apply (tendsto_exp_atTop.comp (log_power_atTop (1/8))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact (rpow_def_of_pos ht _).symm

theorem Z_atTop : Tendsto Z atTop atTop := by
  apply (tendsto_exp_atTop.comp (log_power_atTop (1/16))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact (rpow_def_of_pos ht _).symm

theorem loglog_X {T : ℝ} (hT : 1<T) (hw : 0 < W T) :
    log (log (X T)) = W T - (1/8) * log (W T) := by
  rw [X,log_rpow (by linarith), log_mul (rpow_pos_of_pos hw _).ne' (log_pos hT).ne', log_rpow hw]
  change _ + W T = _
  all_goals ring

theorem separated (r : ℕ) :
    Tendsto (fun T : ℝ => Z T / X T ^ (2*r)) atTop atTop := by
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp W_atTop
  have hb : Tendsto (fun T : ℝ => 1 - W T ^ (-(1/16:ℝ)) * ((2*r:ℕ):ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hsmall.mul_const ((2*r:ℕ):ℝ))
  apply (tendsto_exp_atTop.comp ((log_power_atTop (1/16)).atTop_mul_pos zero_lt_one hb)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),W_atTop.eventually_gt_atTop 0] with T hT hw
  have hpos : 0<T := by linarith
  have hc : W T ^ (-(1/8:ℝ)) = W T ^ (-(1/16:ℝ)) * W T ^ (-(1/16:ℝ)) := by
    rw [← Real.rpow_add hw]; norm_num
  change exp _ = T ^ _ / (T ^ _) ^ (2*r)
  rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_sub hpos, Real.rpow_def_of_pos hpos, hc]
  congr 1
  all_goals ring

theorem loglogX_ratio :
    Tendsto (fun T : ℝ => log (log (X T)) / W T) atTop (𝓝 1) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp W_atTop
  have h' : Tendsto (fun T : ℝ => 1 - (1/8:ℝ)*(log (W T) / W T)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_mul (1/8:ℝ))
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), W_atTop.eventually_gt_atTop 0] with T hT hw
  rw [loglog_X hT hw]
  field_simp [hw.ne']
  all_goals ring

/-- Replacing an increasing positive real cutoff by its natural floor has vanishing log error. -/
theorem floor_log_ratio {Y : ℝ → ℝ} {a : ℝ} (hY : Tendsto Y atTop atTop)
    (hl : Tendsto (fun T : ℝ => log (Y T) / log T) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ => log (⌊Y T⌋₊ : ℝ) / log T) atTop (𝓝 a) := by
  have hq := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp hY
  have hk : Tendsto (fun T : ℝ => log ((⌊Y T⌋₊:ℝ) / Y T)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hq
  have hsmall := hk.div_atTop Real.tendsto_log_atTop
  apply (show Tendsto (fun T : ℝ => log ((⌊Y T⌋₊:ℝ) / Y T) / log T + log (Y T)/log T)
    atTop (𝓝 a) by simpa using hsmall.add hl).congr'
  filter_upwards [hY.eventually_ge_atTop 1] with T hy
  have hp : 0<(⌊Y T⌋₊:ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hy
  rw [Real.log_div hp.ne' (by linarith)]
  all_goals ring

theorem high_log_ratio {a : ℝ} (ha : 0<a) :
    Tendsto (fun T : ℝ => log (⌊T ^ a⌋₊:ℝ) / log T) atTop (𝓝 a) := by
  apply floor_log_ratio (tendsto_rpow_atTop ha)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [Real.log_rpow (by linarith),mul_div_cancel_right₀ _ (Real.log_pos hT).ne']

theorem low_log_ratio :
    Tendsto (fun T : ℝ => log (⌊Z T⌋₊:ℝ) / log T) atTop (𝓝 0) := by
  apply floor_log_ratio Z_atTop
  apply ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp W_atTop).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  rw [Z,Real.log_rpow (by linarith),mul_div_cancel_right₀ _ (Real.log_pos hT).ne']
  rfl

end
end W2Scales
