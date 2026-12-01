module

public import W7FilteredGrid

public section

noncomputable section
open scoped BigOperators Topology
open Set MeasureTheory Filter SelectedEnergy.Analytic W2Selection W2Coeff
namespace W7Filter
variable {q J : ℕ} [NeZero q]

/-- R4 rejection rate with the constants exposed; imports precisely per-component R1 and
R3 rates and integrability. They can hold with arbitrary family-dependent constants. -/
theorem grid_rate (d : Family q J) (Y : ℝ → Fin J → ℝ → ℝ) {R : ℝ} (hr : 0<R)
    {E H : ℝ} (he : ∀ᶠ T : ℝ in atTop, ∀ j,
      IntegrableOn (fun v => |Y T j v-proxy (d.χ j) T v|) (omega T) ∧
      (∫ v in omega T, |Y T j v-proxy (d.χ j) T v|) ≤ V T*E*W T^(-(3/8:ℝ)))
    (hh : ∀ᶠ T : ℝ in atTop, ∀ j,
      IntegrableOn (fun v => |deriv (Y T j) v|) (omega T) ∧
      (∫ v in omega T, |deriv (Y T j) v|) ≤ V T*H*W T^(-(1/2:ℝ))) :
    ∀ᶠ T : ℝ in atTop, ((discarded d (Y T) T R).card:ℝ)/V T ≤
      (4*((J:ℝ)*E)/R)*W T^(-(5/16:ℝ)) + (4*((J:ℝ)*H))*W T^(-(7/16:ℝ)) := by
  filter_upwards [he,hh,eventually_gt_atTop (1:ℝ),W2Scales.W_atTop.eventually_gt_atTop 0,
    W4Blocks.V_infty.eventually_ge_atTop R] with T he hh ht hw hv
  apply rate_algebra (show 0<W T from hw) (hr.trans_le hv) hr
  let e j v := |Y T j v-proxy (d.χ j) T v|
  let h j v := |deriv (Y T j) v|
  apply (discarded_count d (Y T) ht hr hv (fun v => ∑ j, e j v) (fun _ => rfl)
    (fun v => ∑ j,h j v) (fun _ => rfl)
    (integrable_finsetSum _ fun j _ => (he j).1)
    (integrable_finsetSum _ fun j _ => (hh j).1) (fun j => (hh j).1)).trans
  rw [integral_finsetSum _ (fun j _ => (he j).1),integral_finsetSum _ (fun j _ => (hh j).1)]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hr.le
    calc _ ≤ ∑ _ : Fin J, V T*E*W T^(-(3/8:ℝ)) := Finset.sum_le_sum fun i _ => (he i).2
         _ = _ := by simp; ring
  · calc _ ≤ ∑ _ : Fin J, V T*H*W T^(-(1/2:ℝ)) := Finset.sum_le_sum fun i _ => (hh i).2
         _ = _ := by simp; ring

theorem grid_vanish (d : Family q J) (Y : ℝ → Fin J → ℝ → ℝ) {R E H : ℝ}
    (hrate : ∀ᶠ T : ℝ in atTop, ((discarded d (Y T) T R).card:ℝ)/V T ≤
      (4*((J:ℝ)*E)/R)*W T^(-(5/16:ℝ)) + (4*((J:ℝ)*H))*W T^(-(7/16:ℝ))) :
    Tendsto (fun T : ℝ => ((discarded d (Y T) T R).card:ℝ)/V T) atTop (𝓝 0) := by
  have h1 := ((tendsto_rpow_neg_atTop (by norm_num : 0<(5/16:ℝ))).comp W2Scales.W_atTop).const_mul (4*((J:ℝ)*E)/R)
  have h2 := ((tendsto_rpow_neg_atTop (by norm_num : 0<(7/16:ℝ))).comp W2Scales.W_atTop).const_mul (4*((J:ℝ)*H))
  have lim := h1.add h2
  simp only [Function.comp_apply,mul_zero,add_zero] at lim
  apply squeeze_zero' _ hrate lim
  filter_upwards [W4Blocks.V_infty.eventually_gt_atTop 0] with T hv
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hv)

end W7Filter
