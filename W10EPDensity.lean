module

public import W10EPFirstStage
public import W10EPSecondCost

@[expose] public section

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped SchwartzMap Topology Convolution ContDiff
open W10EPFour W10EPFirstStage W10EPKernels W10EPBandCost

namespace W10EPDensity

def Admissible (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Even f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧
  0 < f 0 ∧ ∀ u, 1 ≤ |u| → hat f u ≤ 0

def cost (f : ℝ → ℝ) := objective (hat f)

def spec (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    {ν : ℝ} (hν : 0 < ν) : 𝓢(ℝ, ℝ) :=
  ((autocorr_compact hν).convolution (ContinuousLinearMap.mul ℝ ℝ) wc).toSchwartzMap
    ((autocorr_compact hν).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      ((autocorr hν).smooth ⊤) wi.locallyIntegrable)

def restored (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    {ν : ℝ} (hν : 0 < ν) : 𝓢(ℝ, ℝ) := by
  let s := spec w wi wc hν
  let z := fun u : ℝ => (1+2*ν) * s ((1+2*ν)*u)
  have hz : 0 < 1+2*ν := by positivity
  have hsc : HasCompactSupport (s : ℝ → ℝ) :=
    (autocorr_compact hν).convolution (ContinuousLinearMap.mul ℝ ℝ) wc
  have hzc : HasCompactSupport z := (hsc.comp_smul hz.ne').mul_left
  have hzsm : ContDiff ℝ ∞ z :=
    contDiff_const.mul ((s.smooth ⊤).comp (contDiff_const.mul contDiff_id))
  exact hzc.toSchwartzMap hzsm

theorem restored_eq (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    {ν : ℝ} (hν : 0 < ν) (u : ℝ) :
    restored w wi wc hν u = (1+2*ν) * W10EPSecondCost.smooth (autocorr hν) w ((1+2*ν)*u) := rfl

theorem restored_even (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    (we : Function.Even w) {ν : ℝ} (hν : 0 < ν) :
    Function.Even (restored w wi wc hν : ℝ → ℝ) := by
  intro x
  change (1+2*ν) * convR (autocorr hν) w ((1+2*ν)*(-x)) = _
  rw [mul_neg, conv_even _ _ (autocorr_even _) we]
  rfl

theorem inv_restored (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    (we : Function.Even w) {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    inverse (restored w wi wc hν) x =
    invR (ψ hν) ((1+2*ν)⁻¹*x) ^ 2 * invR w ((1+2*ν)⁻¹*x) := by
  have hscale : 0 < 1+2*ν := by positivity
  have eqn : (restored w wi wc hν : ℝ → ℝ) =
      dilate (convR (autocorr hν) w) (1+2*ν)⁻¹ := by
    funext u
    change (1+2*ν) * convR (autocorr hν) w ((1+2*ν)*u) = _
    simp [dilate, div_inv_eq_mul, mul_comm]
  rw [show (inverse (restored w wi wc hν) : ℝ → ℝ) = _ from inverse_eq _,
    eqn, inv_dilate _ (inv_pos.mpr hscale), inv_conv _ _ (autocorr hν).integrable wi
      (autocorr_even _) we, inv_autocorr]

theorem inv_psi_zero {ν : ℝ} (hν : 0 < ν) : invR (ψ hν) 0 = 1 := by
  rw [← hat_eq_invR _ (ψ_even _)]
  exact (hat_zero _).trans (ψ_mass hν)

theorem test_hat (w : ℝ → ℝ) (wi : Integrable w) (wc : HasCompactSupport w)
    (we : Function.Even w) {ν : ℝ} (hν : 0 < ν) :
    hat (inverse (restored w wi wc hν)) = restored w wi wc hν := by
  funext u
  exact congrArg Complex.re (congrFun (transform_inverse _ (restored_even _ _ _ we _)) u)

theorem fixed_stage (c : ℝ) (lower : ∀ s : 𝓢(ℝ,ℝ), Admissible s → c*s 0 ≤ cost s)
    (w : ℝ → ℝ) (wh : Continuous w) (wc : HasCompactSupport w) (we : Function.Even w)
    (wn : ∀ u, 1 ≤ |u| → w u ≤ 0) (inn : ∀ x, 0 ≤ invR w x) (iw0 : 0 < invR w 0) :
    c * invR w 0 ≤ objective w := by
  let wi : Integrable w := wh.integrable_of_hasCompactSupport wc
  let ν := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < ν n := by dsimp [ν]; positivity
  have hv : Tendsto ν atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n => 2*ν n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul hv
  obtain ⟨M, hM⟩ := (wc.norm.isCompact_range wh.norm).bddAbove
  have hm (u : ℝ) : ‖w u‖ ≤ M := hM (mem_range_self u)
  let b := fun n => (autocorr (hp n) : ℝ → ℝ)
  have tend := W10EPSecondCost.restored_cost w wh hm b (fun n => 2*ν n) hr
    (fun n => autocorr_nonneg (hp n)) (fun n => autocorr_mass (hp n))
    (fun n => autocorr_support (hp n))
  apply ge_of_tendsto tend
  filter_upwards with n
  let S := restored w wi wc (hp n)
  let f := inverse S
  have weS := restored_even w wi wc we (hp n)
  have f0 : f 0 = invR w 0 := by
    simpa only [mul_zero, inv_psi_zero, one_pow, one_mul] using inv_restored w wi wc we (hp n) 0
  have fh : hat f = S := test_hat w wi wc we (hp n)
  have good : Admissible f := by
    refine ⟨f.continuous, inverse_even _ weS, ?_, f.integrable, f0 ▸ iw0, ?_⟩
    · intro x
      rw [show f x = _ from inv_restored w wi wc we (hp n) x]
      exact mul_nonneg (sq_nonneg _) (inn _)
    · intro u hu
      rw [fh, restored_eq]
      exact W10EPSecondCost.restored_outer (by positivity) (autocorr_nonneg (hp n))
        (autocorr_support (hp n)) wn u hu
  have bound := lower f good
  rw [f0, cost, fh] at bound
  exact bound

/-- Transfer of every homogeneous Schwartz bound to the full real CMR class. -/
theorem full_class (c : ℝ) (lower : ∀ s : 𝓢(ℝ,ℝ), Admissible s → c * s 0 ≤ cost s)
    (h : ℝ → ℝ) (ha : Admissible h) : c * h 0 ≤ cost h := by
  rcases ha with ⟨hc, he, hn, hi, h0, hs⟩
  have hz := approx_at_zero h hi hc.continuousAt
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hz) (profile_cost_limit h hi he)
  filter_upwards [eventually_gt_atTop (0:ℕ), hz.eventually_const_lt h0] with n hnat hpos
  have ht : 0 < (n:ℝ) := by exact_mod_cast hnat
  have inv := inv_profile h hi he ht
  rw [← inv] at hpos ⊢
  apply fixed_stage c lower _ (profile_continuous h hi he n) (profile_compact _ ht)
    (profile_even h he n) (profile_nonpos _ hs n) _ hpos
  intro x
  rw [inv]
  exact approx_nonneg h hn ht.le x

end W10EPDensity
