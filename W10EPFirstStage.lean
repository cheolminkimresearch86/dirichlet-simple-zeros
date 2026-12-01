module

public import W10EPKernels
public import W10EPBandCost

@[expose] public section

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped SchwartzMap Topology Convolution
open W10EPFour W10EPKernels

namespace W10EPFirstStage

def hat (h : ℝ → ℝ) (u : ℝ) := (transform h u).re

theorem hat_eq_invR (h : ℝ → ℝ) (he : Function.Even h) : hat h = invR h := by
  funext u
  rw [invR, even_inv_eq h he]
  rfl

theorem hat_even (h : ℝ → ℝ) (he : Function.Even h) : Function.Even (hat h) := by
  rw [hat_eq_invR h he]
  exact even_inv _ he

theorem hat_continuous (h : ℝ → ℝ) (hi : Integrable h) (he : Function.Even h) :
    Continuous (hat h) := by rw [hat_eq_invR h he]; exact continuous_inv _ hi

theorem hat_conv (a b : ℝ → ℝ) (ai : Integrable a) (bi : Integrable b)
    (ae : Function.Even a) (be : Function.Even b) (u : ℝ) :
    hat (convR a b) u = hat a u * hat b u := by
  rw [hat_eq_invR _ (conv_even _ _ ae be), hat_eq_invR _ ae,
    hat_eq_invR _ be, inv_conv _ _ ai bi ae be]

def kernel (t x : ℝ) := t * K (t*x)

def approx (h : ℝ → ℝ) (t : ℝ) := convR (kernel t) h

def profile (h : ℝ → ℝ) (t u : ℝ) := hat h u * g (u/t)

theorem kernel_even (t : ℝ) : Function.Even (kernel t) := by
  intro x
  simp only [kernel, mul_neg, K_even (t*x)]

theorem kernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (kernel t) :=
  (K.integrable.comp_mul_left' ht.ne').const_mul _

theorem kernel_hat {t : ℝ} (ht : 0 < t) (u : ℝ) : hat (kernel t) u = g (u/t) := by
  rw [hat_eq_invR _ (kernel_even _)]
  have deq : kernel t = dilate K t⁻¹ := by
    funext x
    simp [kernel, dilate, div_inv_eq_mul, mul_comm]
  rw [deq, inv_dilate K (inv_pos.mpr ht), ← hat_eq_invR K K_even]
  unfold hat
  rw [K_transform]
  simp [liftR, div_eq_inv_mul]

theorem approx_hat (h : ℝ → ℝ) (hi : Integrable h) (he : Function.Even h)
    {t : ℝ} (ht : 0 < t) : hat (approx h t) = profile h t := by
  funext u
  rw [approx, hat_conv _ _ (kernel_integrable ht) hi (kernel_even _) he, kernel_hat ht]
  exact mul_comm _ _

theorem approx_nonneg (h : ℝ → ℝ) (hn : ∀ x, 0 ≤ h x) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ approx h t x := integral_nonneg fun y => mul_nonneg (mul_nonneg ht (K_nonneg (t*y))) (hn (x-y))

theorem approx_even (h : ℝ → ℝ) (he : Function.Even h) (t : ℝ) : Function.Even (approx h t) :=
  conv_even _ _ (kernel_even _) he

theorem approx_integrable (h : ℝ → ℝ) (hi : Integrable h) {t : ℝ} (ht : 0 < t) :
    Integrable (approx h t) := (kernel_integrable ht).integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) hi

theorem approx_continuous (h : ℝ → ℝ) (hi : Integrable h) {t : ℝ} (ht : 0 < t) :
    Continuous (approx h t) := by
  have bound : BddAbove (range fun x => ‖kernel t x‖) := by
    refine ⟨t * SchwartzMap.seminorm ℝ 0 0 K, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa [kernel, norm_mul, Real.norm_of_nonneg ht.le] using
      mul_le_mul_of_nonneg_left (K.norm_le_seminorm ℝ (t*x)) ht.le
  exact bound.continuous_convolution_left_of_integrable _
    (continuous_const.mul (K.continuous.comp (continuous_const.mul continuous_id))) hi

theorem profile_continuous (h : ℝ → ℝ) (hi : Integrable h) (he : Function.Even h) (t : ℝ) :
    Continuous (profile h t) :=
  (hat_continuous _ hi he).mul (g.continuous.comp (continuous_id.div_const _))

theorem profile_even (h : ℝ → ℝ) (he : Function.Even h) (t : ℝ) :
    Function.Even (profile h t) := by
  intro u
  simp only [profile, hat_even _ he u, neg_div, g_even (u/t)]

theorem profile_nonpos (h : ℝ → ℝ) (hs : ∀ u, 1 ≤ |u| → hat h u ≤ 0)
    (t u : ℝ) (hu : 1 ≤ |u|) : profile h t u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (hs u hu) (g_nonneg _)

theorem profile_compact (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (profile h t) := by
  have hc := g_compact.comp_smul (inv_ne_zero ht.ne')
  have hc' : HasCompactSupport (fun x : ℝ => g (x / t)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hc
  exact hc'.mul_left

theorem inv_profile (h : ℝ → ℝ) (hi : Integrable h) (he : Function.Even h)
    {t : ℝ} (ht : 0 < t) : invR (profile h t) = approx h t := by
  have hc := approx_continuous _ hi ht
  have ha := approx_integrable _ hi ht
  have hev := approx_even _ he t
  have wp : Integrable (profile h t) := (profile_continuous _ hi he t).integrable_of_hasCompactSupport (profile_compact _ ht)
  have eqt : 𝓕 (liftR (approx h t)) = liftR (profile h t) := by
    rw [← approx_hat _ hi he ht]
    funext u
    exact (real_of_even _ hev u).symm
  have hf : Integrable (𝓕 (liftR (approx h t))) := eqt ▸ wp.ofReal
  have eq := (Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq ha.ofReal hf
  change 𝓕⁻ (𝓕 (liftR (approx h t))) = liftR (approx h t) at eq
  rw [eqt] at eq
  exact funext fun x => congrArg Complex.re (congrFun eq x)

theorem approx_at_zero (h : ℝ → ℝ) (hi : Integrable h) (hc : ContinuousAt h 0) :
    Tendsto (fun n : ℕ => approx h n 0) atTop (𝓝 (h 0)) := by
  apply (cutoff_at_zero h hi hc).congr
  intro n
  apply integral_congr_ae
  filter_upwards with x
  change h (-x) * _ = kernel _ x * h (0-x)
  rw [zero_sub]
  exact mul_comm _ _

theorem profile_cost_limit (h : ℝ → ℝ) (hi : Integrable h) (he : Function.Even h) :
    Tendsto (fun n : ℕ => W10EPBandCost.objective (profile h n)) atTop
      (𝓝 (W10EPBandCost.objective (hat h))) :=
  W10EPBandCost.first_cutoff _ (hat_continuous _ hi he) g g_zero

end W10EPFirstStage
