module

public import W10EPFourCore
public import W10EPApprox

@[expose] public section

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped SchwartzMap Topology Convolution
open W10EPFour

namespace W10EPKernels

/-- Autocorrelation of the even nonnegative normalized frequency bump. -/
def autocorr {r : ℝ} (hr : 0 < r) : 𝓢(ℝ, ℝ) :=
  spectrum (ψ hr) (bump hr).integrable_normed (bump hr).hasCompactSupport_normed hr

theorem autocorr_apply {r : ℝ} (hr : 0 < r) (u : ℝ) :
    autocorr hr u = ∫ x : ℝ, ψ hr x * ψ hr (u-x) := rfl

theorem autocorr_even {r : ℝ} (hr : 0 < r) : Function.Even (autocorr hr : ℝ → ℝ) :=
  conv_even _ _ (ψ_even hr) (ψ_even hr)

theorem autocorr_nonneg {r : ℝ} (hr : 0 < r) (u : ℝ) : 0 ≤ autocorr hr u :=
  integral_nonneg fun x => mul_nonneg ((bump hr).nonneg_normed x) ((bump hr).nonneg_normed _)

theorem autocorr_zero_pos {r : ℝ} (hr : 0 < r) : 0 < autocorr hr 0 := by
  rw [autocorr_apply]
  rw [show (fun x : ℝ => ψ hr x * ψ hr (0-x)) = (fun x : ℝ => ψ hr x * ψ hr x) by
    funext x; rw [zero_sub, ψ_even hr x]]
  have hmul : HasCompactSupport (fun x : ℝ => ψ hr x * ψ hr x) :=
    (bump hr).hasCompactSupport_normed.mul_right
  have hc : Continuous (fun x : ℝ => ψ hr x * ψ hr x) :=
    (bump hr).continuous_normed.mul (bump hr).continuous_normed
  have hn : ψ hr 0 ≠ 0 := by
    change (0 : ℝ) ∈ Function.support ((bump hr).normed volume)
    rw [(bump hr).support_normed_eq]
    exact Metric.mem_ball_self hr
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0:ℝ)) hc
    (hc.integrable_of_hasCompactSupport hmul) (fun _ => mul_self_nonneg _) (mul_ne_zero hn hn)

theorem autocorr_mass {r : ℝ} (hr : 0 < r) : (∫ x : ℝ, autocorr hr x) = 1 := by
  change (∫ x, ((ψ hr) ⋆[ContinuousLinearMap.mul ℝ ℝ] (ψ hr)) x) = 1
  have hi : Integrable (ψ hr) := (bump hr).integrable_normed
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi hi, ψ_mass]
  simp

theorem autocorr_support {r : ℝ} (hr : 0 < r) (u : ℝ) (hu : 2*r < |u|) :
    autocorr hr u = 0 := by
  apply Function.notMem_support.mp
  intro hx
  have hs := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (f := ψ hr) (g := ψ hr) hx
  rcases hs with ⟨x, hx1, y, hy1, rfl⟩
  change x ∈ Function.support ((bump hr).normed volume) at hx1
  change y ∈ Function.support ((bump hr).normed volume) at hy1
  rw [(bump hr).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx1 hy1
  change |x| < r at hx1
  change |y| < r at hy1
  linarith [abs_add_le x y]

theorem autocorr_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (autocorr hr : ℝ → ℝ) :=
  (bump hr).hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ)
    (bump hr).hasCompactSupport_normed

theorem inv_autocorr {r : ℝ} (hr : 0 < r) (x : ℝ) :
    invR (autocorr hr) x = (invR (ψ hr) x)^2 := by
  change invR (convR (ψ hr) (ψ hr)) x = _
  rw [inv_conv (ψ hr) (ψ hr) (bump hr).integrable_normed (bump hr).integrable_normed (ψ_even hr) (ψ_even hr)]
  ring

theorem radius_positive : (0:ℝ) < 1/4 := by norm_num

/-- A fixed even, nonnegative, compactly supported frequency cutoff normalized at zero. -/
def g : 𝓢(ℝ, ℝ) := (autocorr radius_positive 0)⁻¹ • autocorr radius_positive

theorem g_apply (u : ℝ) : g u = autocorr radius_positive u / autocorr radius_positive 0 := by
  change (autocorr radius_positive 0)⁻¹ * autocorr radius_positive u = _
  ring

theorem g_zero : g 0 = 1 := by rw [g_apply, div_self (autocorr_zero_pos _).ne']

theorem g_even : Function.Even (g : ℝ → ℝ) := by
  intro x
  rw [g_apply, g_apply, autocorr_even radius_positive x]

theorem g_nonneg (u : ℝ) : 0 ≤ g u := by
  rw [g_apply]
  exact div_nonneg (autocorr_nonneg _ _) (autocorr_zero_pos _).le

theorem g_compact : HasCompactSupport (g : ℝ → ℝ) :=
  (autocorr_compact radius_positive).mul_left

theorem g_outside (u : ℝ) (hu : 1/2 < |u|) : g u = 0 := by
  rw [g_apply, autocorr_support _ _ (by linarith), zero_div]

/-- The corresponding positive unit-mass spatial kernel. -/
def K : 𝓢(ℝ, ℝ) := inverse g

theorem K_even : Function.Even (K : ℝ → ℝ) := inverse_even _ g_even

theorem K_nonneg (x : ℝ) : 0 ≤ K x := by
  change 0 ≤ inverse g x
  rw [show (inverse g : ℝ → ℝ) = invR g from inverse_eq _,
    show (g : ℝ → ℝ) = fun u => autocorr radius_positive u / autocorr radius_positive 0 from funext g_apply,
    inv_div, inv_autocorr]
  exact div_nonneg (sq_nonneg _) (autocorr_zero_pos _).le

theorem K_transform : transform K = liftR g := transform_inverse g g_even

theorem K_mass : (∫ x, K x) = 1 := by
  rw [← hat_zero, K_transform]
  exact g_zero

theorem cutoff_at_zero (h : ℝ → ℝ) (hi : Integrable h) (hc : ContinuousAt h 0) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, h (-x) * ((n : ℝ)* K ((n : ℝ)*x))) atTop
      (𝓝 (h 0)) := W10EPApprox.schwartz_at_zero h hi hc K K_mass

end W10EPKernels
