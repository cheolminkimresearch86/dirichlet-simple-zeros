module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap Topology

namespace W10EPApprox

/-- Lebesgue change of variables for the dilated kernel. -/
theorem rescale_integral (g K : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, g x * (t * K (t * x))) = ∫ y : ℝ, g (y / t) * K y := by
  have eq := Measure.integral_comp_div (fun x => g x * K (t * x)) t
  simp only [abs_of_pos ht, smul_eq_mul] at eq
  rw [← integral_const_mul] at eq
  convert! eq.symm using 1
  · apply integral_congr_ae
    filter_upwards with x
    ring
  · apply integral_congr_ae
    filter_upwards with x
    rw [mul_div_cancel₀ _ ht.ne']

/-- Bounded part after moving the dilation to the input of the test function. -/
theorem bounded_part (g : ℝ → ℝ) (hg : Integrable g) (hc : ContinuousAt g 0)
    (M : ℝ) (hm : ∀ x, ‖g x‖ ≤ M) (K : 𝓢(ℝ, ℝ)) :
    Tendsto (fun n : ℕ => ∫ y : ℝ, g (y / (n : ℝ)) * K y) atTop
      (𝓝 (g 0 * ∫ y : ℝ, K y)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun y => M * ‖K y‖)
  · intro n
    by_cases hn : n = 0
    · subst n
      simpa using (K.continuous.const_mul (g 0)).aestronglyMeasurable
    · exact (hg.comp_div (Nat.cast_ne_zero.mpr hn)).aestronglyMeasurable.mul
        K.continuous.aestronglyMeasurable
  · exact K.integrable.norm.const_mul M
  · intro n
    filter_upwards with y
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hm (y / n)) (norm_nonneg (K y))
  · filter_upwards with y
    exact (hc.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
      tendsto_const_nhds

/-- Away from zero a second Schwartz seminorm bounds the dilated kernel by O(1/t). -/
theorem scaled_kernel_bound (K : 𝓢(ℝ, ℝ)) {r t x : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hx : r ≤ |x|) :
    ‖t * K (t * x)‖ ≤ ((SchwartzMap.seminorm ℝ 2 0 K) / r ^ 2) / t := by
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ K 2 (t*x)
  rw [Real.norm_eq_abs (t*x), abs_mul, abs_of_pos ht] at h
  rw [norm_mul, Real.norm_eq_abs t, abs_of_pos ht]
  apply (le_div_iff₀ ht).2
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    _ = (t * r)^2 * ‖K (t*x)‖ := by ring
    _ ≤ (t * |x|)^2 * ‖K (t*x)‖ := by gcongr
    _ ≤ _ := h

/-- An integrable input vanishing in a neighborhood of zero gives a vanishing contribution. -/
theorem far_part (g : ℝ → ℝ) (hg : Integrable g) {r : ℝ} (hr : 0 < r)
    (hz : ∀ x, |x| < r → g x = 0) (K : 𝓢(ℝ, ℝ)) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, g x * ((n : ℝ) * K ((n : ℝ)*x))) atTop (𝓝 0) := by
  let C := SchwartzMap.seminorm ℝ 2 0 K / r^2
  have hC : 0 ≤ C := div_nonneg (apply_nonneg _ _) (sq_nonneg r)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (∫ x : ℝ, ‖g x‖) * (C / (n : ℝ))) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := ∫ x : ℝ, ‖g x‖)).mul
        (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop))
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ht : 0 < (n : ℝ) := by exact_mod_cast hn
  have bound (x : ℝ) :
      ‖g x * ((n : ℝ) * K ((n : ℝ)*x))‖ ≤ ‖g x‖ * (C / (n : ℝ)) := by
    by_cases hx : |x| < r
    · simp [hz x hx]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (scaled_kernel_bound K hr ht (le_of_not_gt hx)) (norm_nonneg _)
  calc
    _ ≤ ∫ x : ℝ, ‖g x * ((n : ℝ) * K ((n : ℝ)*x))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ‖g x‖ * (C / (n : ℝ)) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact hg.norm.mul_const _
      · exact Eventually.of_forall bound
    _ = _ := integral_mul_const _ _

/-- Approximation at a Lebesgue-integrable function's continuity point by any
unit-mass real Schwartz kernel. Neither positivity nor global boundedness is required. -/
theorem schwartz_at_zero (h : ℝ → ℝ) (hi : Integrable h) (hc : ContinuousAt h 0)
    (K : 𝓢(ℝ, ℝ)) (mass : (∫ x : ℝ, K x) = 1) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, h (-x) * ((n : ℝ) * K ((n : ℝ)*x))) atTop
      (𝓝 (h 0)) := by
  let f : ℝ → ℝ := fun x => h (-x)
  have hfi : Integrable f := hi.comp_neg
  have hfc : ContinuousAt f 0 := by
    exact hc.comp_of_eq (continuous_neg.continuousAt (x := (0 : ℝ))) (neg_zero)
  obtain ⟨r, hr, hlocal⟩ := Metric.continuousAt_iff.mp hfc 1 zero_lt_one
  let B := Metric.ball (0 : ℝ) r
  let g := B.indicator f
  have hgi : Integrable g := hfi.indicator Metric.isOpen_ball.measurableSet
  have eqnear : g =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    exact indicator_of_mem hx f
  have hgc : ContinuousAt g 0 := hfc.congr_of_eventuallyEq eqnear
  have h0 : g 0 = h 0 := by simpa [f] using eqnear.eq_of_nhds
  have bound (x : ℝ) : ‖g x‖ ≤ ‖f 0‖ + 1 := by
    by_cases hx : x ∈ B
    · rw [show g x = f x from indicator_of_mem hx _]
      have hm := hlocal (Metric.mem_ball.mp hx)
      have := dist_triangle (f x) (f 0) 0
      rw [dist_zero_right, dist_zero_right] at this
      linarith
    · rw [show g x = 0 from indicator_of_notMem hx _, norm_zero]
      positivity
  have hiFar : Integrable (f-g) := hfi.sub hgi
  have far := far_part (f-g) hiFar hr (fun x hx => by
    have hmem : x ∈ B := Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hx)
    simp [g, hmem]) K
  have near := bounded_part g hgi hgc (‖f 0‖ + 1) bound K
  rw [h0, mass, mul_one] at near
  have total := near.add far
  rw [add_zero] at total
  apply total.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ht : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← rescale_integral g (⇑K) ht]
  let k : ℝ → ℝ := fun x => (n : ℝ) * K ((n : ℝ)*x)
  have hkm : AEStronglyMeasurable k :=
    (continuous_const.mul (K.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hkb (x : ℝ) : ‖k x‖ ≤ (n : ℝ) * SchwartzMap.seminorm ℝ 0 0 K := by
    simpa only [k, norm_mul, Real.norm_eq_abs (n : ℝ), abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (K.norm_le_seminorm ℝ ((n : ℝ)*x)) ht.le
  rw [← integral_add (hgi.mul_bdd hkm (Eventually.of_forall hkb))
    (hiFar.mul_bdd hkm (Eventually.of_forall hkb))]
  apply integral_congr_ae
  filter_upwards with x
  change g x * k x + (f x - g x) * k x = f x * k x
  ring

end W10EPApprox
