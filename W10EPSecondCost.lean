module

public import W10EPBandCost
public import Mathlib.Analysis.Convolution

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Metric Function
open scoped Topology Convolution
namespace W10EPSecondCost

def smooth (b w : ℝ → ℝ) := b ⋆[ContinuousLinearMap.lsmul ℝ ℝ] w

/-- A kernel of mass one supported in the radius r ball moves the sign boundary
from a to a+r, including the endpoint. -/
theorem smooth_outer {b w : ℝ → ℝ} {a r : ℝ} (hn : ∀ x, 0 ≤ b x)
    (hs : ∀ x, r < |x| → b x = 0) (hw : ∀ x, a ≤ |x| → w x ≤ 0)
    (u : ℝ) (hu : a+r ≤ |u|) : smooth b w u ≤ 0 := by
  apply integral_nonpos
  intro t
  change b t * w (u-t) ≤ 0
  by_cases ht : |t| ≤ r
  · have triangle : |u| ≤ |u-t| + |t| := by
      simpa using abs_add_le (u-t) t
    exact mul_nonpos_of_nonneg_of_nonpos (hn t) (hw _ (by linarith))
  · simp [hs _ (lt_of_not_ge ht)]

theorem restored_outer {b w : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ x, 0 ≤ b x) (hs : ∀ x, r < |x| → b x = 0)
    (hw : ∀ x, 1 ≤ |x| → w x ≤ 0) (u : ℝ) (hu : 1 ≤ |u|) :
    (1+r) * smooth b w ((1+r)*u) ≤ 0 := by
  have ha : 0 ≤ 1+r := by linarith
  apply mul_nonpos_of_nonneg_of_nonpos ha (smooth_outer hn hs hw _ ?_)
  rw [abs_mul, abs_of_nonneg ha]
  simpa using mul_le_mul_of_nonneg_left hu ha

theorem smooth_bound {b w : ℝ → ℝ} {M : ℝ} (hb : (∫ x, b x) = 1)
    (hn : ∀ x, 0 ≤ b x) (hw : ∀ x, ‖w x‖ ≤ M) (u : ℝ) :
    ‖smooth b w u‖ ≤ M := by
  calc
    _ ≤ ∫ t, b t * M := by
      apply norm_integral_le_of_norm_le ((integrable_of_integral_eq_one hb).mul_const M)
      filter_upwards with t
      change ‖b t * w (u-t)‖ ≤ b t * M
      rw [norm_mul, Real.norm_of_nonneg (hn t)]
      exact mul_le_mul_of_nonneg_left (hw _) (hn t)
    _ = M := by rw [integral_mul_const, hb, one_mul]

/-- The actual convolution, its outward shift of the evaluation argument, and the
Jacobian prefactor all enter the unit-band objective. No derivative of w is used. -/
theorem restored_cost (w : ℝ → ℝ) (hw : Continuous w) {M : ℝ} (hm : ∀ x, ‖w x‖ ≤ M)
    (b : ℕ → ℝ → ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n x, 0 ≤ b n x) (mass : ∀ n, (∫ x, b n x) = 1)
    (support : ∀ n x, r n < |x| → b n x = 0) :
    Tendsto (fun n => W10EPBandCost.objective
      (fun u => (1+r n) * smooth (b n) w ((1+r n)*u))) atTop
      (𝓝 (W10EPBandCost.objective w)) := by
  have shrinks : Tendsto (fun n => Function.support (b n)) atTop (𝓝 (0 : ℝ)).smallSets := by
    apply tendsto_smallSets_iff.mpr
    intro s hs
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
    filter_upwards [hr.eventually_lt_const hε] with n hnr
    intro x hx
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (le_of_not_gt fun h => hx (support n x h)).trans_lt hnr
  have factor : Tendsto (fun n => 1+r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hr
  have point (u : ℝ) : Tendsto
      (fun n => (1+r n) * smooth (b n) w ((1+r n)*u)) atTop (𝓝 (w u)) := by
    have result : Tendsto (fun n => smooth (b n) w ((1+r n)*u)) atTop (𝓝 (w u)) := by
      apply convolution_tendsto_right (.of_forall hn) (.of_forall mass) shrinks
        (.of_forall fun _ => hw.aestronglyMeasurable) ((hw.tendsto u).comp tendsto_snd)
      simpa using factor.mul (tendsto_const_nhds (x := u))
    simpa using factor.mul result
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  have meas (n : ℕ) : Continuous (smooth (b n) w) := by
    apply BddAbove.continuous_convolution_right_of_integrable _ _ (integrable_of_integral_eq_one (mass n)) hw
    exact ⟨M, fun y ⟨x, hx⟩ => hx ▸ hm x⟩
  have hi : Integrable (fun u : ℝ => |u| * (2*M)) μ :=
    ((continuous_abs.mul continuous_const).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have conv : Tendsto (fun n => ∫ u : ℝ,
      |u| * ((1+r n) * smooth (b n) w ((1+r n)*u)) ∂μ) atTop
      (𝓝 (∫ u : ℝ, |u| * w u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => |u| * (2*M))
    · exact .of_forall fun n => (continuous_abs.mul (continuous_const.mul
        ((meas n).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · have hnorm : Tendsto (fun n => ‖1+r n‖) atTop (𝓝 1) := by simpa using factor.norm
      filter_upwards [hnorm.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with n hn2
      filter_upwards with u
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (abs_nonneg u)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hn2.le (smooth_bound (mass n) (hn n) hm _)
        (norm_nonneg _) (by norm_num)) (abs_nonneg _)
    · exact hi
    · exact .of_forall fun u => (tendsto_const_nhds (x := |u|)).mul (point u)
  simpa only [W10EPBandCost.objective, intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1), μ] using (point 0).add conv

end W10EPSecondCost
