module

public import SelectedAnalysis.W5CountDisk

@[expose] public section

noncomputable section
open Filter Set Topology Metric MeromorphicOn SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- Jensen's clipped weight, zero also at a nonzero centre by the total logarithm. -/
def weight (c : ℂ) (R : ℝ) (z : ℂ) : ℝ := max 0 (Real.log (R * ‖c-z‖⁻¹))

theorem actual_divisor (d : Family q J) {c z : ℂ} {R : ℝ} (hz : z∈closedBall c R) :
    divisor (familySum d) (closedBall c R) z = (multiplicity d z : ℤ) := by
  have h : AnalyticOnNhd ℂ (familySum d) (closedBall c R) := fun s _ => analytic_familySum d s
  rw [h.divisor_apply hz]
  have eqn : (multiplicity d z : ℕ∞) = analyticOrderAt (familySum d) z :=
    ENat.coe_toNat (order_finite d z)
  rw [←eqn]
  simp

/-- The zero orders on any finite set of actual locations are bounded by the full
Jensen mass. No smooth counting approximation or independence of occurrences is used. -/
theorem finite_jensen (d : Family q J) (s : Finset ℂ) {c : ℂ} {R : ℝ}
    (hR : 0<R) (hc : familySum d c ≠ 0) :
    (∑ z ∈ s, (multiplicity d z : ℝ)*weight c R z) ≤
      Real.circleAverage (fun z => Real.log ‖familySum d z‖) c R - Real.log ‖familySum d c‖ := by
  classical
  let U := closedBall c R
  let v := divisor (familySum d) U
  let f := fun z : ℂ => (v z : ℝ)*Real.log (R*‖c-z‖⁻¹)
  have eqn (z : ℂ) : (multiplicity d z : ℝ)*weight c R z = f z := by
    by_cases hz : z∈U
    · have hv : v z = (multiplicity d z : ℤ) := actual_divisor d hz
      have hd : ‖c-z‖ ≤ R := by simpa [U,mem_closedBall,dist_eq_norm'] using hz
      have hlog : 0 ≤ Real.log (R*‖c-z‖⁻¹) := by
        by_cases he : c=z
        · simp [he]
        · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
          exact Real.log_nonneg (by rwa [← div_eq_mul_inv,one_le_div hp])
      simp [weight,max_eq_right hlog,f,hv]
    · have hv : v z = 0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz
      have hd : R < ‖c-z‖ := by simpa [U,mem_closedBall,dist_eq_norm'] using hz
      have hp := hR.trans hd
      have hlog : Real.log (R*‖c-z‖⁻¹) ≤ 0 := by
        rw [←div_eq_mul_inv]
        exact Real.log_nonpos (div_nonneg hR.le hp.le) ((div_le_one hp).mpr hd.le)
      simp [weight,max_eq_left hlog,f,hv]
  have nonneg (z : ℂ) : 0 ≤ f z := eqn z ▸ mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  have supp := v.finiteSupport (isCompact_closedBall c R)
  let all := s ∪ supp.toFinset
  have cover : Function.support f ⊆ (all : Set ℂ) := by
    intro z hz
    apply Finset.mem_union_right
    apply supp.mem_toFinset.mpr
    intro h0
    exact hz (by simp [f,h0])
  have hF : AnalyticOnNhd ℂ (familySum d) (closedBall c |R|) := fun z _ => analytic_familySum d z
  have hj := hF.circleAverage_log_norm hc
  rw [abs_of_pos hR] at hj
  change Real.circleAverage _ c R = (∑ᶠ z, f z) + Real.log _ at hj
  rw [hj,add_sub_cancel_right,finsum_eq_sum_of_support_subset _ cover]
  simp_rw [eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun z _ _ => nonneg z)

end W5CountDisk
