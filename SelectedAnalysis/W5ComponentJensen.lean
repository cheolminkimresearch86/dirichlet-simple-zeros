module

public import SelectedAnalysis.W5CountDivisor
public import SelectedAnalysis.W2ComponentCount
public import SelectedAnalysis.W3ZeroShell

@[expose] public section

noncomputable section
open Filter Set Metric MeromorphicOn SelectedEnergy.Analytic W5CountDisk
open scoped Topology
namespace W5ComponentCount
variable {q J : ℕ} [NeZero q]

def order (d : Family q J) (j : Fin J) (z : ℂ) : ℕ :=
  (analyticOrderAt (d.χ j).LFunction z).toNat

private theorem analytic (d : Family q J) (j : Fin J) (z : ℂ) :
    AnalyticAt ℂ (d.χ j).LFunction z :=
  (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z

theorem actual_divisor (d : Family q J) (j : Fin J) {c z : ℂ} {R : ℝ} (hz : z∈closedBall c R) :
    divisor (d.χ j).LFunction (closedBall c R) z = (order d j z : ℤ) := by
  have h : AnalyticOnNhd ℂ (d.χ j).LFunction (closedBall c R) := fun s _ => analytic d j s
  rw [h.divisor_apply hz]
  have eqn : (order d j z : ℕ∞) = analyticOrderAt (d.χ j).LFunction z :=
    ENat.coe_toNat (W2ComponentCount.order_finite d j z)
  rw [←eqn]
  simp

/-- The zero orders on any finite set of actual locations are bounded by the full
Jensen mass. No smooth counting approximation or independence of occurrences is used. -/
theorem finite_jensen (d : Family q J) (j : Fin J) (s : Finset ℂ) {c : ℂ} {R : ℝ}
    (hR : 0<R) (hc : (d.χ j).LFunction c ≠ 0) :
    (∑ z ∈ s, (order d j z : ℝ)*weight c R z) ≤
      Real.circleAverage (fun z => Real.log ‖(d.χ j).LFunction z‖) c R - Real.log ‖(d.χ j).LFunction c‖ := by
  classical
  let U := closedBall c R
  let v := divisor (d.χ j).LFunction U
  let f := fun z : ℂ => (v z : ℝ)*Real.log (R*‖c-z‖⁻¹)
  have eqn (z : ℂ) : (order d j z : ℝ)*weight c R z = f z := by
    by_cases hz : z∈U
    · have hv : v z = (order d j z : ℤ) := actual_divisor d j hz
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
  have hF : AnalyticOnNhd ℂ (d.χ j).LFunction (closedBall c |R|) := fun z _ => analytic d j z
  have hj := hF.circleAverage_log_norm hc
  rw [abs_of_pos hR] at hj
  change Real.circleAverage _ c R = (∑ᶠ z, f z) + Real.log _ at hj
  rw [hj,add_sub_cancel_right,finsum_eq_sum_of_support_subset _ cover]
  simp_rw [eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun z _ _ => nonneg z)


/-- A height-cell in the critical strip has distance at most 3 from 2+yi.
No zero on the strip boundary has positive W3ZeroShell.mass. -/
private theorem local_weight (y : ℝ) (z : ℂ) (hr : 0<z.re ∧ z.re<1)
    (hi : z.im ∈ Icc y (y+1)) :
    Real.log (4/3) ≤ weight ((2:ℂ)+y*Complex.I) 4 z := by
  let c : ℂ := 2+y*Complex.I
  have hcr : c.re=2 := by simp [c]
  have hci : c.im=y := by simp [c]
  have hnorm := Complex.norm_le_abs_re_add_abs_im (c-z)
  rw [Complex.sub_re,Complex.sub_im,hcr,hci,abs_of_nonneg (by linarith : 0≤2-z.re),
    abs_of_nonpos (by linarith [hi.1] : y-z.im≤0)] at hnorm
  have h3 : ‖c-z‖ ≤ 3 := by linarith [hi.2,hr.1]
  have hne : c≠z := by intro e; rw [←e,hcr] at hr; linarith [hr.2]
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  apply le_trans _ (le_max_right ..)
  rw [←div_eq_mul_inv]
  exact Real.log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hpos h3)

theorem unit_count_of_disk_growth (d : Family q J) (j : Fin J) {C : ℝ} (hC : 1≤C)
    (hg : ∀ y : ℝ, ∀ z∈sphere ((2:ℂ)+y*Complex.I) 4, ‖(d.χ j).LFunction z‖ ≤ C*(2+|y|)^6)
    (hc : ∀ y : ℝ, (1/3:ℝ) ≤ ‖(d.χ j).LFunction ((2:ℂ)+y*Complex.I)‖) :
    ∃ K : ℝ, 0≤K ∧ W3ZeroShell.UnitCount (W3ZeroShell.mass d j) K := by
  classical
  let a := Real.log (4/3)
  have ha : 0<a := Real.log_pos (by norm_num)
  let b := Real.log C - Real.log (1/3)
  have hb : 0≤b := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by linarith))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (b / Real.log 2 + 6)/a
  refine ⟨K,div_nonneg (add_nonneg (div_nonneg hb hl.le) (by norm_num)) ha.le,?_⟩
  intro y S hS
  let c : ℂ := 2+y*Complex.I
  let R := (2+|y|)
  have hr : 1≤R := by dsimp [R]; linarith [abs_nonneg y]
  have h2 : Real.log 2 ≤ Real.log R :=
    Real.log_le_log (by norm_num) (by dsimp [R]; linarith [abs_nonneg y])
  have hnc : (d.χ j).LFunction c ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/3).trans_le (hc y))
  have H := finite_jensen d j S (c:=c) (R:=4) (by norm_num) hnc
  have hpoint (z : ℂ) (hz : z∈S) :
      a*W3ZeroShell.mass d j z ≤ (order d j z:ℝ)*weight c 4 z := by
    by_cases hm : 0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0
    · rw [W3ZeroShell.mass,if_pos hm,mul_comm]
      exact mul_le_mul_of_nonneg_left (local_weight y z ⟨hm.1,hm.2.1⟩ (hS z hz)) (Nat.cast_nonneg _)
    · rw [W3ZeroShell.mass,if_neg hm,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  have hA : AnalyticOnNhd ℂ (d.χ j).LFunction (sphere c |(4:ℝ)|) := fun z _ => analytic d j z
  have ci := hA.meromorphicOn.circleIntegrable_log_norm
  let top := Real.log C + 6*Real.log R
  have htop : 0≤top := add_nonneg (Real.log_nonneg hC) (mul_nonneg (by norm_num) (Real.log_nonneg hr))
  have cb := Real.circleAverage_mono (c:=c) (R:=(4:ℝ)) ci (circleIntegrable_const top c 4)
  have hcircle : Real.circleAverage (fun z => Real.log ‖(d.χ j).LFunction z‖) c 4 ≤ top := by
    rw [←Real.circleAverage_const (c:=c) (R:=4) top]
    apply cb
    intro z hz
    by_cases e : (d.χ j).LFunction z = 0
    · simpa only [e,norm_zero,Real.log_zero] using htop
    · have hh := Real.log_le_log (norm_pos_iff.mpr e) (hg y z (by simpa [c] using hz))
      rw [Real.log_mul (by linarith : C≠0) (by positivity),Real.log_pow] at hh
      exact_mod_cast hh
  have hcLog := Real.log_le_log (by norm_num : (0:ℝ)<1/3) (hc y)
  have hsum := (Finset.sum_le_sum hpoint).trans H
  rw [←Finset.mul_sum] at hsum
  have hbase : b ≤ b / Real.log 2 * Real.log R := by
    have hh := mul_le_mul_of_nonneg_left h2 (div_nonneg hb hl.le)
    rwa [div_mul_cancel₀ _ hl.ne'] at hh
  have hfinal : a*(∑ z∈S, W3ZeroShell.mass d j z) ≤ (b/Real.log 2+6)*Real.log R := by
    dsimp only [top] at hcircle
    dsimp only [b] at hbase ⊢
    linarith
  change (∑ z∈S, W3ZeroShell.mass d j z) ≤ ((b/Real.log 2+6)/a)*Real.log R
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).mpr
  simpa [mul_comm] using hfinal

end W5ComponentCount
