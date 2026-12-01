module

public import SelectedAnalysis.W4Region
public import SelectedAnalysis.W4KeptCost
public import SelectedAnalysis.W4CountTest
public import SelectedAnalysis.W4CountMass
public import SelectedAnalysis.W4UniformEnvelope

public section

noncomputable section
open Set Filter MeasureTheory W2Window W2ComponentCount W2Selection W4Blocks W4Won W4Region
open W4KeptCost W4CountTest W4Envelope W2Boundary W3ClassicalBridge SelectedEnergy.Analytic
open scoped Topology ENNReal
namespace W4A7
variable {q J : ℕ} [NeZero q]

theorem covers_schwartz (H : SchwartzMap ℝ ℝ) :
    ∃ w : ℤ → ℝ, (∀ n,0≤w n) ∧ Summable w ∧ Covers H w := by
  obtain ⟨D,hD,h⟩ := W3ZeroShell.decay5 H
  have e := @covers_of_decay (H : ℝ → ℝ) 5 D (by norm_num) hD (fun u => by
    rw [Real.rpow_ofNat]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using h u)
  exact ⟨_,fun n => mul_nonneg (mul_nonneg hD (by positivity)) (powerWeight_nonneg _ n),
    (powerWeight_summable (by norm_num : (1:ℝ)<5)).mul_left _,e⟩

private theorem boundary_small (C L : ℝ) (hC : 0≤C) (hL : 0≤L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal C * (ENNReal.ofReal (4*L/R))^(1/2:ℝ) ≤ ENNReal.ofReal δ := by
  have hrat : Tendsto (fun R : ℝ => 4*L/R) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hroot := (Real.continuousAt_rpow_const (0:ℝ) (1/2:ℝ) (Or.inr (by norm_num))).tendsto.comp hrat
  have hlim : Tendsto (fun R : ℝ => C*((4*L/R)^(1/2:ℝ))) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0)] using hroot.const_mul C
  filter_upwards [hlim.eventually_lt_const hδ,eventually_gt_atTop (0:ℝ)] with R h hR
  rw [ENNReal.ofReal_rpow_of_nonneg (show 0≤4*L/R by positivity) (by norm_num : (0:ℝ) ≤ 1/2),
    ←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal h.le

/-- Fixed count test. L, R, T tend to infinity in that order of cutoff choices.
Every selector uses the deterministic Work 4 kept grid at the same R,T. -/
theorem component {n : ℕ} (d : Family q (n+1)) (grh : ComponentGRH d) (j₀ j : Fin (n+1))
    (ef : ExplicitFormula d j) {A B : ℝ} (ha : ShiftBound d A) (hb : SelbergBound d B)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      |((slots d j₀ j T R).length:ℝ)/V T - 1/((n+1:ℕ):ℝ)| ≤ ε := by
  obtain ⟨w,wn,ws,wc⟩ := covers_schwartz Hcnt
  obtain ⟨D,hD,hT⟩ := uniform_actual_two_four d grh j ef
  let C := (∑' i,w i)*D
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg wn) hD
  have epos : 0<ε/3 := by positivity
  have hfar := W4CountMass.uniform_far_l1 d grh j ef Hcnt.integrable nonnegative epos
  filter_upwards [hfar,eventually_gt_atTop (1:ℝ)] with L hLt hL
  filter_upwards [boundary_small C L hC (by linarith) epos,eventually_gt_atTop (1:ℝ)] with R hRt hR
  have hr : 0<R := by linarith
  have sel := (smooth_limits d grh j₀ j ef ha hb hr Hcnt Hcnt even even nonnegative unit_mass
    (a:=1/4) (b:=1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) band band).2
  filter_upwards [hT,hLt,Metric.tendsto_nhds.mp sel _ epos,eventually_gt_atTop (1:ℝ),V_infty.eventually_ge_atTop R]
    with T hTot ht hsel hT' hV
  have h := count_bound d j₀ j hT' hr hV (by linarith : 0≤L) Hcnt.integrable Hcnt.continuous.measurable unit_mass
  have eqAbs : (fun u => |Hcnt u|) = (Hcnt:ℝ→ℝ) := funext fun u => abs_of_nonneg (nonnegative u)
  have eqTail : W4Local.truncated Hcnt L = W4Envelope.far Hcnt L := by
    funext u; simp [W4Local.truncated,W4Envelope.far,abs_of_nonneg (nonnegative u)]
  rw [eqAbs,eqTail] at h
  have b := hTot Hcnt Hcnt.continuous.measurable w wn ws wc 2 (Or.inl rfl)
  have cost := h.trans (add_le_add ((mul_le_mul_left b _).trans hRt) ht)
  rw [←ENNReal.ofReal_add epos.le epos.le] at cost
  have absCost : |((slots d j₀ j T R).length:ℝ) / V T - ∫v in region d j₀ T R j, actualD d j Hcnt T v ∂mu T| ≤ ε/3+ε/3 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [Real.eNorm_eq_ofReal_abs] using cost
  rw [Real.dist_eq] at hsel
  exact (abs_sub_le _ _ _).trans (by linarith only [absCost,hsel])

/-- Total multiplicity selected on these regions, with the common grid for all components. -/
theorem total {n : ℕ} (d : Family q (n+1)) (grh : ComponentGRH d) (j₀ : Fin (n+1))
    (ef : ∀ j, ExplicitFormula d j) {A B : ℝ} (ha : ShiftBound d A) (hb : SelbergBound d B)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      (1-ε)*V T ≤ ∑ j, ((slots d j₀ j T R).length:ℝ) := by
  let J' : ℝ := ((n+1:ℕ):ℝ)
  have hp : 0 < J' := by dsimp [J']; positivity
  have h := Filter.eventually_all.mpr (fun j => component d grh j₀ j (ef j) ha hb (div_pos he hp))
  filter_upwards [h] with L h
  filter_upwards [Filter.eventually_all.mpr h] with R h
  filter_upwards [Filter.eventually_all.mpr h,V_infty.eventually_gt_atTop 0] with T h hV
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (f:=fun j : Fin (n+1) => 1/J'-ε/J')
    (g:=fun j => ((slots d j₀ j T R).length:ℝ)/V T) (fun j _ => by
      have hj := (abs_le.mp (h j)).1
      change -(ε/J') ≤ _ - 1/J' at hj
      linarith)
  rw [←Finset.sum_div] at hsum
  apply (le_div_iff₀ hV).mp
  apply le_trans _ hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 1-ε ≤ J'*(1/J'-ε/J')
  field_simp
  linarith

end W4A7
