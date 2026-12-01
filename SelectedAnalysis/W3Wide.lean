module

public import SelectedAnalysis.W3EndMajorant
public import SelectedAnalysis.W2WindowMeasure

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open W2ComponentCount W2Coeff SelectedEnergy.Analytic W3EndMajorant
namespace W3Wide
variable {q J : ℕ} [NeZero q]

/-- The unscaled ordinate interval [T-1,2T+1] in the v coordinate. -/
def enlarged (T : ℝ) := Icc (cT T*(T-1)) (cT T*(2*T+1))

theorem cell_nonneg (x : ℝ) : 0 ≤ cell x := by
  unfold cell
  split <;> norm_num

theorem cell_measurable (d : Family q J) (j : Fin J) (T : ℝ) :
    Measurable (actualD d j cell T) := by
  classical
  unfold actualD
  apply Finset.measurable_fun_sum
  intro z _
  apply Measurable.const_mul
  unfold cell
  exact Measurable.ite (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
    measurable_const measurable_const

theorem cell_support (d : Family q J) (j : Fin J) {T : ℝ} (hc : 1 ≤ cT T) :
    Function.support (actualD d j cell T) ⊆ enlarged T := by
  intro v hv
  by_contra ho
  apply hv
  apply Finset.sum_eq_zero
  intro z hz
  have hz' := (zeros_finite d j T).mem_toFinset.mp hz
  have zl := mul_le_mul_of_nonneg_left hz'.2.2.1.le (by linarith : 0 ≤ cT T)
  have zu := mul_le_mul_of_nonneg_left hz'.2.2.2.1 (by linarith : 0 ≤ cT T)
  have h : ¬ |v - cT T*z.im| ≤ 1/2 := by
    intro hw
    have h' := abs_le.mp hw
    exact ho ⟨by linarith [h'.1], by linarith [h'.2]⟩
  rw [cell, if_neg h, mul_zero]

theorem cell_fourth_integrable (d : Family q J) (j : Fin J) {T : ℝ} (hc : 1 ≤ cT T) :
    Integrable (fun v : ℝ => actualD d j cell T v ^ 4) := by
  have ih : IntegrableOn (fun v => actualD d j H T v ^ 4) (enlarged T) :=
    ((actual_cont d j H.continuous T).pow 4).continuousOn.integrableOn_compact
    (K := enlarged T) isCompact_Icc
  have hm : MeasurableSet (enlarged T) := measurableSet_Icc
  have hg := (integrable_indicator_iff hm).2 ih
  apply hg.mono' ((cell_measurable d j T).pow_const 4).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : v ∈ enlarged T
  · rw [indicator_of_mem h]
    exact pow_le_pow_left₀ (actual_nonneg d j cell_nonneg T v) (actual_count_majorized d j T v) _
  · have hz : actualD d j cell T v = 0 := by
      by_contra hn
      exact h (cell_support d j hc hn)
    rw [hz,indicator_of_notMem h]; norm_num

theorem cell_fourth_le_enlarged (d : Family q J) (j : Fin J) {T : ℝ} (hc : 1 ≤ cT T) :
    (∫ v : ℝ, actualD d j cell T v ^ 4) ≤
      ∫ v in enlarged T, actualD d j H T v ^ 4 := by
  have cont := (actual_cont d j H.continuous T).pow 4
  have ih : IntegrableOn (fun v => actualD d j H T v ^ 4) (enlarged T) :=
    cont.continuousOn.integrableOn_compact isCompact_Icc
  have maj (v : ℝ) : actualD d j cell T v ^ 4 ≤ actualD d j H T v ^ 4 :=
    pow_le_pow_left₀ (actual_nonneg d j cell_nonneg T v) (actual_count_majorized d j T v) _
  have eq : (fun v => actualD d j cell T v ^ 4) = (enlarged T).indicator
      (fun v => actualD d j cell T v ^ 4) := by
    classical
    funext v
    by_cases hv : v ∈ enlarged T
    · simp [hv]
    · have h : actualD d j cell T v = 0 := by
        by_contra hn
        exact hv (cell_support d j hc hn)
      simp [hv,h]
  rw [eq, integral_indicator (show MeasurableSet (enlarged T) from measurableSet_Icc)]
  exact integral_mono_of_nonneg (.of_forall fun _ => by positivity) ih (.of_forall maj)

end W3Wide
