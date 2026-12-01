module

public import SelectedAnalysis.W3NarrowFourth

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W2Coeff W2ComponentCount W3EndMajorant
open SelectedEnergy.Analytic W3ClassicalBridge
namespace W4Cell
variable {q J : ℕ} [NeZero q]

def count (d : Family q J) (j : Fin J) (T : ℝ) : ℕ :=
  ∑ z ∈ (zeros_finite d j T).toFinset, (analyticOrderAt (d.χ j).LFunction z).toNat

theorem cell_indicator : cell = (Icc (-(1/2):ℝ) (1/2)).indicator (fun _ => (1:ℝ)) := by
  funext v
  simp only [cell, Set.indicator, abs_le, mem_Icc]

theorem cell_integrable : Integrable cell := by
  rw [cell_indicator, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)

theorem cell_mass : (∫v:ℝ, cell v) = 1 := by
  rw [cell_indicator, integral_indicator measurableSet_Icc]
  norm_num [Real.volume_real_Icc_of_le]

theorem mass_eq_count (d : Family q J) (j : Fin J) (T : ℝ) :
    (∫v:ℝ, actualD d j cell T v) = count d j T := by
  classical
  unfold actualD count
  rw [integral_finsetSum]
  · push_cast
    apply Finset.sum_congr rfl
    intro z _
    rw [integral_const_mul, integral_sub_right_eq_self, cell_mass, mul_one]
  · intro z _
    exact (cell_integrable.comp_sub_right _).const_mul _

theorem cell_nat (d : Family q J) (j : Fin J) (T v : ℝ) :
    ∃ n : ℕ, actualD d j cell T v = n := by
  classical
  refine ⟨∑ z ∈ (zeros_finite d j T).toFinset, if |v-cT T*z.im|≤1/2 then
      (analyticOrderAt (d.χ j).LFunction z).toNat else 0, ?_⟩
  unfold actualD
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  unfold cell
  split_ifs <;> simp_all

theorem cell_powers (d : Family q J) (j : Fin J) (T v : ℝ) :
    let C := actualD d j cell T v
    C ≤ C^4 ∧ C^2 ≤ C^4 := by
  obtain ⟨n,hn⟩ := cell_nat d j T v
  dsimp only
  rw [hn]
  cases n with
  | zero => norm_num
  | succ n =>
    have h : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    constructor
    · simpa using pow_le_pow_right₀ h (show 1 ≤ 4 by decide)
    · exact pow_le_pow_right₀ h (by decide)

theorem normalized_second_count (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) : ∃ B : ℝ, 0≤B ∧ ∀ᶠ T : ℝ in atTop,
      (cT T*T)⁻¹ * (∫ v : ℝ, actualD d j cell T v ^ 2) ≤ B ∧
      (cT T*T)⁻¹ * (count d j T : ℝ) ≤ B := by
  obtain ⟨B,hB,h⟩ := W3NarrowFourth.normalized_cell_fourth d grh j ef
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T ht hT hlog
  have hc : 1 ≤ cT T := (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr (by simpa using hlog)
  have pos : 0 ≤ (cT T*T)⁻¹ := inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
  have i4 := W3Wide.cell_fourth_integrable d j hc
  have i2 := i4.mono' (((W3Wide.cell_measurable d j T).pow_const 2).aestronglyMeasurable)
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact (cell_powers d j T v).2)
  have i1 := i4.mono' (W3Wide.cell_measurable d j T).aestronglyMeasurable
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (actual_nonneg d j W3Wide.cell_nonneg T v)]; exact (cell_powers d j T v).1)
  rw [← mass_eq_count]
  exact ⟨(mul_le_mul_of_nonneg_left (integral_mono i2 i4 (fun v => (cell_powers d j T v).2)) pos).trans ht,
    (mul_le_mul_of_nonneg_left (integral_mono i1 i4 (fun v => (cell_powers d j T v).1)) pos).trans ht⟩
end W4Cell
