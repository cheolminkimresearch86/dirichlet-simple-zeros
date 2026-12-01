module

public import SelectedAnalysis.W4LayoutArray
public import SelectedAnalysis.W4Cell
public import SelectedAnalysis.W4EnvelopeTail
public import SelectedAnalysis.W2Boundary

@[expose] public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W4Layout SelectedEnergy.Analytic
open scoped Topology ENNReal
namespace W4CountMass

variable {q J : ℕ} [NeZero q]

/-- Translated test on the occurrences of the selected component. The set S is
in the physical height variable; x is scaled before subtraction from v. -/
def selectedD (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ) (H : ℝ → ℝ) (v : ℝ) : ℝ :=
  ((ordinates d j T S).map (fun t => H (v - cT T * t))).sum

private theorem sum_int (l : List ℝ) (s : ℝ) {H : ℝ → ℝ} (hi : Integrable H) :
    Integrable (fun v => (l.map (fun t => H (v - s*t))).sum) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simpa only [List.map_cons,List.sum_cons,Pi.add_def] using (hi.comp_sub_right (s*t)).add ih

theorem selectedD_integrable (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ)
    {H : ℝ → ℝ} (hi : Integrable H) : Integrable (selectedD d j T S H) :=
  sum_int _ _ hi

private theorem sum_mass (l : List ℝ) (s : ℝ) {H : ℝ → ℝ} (hi : Integrable H) :
    (∫ v : ℝ, (l.map (fun t => H (v - s*t))).sum) = l.length * ∫ u : ℝ, H u := by
  induction l with
  | nil => simp
  | cons t l ih =>
    change (∫ v : ℝ, (H (v-s*t) + (l.map (fun y => H (v-s*y))).sum)) = _
    rw [integral_add (hi.comp_sub_right _) (sum_int _ _ hi), integral_sub_right_eq_self, ih]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem selected_integral (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ)
    {H : ℝ → ℝ} (hi : Integrable H) :
    (∫ v, selectedD d j T S H v) = (ordinates d j T S).length * ∫ u, H u :=
  sum_mass _ _ hi

theorem count_selected (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ)
    {H : ℝ → ℝ} (hi : Integrable H) (hm : (∫ u, H u) = 1) :
    (∫ v, selectedD d j T S H v) = ((ordinates d j T S).length : ℝ) := by
  rw [selected_integral _ _ _ _ hi, hm, mul_one]

theorem total_integral (d : Family q J) (j : Fin J) (T : ℝ) {H : ℝ → ℝ}
    (hi : Integrable H) : (∫ v, actualD d j H T v) = (W4Cell.count d j T : ℝ) * ∫ u, H u := by
  classical
  unfold actualD W4Cell.count
  rw [integral_finsetSum]
  · push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z hz
    rw [integral_const_mul, integral_sub_right_eq_self]
  · exact fun z _ => (hi.comp_sub_right _).const_mul _

theorem l1_actual (d : Family q J) (j : Fin J) (T V : ℝ) {H : ℝ → ℝ}
    (hi : Integrable H) (hn : ∀ u, 0 ≤ H u) :
    eLpNorm (actualD d j H T) 1 (W2Boundary.normVolume V) =
    (ENNReal.ofReal V)⁻¹ * ENNReal.ofReal ((W4Cell.count d j T : ℝ) * ∫ u, H u) := by
  have hD : Integrable (actualD d j H T) := by
    have eqn : selectedD d j T univ H = actualD d j H T := funext (fun v => sum_all_actual d j T v H)
    rw [←eqn]
    exact selectedD_integrable d j T univ hi
  rw [W2Boundary.normVolume, eLpNorm_one_smul_measure, ←total_integral d j T hi,
    eLpNorm_one_eq_lintegral_eNorm hD.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hD (.of_forall (actual_nonneg d j hn T))]
  congr 1
  apply lintegral_congr
  intro v
  exact Real.eNorm_eq_ofReal (actual_nonneg d j hn T v)

theorem far_integrable {H : ℝ → ℝ} (hi : Integrable H) (L : ℝ) :
    Integrable (W4Envelope.far H L) := by
  change Integrable (({u : ℝ | L < |u|}).indicator H)
  exact hi.indicator (measurableSet_lt measurable_const continuous_abs.measurable)

theorem far_mass_zero {H : ℝ → ℝ} (hi : Integrable H) :
    Tendsto (fun L : ℝ => ∫ u, W4Envelope.far H L u) atTop (𝓝 0) := by
  have hm (L : ℝ) := (far_integrable hi L).aestronglyMeasurable
  have hn (L : ℝ) : ∀ᵐ u, ‖W4Envelope.far H L u‖ ≤ ‖H u‖ := by
    filter_upwards with u
    unfold W4Envelope.far
    split_ifs <;> simp
  have ht : ∀ᵐ u : ℝ, Tendsto (fun L : ℝ => W4Envelope.far H L u) atTop (𝓝 0) := by
    filter_upwards with u
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |u|] with L hL
    simp [W4Envelope.far, not_lt.mpr hL]
  simpa using tendsto_integral_filter_of_dominated_convergence (fun u => ‖H u‖)
    (.of_forall hm) (.of_forall hn) hi.norm ht

theorem far_l1_exact (d : Family q J) (j : Fin J) (T V L : ℝ)
    {H : ℝ → ℝ} (hi : Integrable H) (hn : ∀ u, 0 ≤ H u) :
    eLpNorm (actualD d j (W4Envelope.far H L) T) 1 (W2Boundary.normVolume V) =
    (ENNReal.ofReal V)⁻¹ * ENNReal.ofReal ((W4Cell.count d j T : ℝ) * ∫ u, W4Envelope.far H L u) :=
  l1_actual d j T V (far_integrable hi L) (fun u => by unfold W4Envelope.far; split_ifs <;> simp [hn])


theorem selectedD_weighted (d : Family q J) (j : Fin J) (T v : ℝ) (S : Set ℝ)
    (H : ℝ → ℝ) :
    selectedD d j T S H v =
      ∑ z ∈ (zeros_finite d j T).toFinset, (orderAt d j z).toNat *
        H (v - cT T * z.im) * S.indicator (fun _ => (1:ℝ)) z.im := by
  classical
  rw [selectedD, sum_slots]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.im ∈ S <;> simp [hz,nsmul_eq_mul]

/-- After GRH and the explicit formula give the component count, the L¹ tail
vanishes uniformly for large heights. L is fixed first and T is then arbitrary. -/
theorem uniform_far_l1 (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : W3ClassicalBridge.ExplicitFormula d j) {H : ℝ → ℝ} (hi : Integrable H)
    (hn : ∀ u, 0 ≤ H u) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      eLpNorm (actualD d j (W4Envelope.far H L) T) 1 (W2Boundary.normVolume (cT T*T)) ≤
        ENNReal.ofReal δ := by
  obtain ⟨B,hB,countBound⟩ := W4Cell.normalized_second_count d grh j ef
  have sm : Tendsto (fun L : ℝ => B * ∫ u, W4Envelope.far H L u) atTop (𝓝 (B*0)) :=
    tendsto_const_nhds.mul (far_mass_zero hi)
  rw [mul_zero] at sm
  filter_upwards [sm.eventually_lt_const hδ] with L hL
  have htail : 0 ≤ ∫ u, W4Envelope.far H L u := integral_nonneg (fun u => by
    unfold W4Envelope.far; split_ifs <;> simp [hn])
  filter_upwards [countBound,eventually_gt_atTop (1:ℝ)] with T hN hT
  have hV : 0 < cT T*T := mul_pos (div_pos (Real.log_pos hT) (by positivity)) (by linarith)
  rw [far_l1_exact d j T _ _ hi hn, ←ENNReal.ofReal_inv_of_pos hV,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), ←mul_assoc]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hN.2 htail).trans hL.le)

end W4CountMass
