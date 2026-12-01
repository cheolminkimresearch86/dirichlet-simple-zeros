module

public import SelectedAnalysis.W4KeptCost
public import SelectedAnalysis.W4UniformEnvelope

public section
noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Boundary W4Local W2Selection W4Won
open SelectedEnergy.Analytic W3ClassicalBridge W4Envelope
open scoped Topology ENNReal Classical Function
namespace W4EnergyBudget
variable {q J : ℕ} [NeZero q]

/-- The all-line vector discrepancy on the exact retained rows. L precedes R, and both
are fixed while the height tends to infinity. The cutoff for the count moments is uniform. -/
theorem comm_small (d : Family q J) (grh : ComponentGRH d) (j₀ j : Fin J)
    (ef : ExplicitFormula d j) {K : ℝ → ℝ} (hK : Measurable K)
    {w : ℤ → ℝ} (hw : ∀ n,0≤w n) (sw : Summable w) (cw : Covers K w)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
    eLpNorm (commutator d j T K (tag (edges d j₀ T R j) R)) 2 (normVolume (V T)) ≤
      ENNReal.ofReal ε := by
  obtain ⟨B,hB,bd⟩ := uniform_actual_two_four d grh j ef
  let M := (∑' n, w n)*B
  have nM : 0 ≤ M := mul_nonneg (tsum_nonneg hw) hB
  have hhalf : 0<ε/2 := by positivity
  have cwabs : Covers (fun u => |K u|) w := fun n u hu => by simpa using cw n u hu
  have ht : Tendsto (fun L => Real.sqrt 2*((∑' n, farWeight w L n)*B)) atTop (𝓝 0) := by
    simpa using ((farWeight_tendsto_zero hw sw).mul_const B).const_mul (Real.sqrt 2)
  filter_upwards [ht.eventually_lt_const hhalf,eventually_ge_atTop (0:ℝ)] with L htail hL
  have hr : Tendsto (fun R : ℝ => Real.sqrt 2*(M*(4*L/R)^(1/4:ℝ))) atTop (𝓝 0) := by
    have e : Tendsto (fun R : ℝ => 4*L/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((e.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/4)).const_mul M).const_mul (Real.sqrt 2)
  filter_upwards [hr.eventually_lt_const hhalf,eventually_gt_atTop (0:ℝ)] with R hnear hR
  filter_upwards [bd,W4Blocks.V_infty.eventually_ge_atTop R] with T hT hVR
  let t := (∑' n, farWeight w L n)*B
  have nt : 0 ≤ t := mul_nonneg (tsum_nonneg (farWeight_nonneg hw L)) hB
  have ne : 0 ≤ 4*L/R := by positivity
  have f1 := hT (fun u => |K u|) (continuous_abs.measurable.comp hK) w hw sw cwabs 4 (Or.inr rfl)
  have f2 := hT (truncated K L) (truncated_measurable hK L) (farWeight w L)
    (farWeight_nonneg hw L) (farWeight_summable hw sw L) (covers_far cwabs hw L) 2 (Or.inl rfl)
  apply (W4KeptCost.energy_bound d j₀ j hR hVR hL K hK).trans
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal M * (ENNReal.ofReal (4*L/R))^(1/4:ℝ) +
          ENNReal.ofReal t) := by
        exact mul_le_mul_right (add_le_add (mul_le_mul_left f1 _) f2) _
    _ = ENNReal.ofReal (Real.sqrt 2*(M*(4*L/R)^(1/4:ℝ)+t)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg ne (by norm_num : (0:ℝ)≤1/4),←ENNReal.ofReal_mul nM,
        ←ENNReal.ofReal_add (mul_nonneg nM (Real.rpow_nonneg ne _)) nt,
        ←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change Real.sqrt 2*t < ε/2 at htail
      change Real.sqrt 2*(M*(4*L/R)^(1/4:ℝ)) < ε/2 at hnear
      linarith only [htail,hnear]

end W4EnergyBudget
