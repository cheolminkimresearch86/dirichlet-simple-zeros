module

public import SelectedAnalysis.W4Region
public import SelectedAnalysis.W4SquareEnvelope

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Window W2Selection W4Blocks
open W3ClassicalBridge SelectedEnergy.Analytic W4Envelope
open scoped Topology ENNReal
namespace W4Region
variable {q J : ℕ} [NeZero q]

/-- An all-line ℓ¹ cell cover supplies the fourth moment used when a block
indicator replaces the true-winner indicator. -/
theorem fourth_from_cover (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) {K : ℝ → ℝ} (hc : Continuous K)
    {w : ℤ → ℝ} (hn : ∀ n,0≤w n) (hs : Summable w) (hk : Covers K w) :
    ∃ M : ℝ, ∀ᶠ T : ℝ in atTop, (∫ v, (actualD d j K T v)^4 ∂mu T) ≤ M := by
  obtain ⟨D,hD,rest⟩ := uniform_actual_two_four d grh j ef
  let C := (∑' n,w n)*D
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg hn) hD
  refine ⟨C^4,?_⟩
  filter_upwards [rest,V_infty.eventually_gt_atTop 0] with T h hp
  let f := actualD d j K T
  have hnorm : eLpNorm f 4 (mu T) ≤ ENNReal.ofReal C :=
    (eLpNorm_mono_measure _ (window_le_all hp)).trans (h K hc.measurable w hn hs hk 4 (Or.inr rfl))
  have mem : MemLp f 4 (mu T) :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  rw [mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hnorm
  let X := ∫ v, (f v)^4 ∂mu T
  have hX : 0 ≤ X := integral_nonneg (fun _ => by positivity)
  have eqn (x : ℝ) : ‖x‖^(4:ℝ) = x^4 := by
    rw [Real.rpow_ofNat,Real.norm_eq_abs, (show Even (4:ℕ) by decide).pow_abs]
  have hq : X^(4:ℝ)⁻¹ ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    simpa only [ENNReal.toReal_ofNat,eqn,X] using hnorm
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hX _) hq (by norm_num : (0:ℝ)≤4)
  rw [←Real.rpow_mul hX] at h
  norm_num at h
  exact h

end W4Region
