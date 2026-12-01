module

public import SelectedAnalysis.W4EnvelopeTail
public import SelectedAnalysis.W4Cell
public import SelectedAnalysis.W2Boundary
public import SelectedAnalysis.W2WeightTransfer

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W3EndMajorant W2Boundary
open W3ClassicalBridge SelectedEnergy.Analytic
open scoped Topology ENNReal
namespace W4Envelope
variable {q J : ℕ} [NeZero q]

/-- The same normalization as the all-line boundary estimates, including both exterior shoulders. -/
theorem normalized_actual (d : Family q J) (j : Fin J) (T : ℝ) {K : ℝ → ℝ}
    (hK : Measurable K) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hk : Covers K w) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (actualD d j K T) p (normVolume (cT T*T)) ≤
      ENNReal.ofReal (∑' n, w n) * eLpNorm (actualD d j cell T) p (normVolume (cT T*T)) := by
  unfold normVolume
  have hc : (ENNReal.ofReal (cT T*T))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [eLpNorm_smul_measure_of_ne_zero hc,eLpNorm_smul_measure_of_ne_zero hc,smul_eq_mul,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_right (actual_eLpNorm d j T hK hw hs hk hp) _

private theorem normalized_cell (d : Family q J) (j : Fin J) {T B : ℝ} (hV : 0 < cT T*T)
    {n : ℕ} (hn : 0 < n) (hi : Integrable (fun v => actualD d j cell T v ^ n) volume)
    (h : (cT T*T)⁻¹ * (∫ v : ℝ, actualD d j cell T v ^ n) ≤ B) :
    eLpNorm (actualD d j cell T) n (normVolume (cT T*T)) ≤ ENNReal.ofReal (B^(n:ℝ)⁻¹) := by
  let C := actualD d j cell T
  have nm := (W3Wide.cell_measurable d j T).aestronglyMeasurable (μ:=volume)
  have nn v : 0 ≤ C v := actual_nonneg d j W3Wide.cell_nonneg T v
  have cast : ((n:ℝ≥0∞).toReal) = (n:ℝ) := by simp
  have eqn v : ‖C v‖ ^ (n:ℝ≥0∞).toReal = C v ^ n := by
    rw [cast,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (nn _)]
  have h0 : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have ml : MemLp C n volume := by
    apply (integrable_norm_rpow_iff nm h0 (by simp)).mp
    change Integrable (fun v => ‖C v‖ ^ (n:ℝ≥0∞).toReal) volume
    simpa only [eqn] using hi
  have mt : MemLp C n (normVolume (cT T*T)) := ml.smul_measure (by simpa [ENNReal.inv_ne_top] using (ENNReal.ofReal_pos.mpr hV).ne')
  rw [mt.eLpNorm_eq_integral_rpow_norm h0 (by simp)]
  simp_rw [eqn]
  rw [cast,normVolume,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hV.le,smul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hV.le)
    (integral_nonneg (fun v => pow_nonneg (nn v) n))) h (by positivity))

/-- One height cutoff and one constant for both exponents and every admissible envelope. -/
theorem uniform_actual_two_four (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ K : ℝ → ℝ, Measurable K → ∀ w : ℤ → ℝ, (∀ n, 0 ≤ w n) → Summable w → Covers K w →
      ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
      eLpNorm (actualD d j K T) p (normVolume (cT T*T)) ≤ ENNReal.ofReal ((∑' n, w n)*B) := by
  obtain ⟨B₂,b₂,h₂⟩ := W4Cell.normalized_second_count d grh j ef
  obtain ⟨B₄,b₄,h₄⟩ := W3NarrowFourth.normalized_cell_fourth d grh j ef
  let B := max (B₂^(2:ℝ)⁻¹) (B₄^(4:ℝ)⁻¹)
  refine ⟨B, le_max_of_le_left (Real.rpow_nonneg b₂ _), ?_⟩
  filter_upwards [h₂,h₄,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T htwo hfour hT hlog
  have hc : 1 ≤ cT T := (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr (by simpa using hlog)
  have hV : 0 < cT T*T := mul_pos (by linarith) (by linarith)
  have i₄ := W3Wide.cell_fourth_integrable d j hc
  have i₂ := i₄.mono' (((W3Wide.cell_measurable d j T).pow_const 2).aestronglyMeasurable)
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact (W4Cell.cell_powers d j T v).2)
  intro K hK w hw hs hk p hp
  have hb : eLpNorm (actualD d j cell T) p (normVolume (cT T*T)) ≤ ENNReal.ofReal B := by
    rcases hp with rfl | rfl
    · exact (normalized_cell d j hV (n:=2) (by decide) i₂ htwo.1).trans (ENNReal.ofReal_le_ofReal (le_max_left ..))
    · exact (normalized_cell d j hV (n:=4) (by decide) i₄ hfour).trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
  rw [ENNReal.ofReal_mul (tsum_nonneg hw)]
  exact (normalized_actual d j T hK hw hs hk (by rcases hp with rfl|rfl <;> norm_num)).trans
    (mul_le_mul_right hb _)

end W4Envelope
