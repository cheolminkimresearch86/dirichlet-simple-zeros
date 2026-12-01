module

public import SelectedAnalysis.W4WinnerSmooth
public import SelectedAnalysis.W4Spectral
public import SelectedAnalysis.W4CountTest
public import SelectedAnalysis.W4Decay
public import SelectedAnalysis.W4Blocks

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Window W2Selection W4Four W4Spectral W4Cos
open W3ClassicalBridge W3Log SelectedEnergy.Analytic
open scoped Topology
namespace W4Envelope

/-- Exact cost and the existing W3 selector on the genuine cosine kernel.
A discrete cover is the public interface to the independent cosine-decay proof. -/
theorem true_cosine_of_cover {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j : Fin (n+1)) (ef : ExplicitFormula d j) {A B : ℝ}
    (hshift : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2) T v-lineLog (d.χ k) (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T)))
    (hsel : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ k) T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T)))
    {a : ℝ} (ha : 0<a) (h1 : a<1) {w : ℤ → ℝ} (hw : ∀ n,0≤w n)
    (sw : Summable w) (cw : Covers (K0 a) w) :
    Tendsto (fun T => ∫v in trueWinner d T j, actualD d j (K0 a) T v^2 ∂mu T) atTop
        (𝓝 ((W2CosineCost.A a + W2CosineCost.B a) / ((n+1:ℕ):ℝ))) ∧
    Tendsto (fun T => ∫v in trueWinner d T j, actualD d j W4CountTest.Hcnt T v ∂mu T) atTop
      (𝓝 (1/((n+1:ℕ):ℝ))) := by
  let b := (a+1)/2
  have hb : a<b := by dsimp [b]; linarith
  have hb1 : b<1 := by dsimp [b]; linarith
  let ν (i : ℕ) : ℝ := 1/(i+1)
  have hp (i) : 0<ν i := by dsimp [ν]; positivity
  have hz : Tendsto ν atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hband : ∀ᶠ i : ℕ in atTop, a + ν i < b := by
    filter_upwards [hz.eventually_lt_const (sub_pos.mpr hb)] with i hi
    linarith
  have ws := fun i (hi : a + ν i < b) => W3SelectedLimits.true_winner_limits d grh j ef hshift hsel
    (Knu ha (hp i)) W4CountTest.Hcnt (Knu_even ha (hp i)) W4CountTest.even W4CountTest.nonnegative
    W4CountTest.unit_mass (ha.trans hb) hb1 (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1)
    (smooth_band ha (hp i) hi) W4CountTest.band
  refine ⟨?_,?_⟩
  · exact limit_of_smooth_square d grh j ef (g a) (g_int ha) (g_compact a) (g_even a)
      hw sw cw (fun T => trueWinner d T j) hp hz ((smooth_cost_limit hp hz ha hb).div_const _)
      (hband.mono (fun i hi => (ws i hi).1))
  · obtain ⟨i,hi⟩ := hband.exists
    exact (ws i hi).2

/-- Both genuine selected means, with no envelope, bandwidth, smoothing or count-test input. -/
theorem true_cosine_and_count {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j : Fin (n+1)) (ef : ExplicitFormula d j) {A B : ℝ}
    (hshift : W4Blocks.ShiftBound d A) (hsel : W4Blocks.SelbergBound d B)
    {a : ℝ} (ha : 0<a) (h1 : a<1) :
    Tendsto (fun T => ∫v in trueWinner d T j, actualD d j (K0 a) T v^2 ∂mu T) atTop
        (𝓝 ((W2CosineCost.A a + W2CosineCost.B a) / ((n+1:ℕ):ℝ))) ∧
    Tendsto (fun T => ∫v in trueWinner d T j, actualD d j W4CountTest.Hcnt T v ∂mu T) atTop
        (𝓝 (1/((n+1:ℕ):ℝ))) := by
  obtain ⟨w,hw,hs,hc⟩ := W4Decay.K0_cover ha h1
  exact true_cosine_of_cover d grh j ef hshift hsel ha h1 hw hs hc

end W4Envelope
