module

public import SelectedAnalysis.W4SquareEnvelope
public import SelectedAnalysis.W4FourSmooth
public import SelectedAnalysis.W3SelectedLimits

public section
noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Boundary W2Window W4Four
open W3ClassicalBridge SelectedEnergy.Analytic
open scoped Topology ENNReal
namespace W4Envelope
variable {q J : ℕ} [NeZero q]

/-- The closed-cell suprema themselves tend to zero in ℓ¹, not merely pointwise. -/
theorem smooth_bin_sum_zero {ι : Type*} {l : Filter ι} {ν : ι → ℝ}
    (hp : ∀ i,0 < ν i) (hν : Tendsto ν l (𝓝 0)) (g : ℝ → ℝ) (hg : Integrable g)
    (hs : HasCompactSupport g) (eg : Function.Even g) {w : ℤ → ℝ}
    (hw : ∀ n,0 ≤ w n) (sw : Summable w) (cw : Covers (invR g) w) :
    Tendsto (fun i => ∑' n, binSup ((smoothK g hg hs (hp i) : ℝ → ℝ) - invR g) n) l (𝓝 0) := by
  let D i := (smoothK g hg hs (hp i) : ℝ → ℝ) - invR g
  have cv (i) : Covers (D i) (errorWeight w (ν i)) := smooth_error_cell g hg hs eg w cw (hp i)
  have sm (i) := errorWeight_summable w hw sw (hp i).le
  have hpos : Tendsto ν l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hν,.of_forall hp⟩
  have lim := (errorWeight_tends_zero w hw sw).comp hpos
  exact squeeze_zero (fun i => tsum_nonneg (binSup_nonneg (cv i)))
    (fun i => (binSup_summable (cv i) (sm i)).tsum_le_tsum (binSup_le (cv i)) (sm i)) lim

/-- Height-uniform L² and L⁴ differences on the whole normalized real line. -/
theorem smooth_difference_two_four (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g)
    (eg : Function.Even g) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (sw : Summable w)
    (cw : Covers (invR g) w) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ν : ℝ, ∀ hν : 0 < ν, ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
      eLpNorm (actualD d j (smoothK g hg hs hν) T - actualD d j (invR g) T)
        p (normVolume (cT T*T)) ≤ ENNReal.ofReal ((∑' n, errorWeight w ν n)*B) := by
  obtain ⟨B,b,ht⟩ := uniform_actual_two_four d grh j ef
  refine ⟨B,b,?_⟩
  filter_upwards [ht] with T hT
  intro ν hν p hp
  rw [←actual_sub]
  exact hT _ ((smoothK g hg hs hν).continuous.sub (continuous_inv g hg)).measurable _
    (fun n => (errorWeight_bound w hw hν.le n).1) (errorWeight_summable w hw sw hν.le)
    (smooth_error_cell g hg hs eg w cw hν) p hp

/-- Uniform smoothing bound with the exact mollifier, valid for every selector,
for every sufficiently large height, and for every positive smoothing radius. -/
theorem uniform_smooth_square (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g)
    (eg : Function.Even g) {w : ℤ → ℝ} (hw : ∀ n, 0 ≤ w n) (sw : Summable w)
    (cw : Covers (invR g) w) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ A : Set ℝ, ∀ ν : ℝ, ∀ hν : 0 < ν,
      |(∫ v in A, actualD d j (smoothK g hg hs hν) T v ^ 2 ∂mu T) -
        ∫ v in A, actualD d j (invR g) T v ^ 2 ∂mu T| ≤ (∑' n, errorWeight w ν n)*B := by
  obtain ⟨C,hC,ht⟩ := square_error_uniform d grh j ef
  let v := fun n : ℤ => 2*w n
  have sv : Summable v := sw.mul_left 2
  have nv n : 0 ≤ v n := mul_nonneg (by norm_num) (hw n)
  let B := C*((∑' n, v n)*C)
  refine ⟨B,mul_nonneg hC (mul_nonneg (tsum_nonneg nv) hC), ?_⟩
  filter_upwards [ht] with T hT
  intro A ν hν
  let K := smoothK g hg hs hν
  have du : Covers ((K : ℝ → ℝ)-invR g) (errorWeight w ν) := smooth_error_cell g hg hs eg w cw hν
  have av : Covers ((K : ℝ → ℝ)+invR g) v := by
    intro n x hx
    change |smoothK g hg hs hν x + invR g x| ≤ 2*w n
    apply (abs_add_le ..).trans
    rw [smoothK_eq g hg hs eg,abs_mul]
    have z := mul_le_mul_of_nonneg_right (inv_bump_bound hν x) (abs_nonneg (invR g x))
    linarith [cw n x hx]
  have hh := hT A K (invR g) K.continuous (continuous_inv g hg) (errorWeight w ν) v
    (fun n => (errorWeight_bound w hw hν.le n).1) nv (errorWeight_summable w hw sw hν.le) sv du av
  exact hh.trans_eq (by unfold B; ring)

/-- A fixed approximation is chosen at the tolerance stage before the height cutoff.
The selector can vary with height. -/
theorem limit_of_smooth_square {ι : Type*} {l : Filter ι} [NeBot l]
    (d : Family q J) (grh : ComponentGRH d) (j : Fin J) (ef : ExplicitFormula d j)
    (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g) (eg : Function.Even g)
    {w : ℤ → ℝ} (hw : ∀ n,0 ≤ w n) (sw : Summable w) (cw : Covers (invR g) w)
    (A : ℝ → Set ℝ) {ν : ι → ℝ} (hp : ∀ i,0 < ν i) (hν : Tendsto ν l (𝓝 0))
    {c : ι → ℝ} {z : ℝ} (hc : Tendsto c l (𝓝 z))
    (hfixed : ∀ᶠ i in l, Tendsto (fun T => ∫v in A T,
      actualD d j (smoothK g hg hs (hp i)) T v^2 ∂mu T) atTop (𝓝 (c i))) :
    Tendsto (fun T => ∫v in A T, actualD d j (invR g) T v^2 ∂mu T) atTop (𝓝 z) := by
  obtain ⟨B,_,hT⟩ := uniform_smooth_square d grh j ef g hg hs eg hw sw cw
  have err : Tendsto (fun i => (∑' n, errorWeight w (ν i) n)*B) l (𝓝 0) := by
    have hpos : Tendsto ν l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hν,.of_forall hp⟩
    simpa using ((errorWeight_tends_zero w hw sw).comp hpos).mul_const B
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨i,herr,hdc,hi⟩ := ((err.eventually_lt_const hthird).and
    ((Metric.tendsto_nhds.mp hc _ hthird).and hfixed)).exists
  filter_upwards [hT,Metric.tendsto_nhds.mp hi _ hthird] with T hbc hfit
  let x := ∫ v in A T, actualD d j (invR g) T v^2 ∂mu T
  let y := ∫ v in A T, actualD d j (smoothK g hg hs (hp i)) T v^2 ∂mu T
  have hxy : dist x y ≤ (∑' n, errorWeight w (ν i) n)*B := by
    rw [dist_comm,Real.dist_eq]
    exact hbc (A T) (ν i) (hp i)
  calc dist x z ≤ dist x y + dist y z := dist_triangle .. 
       _ ≤ dist x y + (dist y (c i) + dist (c i) z) := add_le_add_right (dist_triangle ..) _
       _ < ε := by
         change dist y (c i) < ε/3 at hfit
         linarith

end W4Envelope
