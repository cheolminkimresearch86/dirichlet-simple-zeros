module

public import SelectedAnalysis.W4Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Topology Convolution
namespace W4Four

theorem inv_bump_error {ν : ℝ} (hν : 0<ν) (v : ℝ) :
    |invR (ψ hν) v - 1| ≤ 2*π*ν*|v| := by
  let φ := ψ hν
  let phase := fun x : ℝ => -2*π*x*(-v)
  let F := fun x : ℝ => Complex.exp ((phase x : ℂ)*Complex.I) * (φ x : ℂ)
  have hi : Integrable (liftR φ) := (bump hν).integrable_normed.ofReal
  have hF : Integrable F := by
    have hp : Continuous φ := (bump hν).continuous_normed
    apply hi.norm.mono' ((by dsimp [F,phase]; fun_prop : Continuous F).aestronglyMeasurable)
    filter_upwards with x
    simp [F,liftR,Complex.norm_exp]
  have h0 : (∫ x, liftR φ x) = 1 := by simp [liftR,integral_complex_ofReal,φ,ψ_mass]
  have he : 𝓕⁻ (liftR φ) v = ∫ x, F x := by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    rfl
  have point (x : ℝ) : ‖F x - liftR φ x‖ ≤ (2*π*ν*|v|) * φ x := by
    have pos : 0 ≤ φ x := (bump hν).nonneg_normed x
    by_cases hx : φ x = 0
    · simp [F,liftR,hx]
    have sm : x ∈ Function.support ((bump hν).normed volume) := hx
    rw [(bump hν).support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at sm
    change |x| < ν at sm
    change ‖Complex.exp (↑(phase x)*Complex.I)*(φ x:ℂ)-(φ x:ℂ)‖ ≤ _
    rw [←sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
    apply mul_le_mul_of_nonneg_right _ pos
    rw [mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    simp [phase,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos]
    gcongr

  have z : ‖𝓕⁻ (liftR φ) v - 1‖ ≤ 2*π*ν*|v| := by
    rw [he,←h0,←integral_sub hF hi]
    apply (norm_integral_le_integral_norm _).trans
    have b := (integral_mono (hF.sub hi).norm
       ((bump hν).integrable_normed.const_mul (2*π*ν*|v|)) point)
    simpa [integral_const_mul,φ,(bump hν).integral_normed] using b
  exact (Complex.abs_re_le_norm (𝓕⁻ (liftR φ) v - 1)).trans z

def errorWeight (w : ℤ → ℝ) (ν : ℝ) (n : ℤ) : ℝ :=
  w n * min 2 (2*π*ν*(|(n:ℝ)|+1))

theorem errorWeight_bound (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) {ν : ℝ} (hν : 0≤ν) (n : ℤ) :
    0 ≤ errorWeight w ν n ∧ errorWeight w ν n ≤ w n * 2 := by
  unfold errorWeight
  constructor
  · exact mul_nonneg (hw _) (le_min (by norm_num) (by positivity))
  · exact mul_le_mul_of_nonneg_left (min_le_left ..) (hw _)

theorem errorWeight_summable (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    {ν : ℝ} (hν : 0≤ν) : Summable (errorWeight w ν) :=
  (hs.mul_right 2).of_nonneg_of_le (fun n => (errorWeight_bound w hw hν n).1)
    (fun n => (errorWeight_bound w hw hν n).2)

theorem errorWeight_tends_zero (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w) :
    Tendsto (fun ν : ℝ => ∑' n, errorWeight w ν n) (𝓝[>] 0) (𝓝 0) := by
  have pt (n : ℤ) : Tendsto (fun ν : ℝ => errorWeight w ν n) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ν : ℝ => errorWeight w ν n) := by unfold errorWeight; fun_prop
    simpa [errorWeight] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := tendsto_tsum_of_dominated_convergence (hs.mul_right 2) pt (by
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0<ν) n
    simpa [Real.norm_eq_abs,abs_of_nonneg (errorWeight_bound w hw hν.le n).1] using
       (errorWeight_bound w hw hν.le n).2)
  simpa using h

theorem smooth_error_cell (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g)
    (eg : Function.Even g) (w : ℤ → ℝ) (hw : ∀ (n : ℤ) (x : ℝ), |x-(n:ℝ)| ≤ 1/2 → |invR g x| ≤ w n)
    {ν : ℝ} (hν : 0<ν) (n : ℤ) (x : ℝ) (hx : |x-(n:ℝ)| ≤ 1/2) :
    |smoothK g hg hs hν x - invR g x| ≤ errorWeight w ν n := by
  rw [smoothK_eq _ _ _ eg,←sub_one_mul,abs_mul,mul_comm]
  apply mul_le_mul (hw _ _ hx) _ (abs_nonneg _) ((abs_nonneg _).trans (hw _ _ hx))
  apply le_min
  · calc |invR (ψ hν) x - 1| ≤ |invR (ψ hν) x| + |(1:ℝ)| := abs_sub _ _
         _ ≤ 2 := by linarith [inv_bump_bound hν x,abs_one (α:=ℝ)]
  · apply (inv_bump_error hν x).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [abs_sub_abs_le_abs_sub x (n:ℝ)]
end W4Four
