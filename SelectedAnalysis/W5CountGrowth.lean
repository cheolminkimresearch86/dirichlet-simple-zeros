module

public import SelectedAnalysis.W5GrowthTarget
public import SelectedAnalysis.W5CountAngular
public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- The additive constant p is fixed independently of the radius. -/
def growthWith (d : Family q J) (p : ℝ) : Prop :=
  ∀ c R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, |s.re - c| ≤ R → 2 ≤ |s.im| →
      ‖familySum d s‖ ≤ C * (1 + |s.im|) ^ (p + max 0 (-s.re))

/-- Compactness supplies the bounded-height part excluded from the original bound. -/
theorem growth_all_heights (d : Family q J) {p : ℝ} (hp : 0≤p) (h : growthWith d p)
    (c : ℝ) {R : ℝ} (hR : 0<R) :
    ∃ K : ℝ, 1≤K ∧ ∀ z : ℂ, |z.re-c|≤R →
      ‖familySum d z‖ ≤ K*(1+|z.im|)^(p+max 0 (-z.re)) := by
  obtain ⟨C,hC,hu⟩ := h c R hR
  let F := familySum d
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (|c|+R+2)).exists_bound_of_continuousOn
    (differentiable_familySum d).continuous.continuousOn
  let K := max 1 (max B C)
  have h1 : 1≤K := le_max_left .. 
  have h2 : B≤K := (le_max_left B C).trans (le_max_right ..)
  have h3 : C≤K := (le_max_right B C).trans (le_max_right ..)
  refine ⟨K,h1,?_⟩
  intro z hz
  have base : 1≤1+|z.im| := by linarith [abs_nonneg z.im]
  have expo : 0 ≤ p+max 0 (-z.re) := by linarith [le_max_left 0 (-z.re)]
  have pw := Real.one_le_rpow base expo
  by_cases hi : 2≤|z.im|
  · exact (hu z hz hi).trans (mul_le_mul_of_nonneg_right h3 (zero_le_one.trans pw))
  · have ha : |z.re| ≤ |z.re-c|+|c| := by simpa using abs_add_le (z.re-c) c
    have mem : z∈closedBall (0:ℂ) (|c|+R+2) := by
      rw [mem_closedBall,dist_zero_right]
      linarith [z.norm_le_abs_re_add_abs_im]
    exact (hB z mem).trans (h2.trans (le_mul_of_one_le_right (zero_le_one.trans h1) pw))

/-- Jensen circle-average bound for the actual F. The logarithm is circle integrable
even when a zero lies on the circle. The pointwise argument treats log 0 = 0 separately. -/
theorem circle_growth_generic (d : Family q J) {p : ℝ} (hp : 0≤p) (h : growthWith d p)
    {c R : ℝ} (hc : 0≤c) (hr : 0<R) : ∃ k : ℝ, 0≤k ∧ ∀ t X : ℝ,
    1+|t|+R≤X →
    Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((c:ℂ)+t*Complex.I) R ≤
      k + (p+R/Real.pi)*Real.log X := by
  obtain ⟨K,hK,hu⟩ := growth_all_heights d hp h c hr
  refine ⟨Real.log K,Real.log_nonneg hK,?_⟩
  intro t X ht
  let z₀ : ℂ := c+t*Complex.I
  let f := fun z : ℂ => max 0 (-z.re)
  have ff : Continuous f := continuous_const.max Complex.continuous_re.neg
  have hc₀ : z₀.re=c := by simp [z₀]
  have ht₀ : z₀.im=t := by simp [z₀]
  have hX : 1≤X := by linarith [abs_nonneg t]
  have hLX := Real.log_nonneg hX
  have hk := (zero_lt_one.trans_le hK)
  have hF : AnalyticOnNhd ℂ (familySum d) (sphere z₀ |R|) := fun z _ => analytic_familySum d z
  have ci := hF.meromorphicOn.circleIntegrable_log_norm
  have cu : Continuous (fun z => Real.log K+p*Real.log X + Real.log X*f z) :=
    continuous_const.add (continuous_const.mul ff)
  have cb := Real.circleAverage_mono (c:=z₀) (R:=R) ci
    (cu.continuousOn.circleIntegrable' (c:=z₀) (R:=R))
  have pt (z : ℂ) (hz : z∈sphere z₀ |R|) :
      Real.log ‖familySum d z‖ ≤ Real.log K+p*Real.log X + Real.log X*f z := by
    have hd : ‖z-z₀‖ = R := by simpa [mem_sphere,dist_eq_norm,abs_of_pos hr] using hz
    have reBound : |z.re-c|≤R := by simpa [Complex.sub_re,hc₀,hd] using Complex.abs_re_le_norm (z-z₀)
    have imBound : |z.im-t|≤R := by simpa [Complex.sub_im,ht₀,hd] using Complex.abs_im_le_norm (z-z₀)
    have ay : |z.im|≤|t|+R := by
      have ha : |z.im| ≤ |z.im-t|+|t| := by simpa using abs_add_le (z.im-t) t
      linarith
    have ef : 0≤p+f z := by dsimp [f]; linarith [le_max_left 0 (-z.re)]
    by_cases hz' : familySum d z=0
    · rw [hz',norm_zero,Real.log_zero]
      exact add_nonneg (add_nonneg (Real.log_nonneg hK) (mul_nonneg hp hLX)) (mul_nonneg hLX (le_max_left ..))
    · have le := (hu z reBound).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith : 1+|z.im|≤X) ef) hk.le)
      have lg := Real.log_le_log (norm_pos_iff.mpr hz') le
      rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _).ne',
        Real.log_rpow (zero_lt_one.trans_le hX)] at lg
      dsimp [f]
      linarith
  have top := cb pt
  have sci : CircleIntegrable (fun z : ℂ => Real.log X*f z) z₀ R :=
    (continuous_const.mul ff).continuousOn.circleIntegrable'
  rw [Real.circleAverage_fun_add (circleIntegrable_const _ _ _) sci,
    Real.circleAverage_const] at top
  have sm : Real.circleAverage (fun z => Real.log X*f z) z₀ R = Real.log X*Real.circleAverage f z₀ R :=
    Real.circleAverage_fun_smul (𝕜:=ℝ)
  rw [sm] at top
  have ang : Real.circleAverage f z₀ R ≤ R/Real.pi := angular_cost (hc₀ ▸ hc) hr.le
  linarith [mul_le_mul_of_nonneg_left ang hLX]

theorem circle_growth (d : Family q J) (h : W5JensenObligations.polynomialGrowth q J d)
    {c R : ℝ} (hc : 0≤c) (hr : 0<R) : ∃ k : ℝ, 0≤k ∧ ∀ t X : ℝ, 1+|t|+R≤X →
    Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((c:ℂ)+t*Complex.I) R ≤
      k + (1+R/Real.pi)*Real.log X := circle_growth_generic d (p:=1) (by norm_num) h hc hr

theorem circle_growth4 (d : Family q J) (h : W5JensenObligations.polynomialGrowth4 q J d)
    {c R : ℝ} (hc : 0≤c) (hr : 0<R) : ∃ k : ℝ, 0≤k ∧ ∀ t X : ℝ, 1+|t|+R≤X →
    Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((c:ℂ)+t*Complex.I) R ≤
      k + (4+R/Real.pi)*Real.log X := circle_growth_generic d (p:=4) (by norm_num) h hc hr

end W5CountDisk
