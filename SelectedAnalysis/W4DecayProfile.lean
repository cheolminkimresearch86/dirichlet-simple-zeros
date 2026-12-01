module

public import SelectedAnalysis.W4CosProfile
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff
namespace W4Decay
def P (a x : ℝ) := √(W4Cos.profile a x)
def H (a x : ℝ) := √(a-x) * P a x
def H₁ (a x : ℝ) := √(a-x) * deriv (P a) x - P a x / (2*√(a-x))
def H₂ (a x : ℝ) := √(a-x) * deriv (deriv (P a)) x -
  deriv (P a) x / √(a-x) - P a x / (4 * (√(a-x))^3)

theorem smooth_P {a x : ℝ} (ha : 0<a) (hx : x ∈ Icc 0 a) :
    ContDiffAt ℝ ∞ (P a) x :=
  (W4Cos.profile_smooth a).contDiffAt.sqrt (W4Cos.profile_pos ha hx).ne'

theorem g_right {a x : ℝ} (ha : 0<a) (hx : x ∈ Icc 0 a) :
    W4Cos.g a x = H a x := by
  simp only [W4Cos.g,H,P,W4Cos.Q_right ha hx,Real.sqrt_mul (sub_nonneg.mpr hx.2)]

theorem first_deriv {a x : ℝ} (ha : 0<a) (hx : x ∈ Ico 0 a) :
    HasDerivAt (H a) (H₁ a x) x := by
  have hP := ((smooth_P ha ⟨hx.1,hx.2.le⟩).differentiableAt (by simp)).hasDerivAt
  have hD := ((hasDerivAt_id x).const_sub a).sqrt (sub_ne_zero.mpr hx.2.ne')
  convert hD.mul hP using 1
  · rfl
  · simp [H₁,id_eq]; ring

theorem second_deriv {a x : ℝ} (ha : 0<a) (hx : x ∈ Ico 0 a) :
    HasDerivAt (H₁ a) (H₂ a x) x := by
  have h := smooth_P ha ⟨hx.1,hx.2.le⟩
  have hp := (h.differentiableAt (by simp)).hasDerivAt
  have hp' := ((h.derivWithin (m:=1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hd := ((hasDerivAt_id x).const_sub a).sqrt (sub_ne_zero.mpr hx.2.ne')
  have hr : 0 < √(a-x) := sqrt_pos.mpr (sub_pos.mpr hx.2)
  have hk := (hd.mul hp').sub (hp.div (hd.const_mul 2) (by simpa using hr.ne'))
  convert hk using 1
  · rfl
  · simp [H₂,id_eq]
    field_simp [hr.ne']
    <;> ring

theorem uniform_profile {a : ℝ} (ha : 0<a) : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc 0 a,
    |P a x| ≤ M ∧ |deriv (P a) x| ≤ M ∧ |deriv (deriv (P a)) x| ≤ M := by
  have h0 : ContinuousOn (P a) (Icc 0 a) :=
    fun x hx => (smooth_P ha hx).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (deriv (P a)) (Icc 0 a) := fun x hx =>
    ((smooth_P ha hx).derivWithin (m:=1) (by simp)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (deriv (deriv (P a))) (Icc 0 a) := fun x hx =>
    (((smooth_P ha hx).derivWithin (m:=2) (by simp)).derivWithin (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h0
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
  refine ⟨max 1 (max M (max N S)),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro x hx
  simp only [Real.norm_eq_abs] at hM hN hS
  exact ⟨(hM x hx).trans ((le_max_left ..).trans (le_max_right ..)),
    (hN x hx).trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)),
    (hS x hx).trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))⟩

theorem weighted_bounds {a : ℝ} (ha : 0<a) (ha1 : a<1) : ∃ C : ℝ, 0<C ∧
    (∀ x ∈ Icc 0 a, |H a x| ≤ C*√(a-x)) ∧
    (∀ x ∈ Ico 0 a, |H₁ a x| ≤ C/√(a-x) ∧ |H₂ a x| ≤ C/(√(a-x))^3) := by
  obtain ⟨M,hM,hm⟩ := uniform_profile ha
  refine ⟨3*M, by positivity, ?_, ?_⟩
  · intro x hx
    have t := (hm x hx).1
    rw [H,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
    gcongr
    linarith
  · intro x hx
    obtain ⟨hp,hp',hp''⟩ := hm x ⟨hx.1,hx.2.le⟩
    let s := √(a-x)
    have hs : 0<s := sqrt_pos.mpr (sub_pos.mpr hx.2)
    have hs1 : s ≤ 1 := (Real.sqrt_le_one.mpr (by linarith [hx.1]))
    have hs2 : s^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs1 2
    have hs4 : s^4 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs1 4
    have ea : |H₁ a x| ≤ s*|deriv (P a) x|+|P a x|/(2*s) := by
      unfold H₁; simpa [s,abs_mul,abs_div,abs_of_nonneg (sqrt_nonneg _)] using
        abs_sub (√(a-x)*deriv (P a) x) (P a x/(2*√(a-x)))
    have eb : |H₂ a x| ≤ s*|deriv (deriv (P a)) x|+|deriv (P a) x|/s+|P a x|/(4*s^3) := by
      unfold H₂
      refine (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl |>.trans_eq ?_)
      simp [s,abs_mul,abs_div,abs_pow,abs_of_nonneg (sqrt_nonneg _)]
    constructor
    · apply ea.trans
      calc _ ≤ s*M+M/(2*s) := by gcongr
           _ ≤ 3*M/s := by
             field_simp [hs.ne']
             nlinarith [mul_le_mul_of_nonneg_right hs2 hM.le]
    · apply eb.trans
      calc _ ≤ s*M+M/s+M/(4*s^3) := by gcongr
           _ ≤ 3*M/s^3 := by
             field_simp [hs.ne']
             nlinarith [mul_le_mul_of_nonneg_right hs2 hM.le,mul_le_mul_of_nonneg_right hs4 hM.le]

end W4Decay
