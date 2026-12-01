module

public import SelectedAnalysis.W4Cosine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter W2CosineCost
open scoped Topology FourierTransform ContDiff
namespace W4Cos

def freq (a : ℝ) := k/a
def amp (a : ℝ) := coeff/a
/-- Smooth factor in the positive-half convolution; no absolute value inside this factor. -/
def profile (a u : ℝ) := (amp a)^2/2 * (cos (freq a*u) + sinc (freq a*(a-u)))

theorem k_pos : 0 < k := sqrt_pos.mpr (by norm_num)
theorem k_lt : k < π / 2 := by
  have h := Real.sin_lt (show 0<π/4 by positivity)
  rw [Real.sin_pi_div_four] at h
  unfold k; linarith
theorem amp_pos {a : ℝ} (ha : 0<a) : 0<amp a := by
  unfold amp coeff
  exact div_pos (div_pos k_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (half_pos k_pos) (by linarith [k_lt,Real.pi_pos])))) ha
theorem freq_pos {a : ℝ} (ha : 0<a) : 0<freq a := div_pos k_pos ha
theorem scaled_eq (a x : ℝ) : scaled a x = amp a * cos (freq a*x) := by
  unfold scaled f amp freq; ring_nf

theorem profile_smooth (a : ℝ) : ContDiff ℝ ∞ (profile a) := by
  have hs : ContDiff ℝ ∞ sinc := by
    rw [sinc_eq_dslope]
    exact contDiff_iff_contDiffAt.mpr (fun x => ((Real.analyticAt_sin (x := x)).dslope 0).contDiffAt)
  unfold profile
  fun_prop

theorem profile_pos {a u : ℝ} (ha : 0<a) (hu : u ∈ Icc 0 a) : 0 < profile a u := by
  have hf := freq_pos ha
  have hfa : freq a * a = k := div_mul_cancel₀ k ha.ne'
  have h1 := mul_le_mul_of_nonneg_left hu.2 hf.le
  have h2 := mul_nonneg hf.le hu.1
  have h3 := mul_nonneg hf.le (sub_nonneg.mpr hu.2)
  have h4 := mul_le_mul_of_nonneg_left (show a-u ≤ a by linarith [hu.1]) hf.le
  rw [profile]
  exact mul_pos (by positivity [amp_pos ha]) (add_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [k_lt]⟩)
    (sinc_pos (by rw [abs_of_nonneg h3]; linarith [k_lt,pi_pos])))

theorem Q_outside {a u : ℝ} (hu : a < |u|) : Q a u = 0 := by
  unfold Q
  convert integral_zero ℝ ℝ using 1
  congr 1
  funext x
  by_cases hx : x ∈ Icc (-a/2) (a/2)
  · have hux : u-x ∉ Icc (-a/2) (a/2) := by
      intro h
      exact (not_le.mpr hu) (abs_le.mpr ⟨by linarith [hx.1,h.1],by linarith [hx.2,h.2]⟩)
    simp [density,hux]
  · simp [density,hx]

private theorem on_right {a u : ℝ} (hu : u ∈ Icc 0 a) :
    Q a u = ∫ x in (u-a/2)..(a/2), scaled a x * scaled a (u-x) := by
  rw [Q,intervalIntegral.integral_of_le (by linarith [hu.2] : u-a/2≤a/2),
    ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
  congr 1; funext x
  by_cases hx : x ∈ Icc (u-a/2) (a/2)
  · have h1 : x ∈ Icc (-a/2) (a/2) := ⟨by linarith [hx.1,hu.1],hx.2⟩
    have h2 : u-x ∈ Icc (-a/2) (a/2) := ⟨by linarith [hx.2,hu.1],by linarith [hx.1]⟩
    simp only [density,indicator_of_mem h1,indicator_of_mem h2,indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    by_cases h1 : x ∈ Icc (-a/2) (a/2)
    · have h2 : u-x ∉ Icc (-a/2) (a/2) := by
        intro hy; exact hx ⟨by linarith [hy.2],h1.2⟩
      simp [density,h2]
    · simp [density,h1]

private def prim (a u x : ℝ) :=
  (amp a)^2/2 * (x*cos (freq a*u) + sin (freq a*(2*x-u))/(2*freq a))
private theorem deriv_prim {a : ℝ} (ha : 0<a) (u x : ℝ) :
    HasDerivAt (prim a u) (scaled a x * scaled a (u-x)) x := by
  have hd := (((hasDerivAt_id x).const_mul 2).sub_const u).const_mul (freq a)
  have hp := (((hasDerivAt_id x).mul_const (cos (freq a*u))).add
    (hd.sin.div_const (2*freq a))).const_mul ((amp a)^2/2)
  convert hp using 1
  · rfl
  · simp only [id_eq,mul_one,one_mul,scaled_eq]
    have hh := Real.cos_add (freq a*x) (freq a*(u-x))
    have hg := Real.cos_sub (freq a*x) (freq a*(u-x))
    rw [show freq a*x + freq a*(u-x) = freq a*u by ring] at hh
    rw [show freq a*x - freq a*(u-x) = freq a*(2*x-u) by ring] at hg
    field_simp [(freq_pos ha).ne']
    rw [mul_comm 2 x] at hg
    linear_combination ((amp a)^2)*(-hh-hg)

theorem Q_right {a u : ℝ} (ha : 0<a) (hu : u ∈ Icc 0 a) :
    Q a u = (a-u)*profile a u := by
  rw [on_right hu, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_prim ha u x)
    (by apply Continuous.intervalIntegrable; exact (scaled_cont a).mul ((scaled_cont a).comp (continuous_const.sub continuous_id)))]
  unfold prim profile
  rw [show 2*(a/2)-u=a-u by ring,show 2*(u-a/2)-u= -(a-u) by ring,mul_neg,sin_neg]
  by_cases he : a=u
  · subst u; simp; ring
  · rw [sinc_of_ne_zero (mul_ne_zero (freq_pos ha).ne' (sub_ne_zero.mpr he))]
    field_simp [(freq_pos ha).ne',sub_ne_zero.mpr he]
    ring
theorem Q_all {a : ℝ} (ha : 0<a) (u : ℝ) :
    Q a u = max (a-|u|) 0 * profile a |u| := by
  by_cases h : |u| ≤ a
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have e : Q a u = Q a |u| := by
      rcases le_total 0 u with hu|hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, Q_even a u]
    rw [e,Q_right ha ⟨abs_nonneg _,h⟩]
  · rw [Q_outside (lt_of_not_ge h),max_eq_right (by linarith),zero_mul]
theorem Q_nonneg {a : ℝ} (ha : 0<a) (u : ℝ) : 0≤Q a u := by
  by_cases h : |u| ≤ a
  · rw [Q_all ha]
    exact mul_nonneg (le_max_right _ _) (profile_pos ha ⟨abs_nonneg _,h⟩).le
  · rw [Q_outside (lt_of_not_ge h)]
theorem Q_pos {a u : ℝ} (ha : 0<a) (h : |u|<a) : 0<Q a u := by
  rw [Q_all ha,max_eq_left (sub_nonneg.mpr h.le)]
  exact mul_pos (sub_pos.mpr h) (profile_pos ha ⟨abs_nonneg _,h.le⟩)
theorem Q_cont {a : ℝ} (ha : 0<a) : Continuous (Q a) := by
  simp_rw [funext (Q_all ha)]
  exact ((continuous_const.sub continuous_abs).max continuous_const).mul
    ((profile_smooth a).continuous.comp continuous_abs)
theorem g_cont {a : ℝ} (ha : 0<a) : Continuous (g a) := continuous_sqrt.comp (Q_cont ha)
theorem g_even (a : ℝ) : Function.Even (g a) := fun u => congrArg sqrt (Q_even a u)
theorem g_outside {a u : ℝ} (h : a < |u|) : g a u = 0 := by simp [g,Q_outside h]
theorem g_support (a : ℝ) : tsupport (g a) ⊆ Icc (-a) a := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun h => hx (g_outside h)))
theorem g_compact (a : ℝ) : HasCompactSupport (g a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (g_support a)
theorem g_int {a : ℝ} (ha : 0<a) : Integrable (g a) :=
  (g_cont ha).integrable_of_hasCompactSupport (g_compact a)
theorem g_memLp {a : ℝ} (ha : 0<a) (p : ENNReal) : MemLp (g a) p volume :=
  (g_cont ha).memLp_of_hasCompactSupport (g_compact a)
end W4Cos
