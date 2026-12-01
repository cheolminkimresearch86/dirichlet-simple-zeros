module

public import SelectedAnalysis.W2ComponentCount
public import SelectedAnalysis.W2Fourth
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

noncomputable section
open MeasureTheory Real Set FourierTransform
open scoped SchwartzMap Convolution Pointwise
namespace W3EndMajorant
open W2FourierActual W2Calls W2ComponentCount SelectedEnergy.Analytic

/-- Fix a narrower smooth frequency bump within the source's admissible
band b/2=1/8. Its convolution stays strictly inside (-1/4,1/4). -/
def bump : ContDiffBump (0 : ℝ) := ⟨1/32,1/16,by norm_num,by norm_num⟩
def g : SchwartzMap ℝ ℝ := (bump.hasCompactSupport_normed (μ:=volume)).toSchwartzMap bump.contDiff_normed
def G : SchwartzMap ℝ ℂ := g.postcompCLM Complex.ofRealCLM

theorem mass : (∫ x:ℝ, g x) = 1 := bump.integral_normed
theorem even_g : Function.Even (g : ℝ → ℝ) := bump.normed_neg
theorem g_nonneg (x : ℝ) : 0 ≤ g x := bump.nonneg_normed x

private def phase (x u : ℝ) := -2*π*x*u

/-- Real part of the actual project Fourier convention, including its 2π. -/
theorem weight_cos (u : ℝ) :
    fourierWeight g u = ∫ x : ℝ, Real.cos (-2*π*x*u) * g x := by
  change fourierWeight g u = ∫ x : ℝ, Real.cos (phase x u) * g x
  let f := fun x : ℝ => Complex.exp ((phase x u : ℂ)*Complex.I) * (g x : ℂ)
  have hi : Integrable f := by
    apply (g.integrable.norm.mono' (by dsimp [f, phase]; fun_prop) ?_)
    filter_upwards with x
    simp [f,Complex.norm_exp,Complex.norm_real]
  unfold fourierWeight
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, f x).re = _
  change RCLike.re (∫ x : ℝ, f x) = _
  rw [←integral_re hi]
  apply integral_congr_ae
  filter_upwards with x
  change (Complex.exp ((phase x u : ℂ)*Complex.I) * (g x : ℂ)).re = _
  simp [Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re]

theorem even_weight : Function.Even (fourierWeight g) := by
  intro u
  simp only [weight_cos, phase, mul_neg, Real.cos_neg]

theorem weight_ge_half {u : ℝ} (hu : |u| ≤ 1/2) : 1/2 ≤ fourierWeight g u := by
  rw [weight_cos]
  change 1/2 ≤ ∫ x : ℝ, Real.cos (phase x u) * g x
  have ci : Integrable (fun x => Real.cos (phase x u)*g x) := by
    apply g.integrable.norm.mono' (by dsimp [phase]; fun_prop) ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right
      (Real.abs_cos_le_one (phase x u)) (abs_nonneg (g x))
  have h := integral_mono (g.integrable.const_mul (1/2:ℝ)) ci (fun x => by
    by_cases h : g x = 0
    · simp [h]
    have hm : x ∈ Function.support (bump.normed volume) := h
    rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
    change |x| < 1/16 at hm
    have hab : |phase x u| ≤ π/3 := by
      have hs := mul_le_mul hm.le hu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)
      dsimp [phase]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      rw [show |(-2:ℝ)|=2 by norm_num, mul_assoc (2*π)]
      nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*π),Real.pi_pos]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (phase x u))
      (show π/3 ≤ π by linarith [Real.pi_pos]) hab
    rw [Real.cos_abs,Real.cos_pi_div_three] at hc
    exact mul_le_mul_of_nonneg_right hc (g_nonneg x))
  simpa [integral_const_mul,mass] using h

def spectrum : SchwartzMap ℝ ℂ :=
  (4 : ℂ) • SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G G

def H : SchwartzMap ℝ ℝ := (𝓕⁻ spectrum).postcompCLM Complex.reCLM

theorem inv_spectrum (u : ℝ) :
    (𝓕⁻ spectrum) u = (4 : ℂ)*(fourierWeight g (-u) : ℂ)^2 := by
  change (𝓕 spectrum) (-u) = _
  rw [spectrum, fourier_smul, SchwartzMap.fourier_convolution]
  simp only [smul_apply, SchwartzMap.pairing_apply_apply, smul_eq_mul,
    ContinuousLinearMap.mul_apply',pow_two]
  change 4*(transform g (-u)*transform g (-u)) = _
  rw [← W2FourierActual.real_of_even g even_g]

theorem H_eq (u : ℝ) : H u = 4*fourierWeight g u^2 := by
  change ((𝓕⁻ spectrum) u).re = _
  rw [inv_spectrum,even_weight u]
  norm_cast

theorem H_even : Function.Even (H : ℝ → ℝ) := fun u => by rw [H_eq,H_eq,even_weight]
theorem H_nonneg (u : ℝ) : 0 ≤ H u := by rw [H_eq]; positivity
theorem H_majorizes {u : ℝ} (hu : |u| ≤ 1/2) : 1 ≤ H u := by
  rw [H_eq]
  have hh := weight_ge_half hu
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ fourierWeight g u+1/2 by linarith)]

theorem H_transform : transform H = (spectrum : ℝ → ℂ) := by
  have e : (fun x : ℝ => (H x : ℂ)) = ((𝓕⁻ spectrum : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    funext x
    rw [H_eq,inv_spectrum,even_weight]
    push_cast
    rfl
  unfold transform
  rw [e,←SchwartzMap.fourier_coe, fourier_fourierInv_eq]

theorem H_band : tsupport (transform H) ⊆ Ioo (-(1/4):ℝ) (1/4) := by
  rw [H_transform]
  have small : Function.support (spectrum : ℝ → ℂ) ⊆ Icc (-(1/8):ℝ) (1/8) := by
    intro x hx
    have hn : (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) G G) x ≠ 0 := by
      intro hh; apply hx; simp [spectrum,hh]
    rw [SchwartzMap.convolution_apply] at hn
    have hs := MeasureTheory.support_convolution_subset (L := ContinuousLinearMap.mul ℂ ℂ)
      (f := (G : ℝ → ℂ)) (g := (G : ℝ → ℂ)) (μ := volume) hn
    obtain ⟨y,hy,z,hz,rfl⟩ := hs
    have bnd {v : ℝ} (hv : v ∈ Function.support (G : ℝ → ℂ)) : |v| < 1/16 := by
      have h : g v ≠ 0 := by intro h; apply hv; change (g v : ℂ) = 0; simp [h]
      have hm : v ∈ Function.support (bump.normed volume) := h
      rw [bump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hm
      exact hm
    rcases abs_lt.mp (bnd hy) with ⟨hy₁,hy₂⟩
    rcases abs_lt.mp (bnd hz) with ⟨hz₁,hz₂⟩
    constructor <;> linarith
  have closed : tsupport (spectrum : ℝ → ℂ) ⊆ Icc (-(1/8):ℝ) (1/8) := closure_minimal small isClosed_Icc
  intro x hx
  rcases closed hx with ⟨hl,hr⟩
  exact ⟨by linarith,by linarith⟩

/-- The indicator kernel gives the multiplicity-weighted local count in the
exact dyadic zero array used by V3. -/
def cell (u : ℝ) : ℝ := if |u| ≤ 1/2 then 1 else 0

theorem actual_count_majorized {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T v : ℝ) :
    actualD d j cell T v ≤ actualD d j H T v := by
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold cell
  split_ifs with h
  · exact H_majorizes h
  · exact H_nonneg _

theorem narrow_prime_fourth {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ᶠ T : ℝ in Filter.atTop,
      (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1),
        ‖W2ProductMean.sparse (W2Fourth.primeSet ⌊T^(1/4:ℝ)⌋₊)
          (W2Coeff.longAt χ (fourierWeight H) T 0) t‖^4) ≤
        16 * (∫ t : ℝ, |H t|)^4 :=
  W2Fourth.envelope_fourth_bounded χ H

end W3EndMajorant
