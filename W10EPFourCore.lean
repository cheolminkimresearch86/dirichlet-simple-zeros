module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Self-contained Fourier-only portion of the Work 2/4/8 construction.
The ordinary Fourier integral, inverse real part, convolution, division and dilation
agree definitionally with the corresponding parent functions. Keeping the analytic
proofs independent of zero counts makes the transfer available without GRH. -/
noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Topology Convolution ComplexConjugate SchwartzMap
namespace W10EPFour

def transform (K : ℝ → ℝ) := FourierTransform.fourier (fun x : ℝ => (K x : ℂ))

theorem real_of_even (K : ℝ → ℝ) (h : Function.Even K) (u : ℝ) :
    (((transform K u).re : ℝ) : ℂ) = transform K u := by
  apply Complex.conj_eq_iff_re.mp
  unfold transform
  rw [Real.fourier_real_eq_integral_exp_smul, ←integral_conj]
  let f := fun v : ℝ => Complex.exp (↑(-2*π*v*u)*Complex.I) * (K v : ℂ)
  change (∫ v : ℝ, conj (f v)) = ∫ v : ℝ, f v
  rw [←integral_neg_eq_self f volume]
  apply integral_congr_ae
  filter_upwards with v
  simp only [f,map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I,h v]
  congr 2
  push_cast
  ring


def liftR (f : ℝ → ℝ) (x : ℝ) : ℂ := f x
def invR (f : ℝ → ℝ) (x : ℝ) := (𝓕⁻ (liftR f) x).re
def convR (f g : ℝ → ℝ) := f ⋆[ContinuousLinearMap.mul ℝ ℝ] g

theorem even_inv_eq (f : ℝ → ℝ) (hf : Function.Even f) : 𝓕⁻ (liftR f) = 𝓕 (liftR f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  congr 1
  funext x
  exact congrArg Complex.ofReal (hf x)

theorem lift_inv (f : ℝ → ℝ) (hf : Function.Even f) : liftR (invR f) = 𝓕⁻ (liftR f) := by
  funext x
  simp only [liftR,invR,even_inv_eq f hf]
  exact real_of_even f hf x

theorem even_inv (f : ℝ → ℝ) (hf : Function.Even f) : Function.Even (invR f) := by
  intro x
  rw [invR, invR,Real.fourierInv_eq_fourier_neg, neg_neg,even_inv_eq f hf]

theorem lift_conv (f g : ℝ → ℝ) :
    liftR (convR f g) = (liftR f ⋆[ContinuousLinearMap.mul ℂ ℂ] liftR g) := by
  funext x
  change ((∫ t, f t * g (x-t) : ℝ) : ℂ) = ∫ t, (f t : ℂ) * (g (x-t) : ℂ)
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]

theorem conv_even (f g : ℝ → ℝ) (hf : Function.Even f) (hg : Function.Even g) :
    Function.Even (convR f g) := by
  intro x
  change (∫ t : ℝ, f t*g (-x-t)) = ∫ t, f t*g (x-t)
  rw [← integral_neg_eq_self (fun t : ℝ => f t*g (-x-t)) volume]
  apply integral_congr_ae
  filter_upwards with t
  rw [hf t,show -x - -t = -(x-t) by ring,hg]

theorem inv_conv (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (ef : Function.Even f) (eg : Function.Even g) (x : ℝ) :
    invR (convR f g) x = invR f x * invR g x := by
  change (𝓕⁻ (liftR (convR f g)) x).re = _
  rw [lift_conv,Real.fourierInv_eq_fourier_neg,Real.fourier_mul_convolution_eq (f₁ := liftR f) (f₂ := liftR g) hf.ofReal hg.ofReal,
    ←Real.fourierInv_eq_fourier_neg,←Real.fourierInv_eq_fourier_neg, ←lift_inv f ef, ←lift_inv g eg]
  simp [liftR]

theorem continuous_inv (f : ℝ → ℝ) (hf : Integrable f) : Continuous (invR f) := by
  have h : Integrable (liftR f) := hf.ofReal
  have he := memLp_one_iff_integrable.mpr h
  have hc := (Real.Lp.fourierTransformInv he.toLp).continuous
  rw [Real.Lp.fourierTransformInv_toLp he] at hc
  exact Complex.continuous_re.comp hc


/-- The normalised frequency bump with Fourier radius exactly ν. -/
def bump {ν : ℝ} (hν : 0<ν) : ContDiffBump (0 : ℝ) := ⟨ν/2,ν,by positivity,by linarith⟩
def ψ {ν : ℝ} (hν : 0<ν) := (bump hν).normed (volume : Measure ℝ)
theorem ψ_even {ν : ℝ} (hν : 0<ν) : Function.Even (ψ hν) := (bump hν).normed_neg
theorem ψ_mass {ν : ℝ} (hν : 0<ν) : (∫ x, ψ hν x) = 1 := (bump hν).integral_normed


/-- Smooth compact frequency convolution is a Schwartz function after inverse transform. -/
def spectrum (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g) {ν : ℝ} (hν : 0 < ν) :
    SchwartzMap ℝ ℝ :=
  (((bump hν).hasCompactSupport_normed (μ:=volume)).convolution (ContinuousLinearMap.mul ℝ ℝ) hs).toSchwartzMap
    (((bump hν).hasCompactSupport_normed (μ:=volume)).contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) (bump hν).contDiff_normed hg.locallyIntegrable)

def smoothK (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g) {ν : ℝ} (hν : 0 < ν) :
    SchwartzMap ℝ ℝ :=
  (𝓕⁻ ((spectrum g hg hs hν).postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM

theorem smoothK_eq (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g)
    (eg : Function.Even g) {ν : ℝ} (hν : 0<ν) (x : ℝ) :
    smoothK g hg hs hν x = invR (ψ hν) x * invR g x := by
  change ((𝓕⁻ ((spectrum g hg hs hν).postcompCLM Complex.ofRealCLM)) x).re = _
  rw [SchwartzMap.fourierInv_coe]
  change invR (convR (ψ hν) g) x = _
  exact inv_conv _ _ (bump hν).integrable_normed hg (ψ_even hν) eg x

theorem smoothK_even (g : ℝ → ℝ) (hg : Integrable g) (hs : HasCompactSupport g)
    (eg : Function.Even g) {ν : ℝ} (hν : 0<ν) : Function.Even (smoothK g hg hs hν : ℝ → ℝ) := by
  intro x
  rw [smoothK_eq _ _ _ eg, smoothK_eq _ _ _ eg, even_inv _ (ψ_even hν), even_inv _ eg]


/-- The real Schwartz inverse of an even real frequency profile. -/
def inverse (g : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  (𝓕⁻ (g.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM

theorem inverse_eq (g : SchwartzMap ℝ ℝ) : (inverse g : ℝ → ℝ) = invR g := by
  funext x
  change ((𝓕⁻ (g.postcompCLM Complex.ofRealCLM)) x).re = _
  rw [SchwartzMap.fourierInv_coe]
  rfl

theorem inverse_even (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ)) :
    Function.Even (inverse g : ℝ → ℝ) := by
  rw [inverse_eq]
  exact even_inv g he

theorem transform_inverse (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ)) :
    transform (inverse g) = liftR g := by
  let S := g.postcompCLM Complex.ofRealCLM
  have eq : liftR (inverse g) = ((𝓕⁻ S : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [inverse_eq,SchwartzMap.fourierInv_coe S]
    exact lift_inv _ he
  change 𝓕 (liftR (inverse g)) = _
  rw [eq, ←SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl


def dilate (w : ℝ → ℝ) (a u : ℝ) : ℝ := w (u/a)/a

theorem inv_dilate (w : ℝ → ℝ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    invR (dilate w a) x = invR w (a*x) := by
  unfold invR
  apply congrArg Complex.re
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let f := fun v : ℝ => Complex.exp (↑(-2*Real.pi*v* (-(a*x))) * Complex.I) *
    (w v : ℂ)
  calc
    _ = ∫ v : ℝ, (a:ℝ)⁻¹ • f (v/a) := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [f, dilate, liftR, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_inv]
      rw [show -2*Real.pi*(v/a)* (-(a*x)) = -2*Real.pi*v*(-x) by field_simp]
      ring
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_div, abs_of_pos ha, smul_smul,
        inv_mul_cancel₀ ha.ne', one_smul]
      rfl


theorem inv_div (w : ℝ → ℝ) (c x : ℝ) :
    invR (fun u => w u / c) x = invR w x / c := by
  unfold invR
  rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [liftR,smul_eq_mul,Complex.ofReal_div]
  rw [show (fun v : ℝ => Complex.exp (↑(-2 * π * v * -x) * Complex.I) * (↑(w v) / (c:ℂ))) =
    (fun v : ℝ => c⁻¹ • (Complex.exp (↑(-2 * π * v * -x) * Complex.I) * ↑(w v))) by
      funext v; simp [Complex.real_smul]; ring,integral_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,div_eq_mul_inv,mul_comm]


theorem hat_zero (f : ℝ → ℝ) : (transform f 0).re = ∫ x, f x := by
  unfold transform
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp [integral_complex_ofReal]

end W10EPFour
