module

public import SelectedAnalysis.W3EndMajorant
public import SelectedAnalysis.W2Boundary
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter FourierTransform
open scoped Topology Convolution
namespace W4Four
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
  exact W2FourierActual.real_of_even f hf x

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

theorem inv_bump_bound {ν : ℝ} (hν : 0<ν) (x : ℝ) : |invR (ψ hν) x| ≤ 1 := by
  rw [← Real.norm_eq_abs,invR]
  apply (Complex.abs_re_le_norm _).trans
  rw [Real.fourierInv_eq_fourier_neg]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  have hn (x : ℝ) : 0 ≤ ψ hν x := (bump hν).nonneg_normed x
  simpa [liftR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)] using
    (ψ_mass hν).le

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

end W4Four
