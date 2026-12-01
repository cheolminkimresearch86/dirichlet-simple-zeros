module

public import SelectedAnalysis.W2ExplicitCosts
public import SelectedAnalysis.W2MomentsMainTerm
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open scoped Topology ComplexConjugate
open Filter Real MeasureTheory
namespace W2FourierActual
open W2Calls W2Moments

def transform (K : ℝ → ℝ) := FourierTransform.fourier (fun x : ℝ => (K x : ℂ))

theorem real_of_even (K : ℝ → ℝ) (h : Function.Even K) (u : ℝ) :
    (fourierWeight K u : ℂ) = transform K u := by
  apply Complex.conj_eq_iff_re.mp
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

theorem smooth_transform (K : SchwartzMap ℝ ℝ) : ContDiff ℝ 1 (fourierWeight K) := by
  have h : ContDiff ℝ (1 : ℕ∞) (transform K) :=
    Real.contDiff_fourier (fun n _ => by simpa using K.integrable_pow_mul volume n)
  exact Complex.reCLM.contDiff.comp h

theorem compact_weight {K : ℝ → ℝ} {a : ℝ} (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) :
    HasCompactSupport (fourierWeight K) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
  apply Set.Subset.trans _ (hs.trans Set.Ioo_subset_Icc_self)
  apply closure_mono
  intro x hx
  change (transform K x).re ≠ 0 at hx
  change transform K x ≠ 0
  intro hz; exact hx (by simp [hz])

theorem explicit_fourier_mean {q : ℕ} (χ : DirichletCharacter ℂ q) (K : SchwartzMap ℝ ℝ)
    {a : ℝ} (ha : 0<a) (h1 : a<1) (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) :
    Tendsto (fun T : ℝ => meanSquare
      (W2Coeff.explicitErrorVec χ (fourierWeight K) T (W2Scales.Z T) ⌊T^a⌋₊) T T)
      atTop (𝓝 0) :=
  W2ExplicitCosts.mean_vanish χ _ (smooth_transform K) (compact_weight hs) ha h1

theorem A2_one_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : SchwartzMap ℝ ℝ)
    (hev : Function.Even (K : ℝ → ℝ)) {a : ℝ} (ha : 0<a) (h1 : a<1)
    (hs : tsupport (transform K) ⊆ Set.Ioo (-a) a) :
    Tendsto (fun T : ℝ => heightAvg T (fun v => heightD χ (fourierWeight K) a T v ^ 2)) atTop
      (𝓝 (transform K 0 ^ 2 + 2*((∫ u in (0:ℝ)..a, u*‖transform K u‖^2:ℝ):ℂ))) := by
  have h := A2_one_normalized χ (fourierWeight K) (smooth_transform K) (compact_weight hs) ha h1
  simpa only [←real_of_even K hev,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

theorem A3_one_fourier {q : ℕ} (χ : DirichletCharacter ℂ q) (K : SchwartzMap ℝ ℝ)
    (hev : Function.Even (K : ℝ → ℝ)) {a : ℝ} (h1 : a<1) :
    Tendsto (fun T : ℝ => heightAvg T (heightD χ (fourierWeight K) a T)) atTop
      (𝓝 (transform K 0)) := by
  rw [←real_of_even K hev]
  exact A3_one_normalized χ h1 (smooth_transform K).continuous.continuousOn
end W2FourierActual
