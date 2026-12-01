module

public import SelectedAnalysis.W2MomentsMainTerm
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W2Moments
open scoped Topology ENNReal
namespace W2Window

/-- Normalized Lebesgue measure on the height interval. The value on a
nonpositive length is a point mass, irrelevant to every limit at infinity. -/
def window (u : ℝ) : Measure ℝ :=
  if 0 < u then (ENNReal.ofReal u)⁻¹ • volume.restrict (Ioc u (u+u))
  else Measure.dirac 0

instance window_prob (u : ℝ) : IsProbabilityMeasure (window u) := by
  by_cases h : 0 < u
  · constructor
    simp [window,h,Measure.restrict_apply,Real.volume_Ioc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top]
  · simp [window,h]; infer_instance

def mu (T : ℝ) : Measure ℝ := window (W2Coeff.cT T*T)

instance mu_prob (T : ℝ) : IsProbabilityMeasure (mu T) := window_prob _

theorem avg_eq_integral {u : ℝ} (hu : 0 < u) (f : ℝ → ℂ) :
    avg u u f = ∫ x, f x ∂window u := by
  rw [window,if_pos hu,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hu.le,
    avg,intervalIntegral.integral_of_le (by linarith : u≤u+u),Complex.real_smul,Complex.ofReal_inv]

private theorem height_pos {T : ℝ} (h : 1<T) : 0<W2Coeff.cT T*T := by
  exact mul_pos (div_pos (Real.log_pos h) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)

theorem heightAvg_eq_integral {T : ℝ} (h : 1 < T) (f : ℝ → ℂ) :
    heightAvg T f = ∫ x, f x ∂mu T := avg_eq_integral (height_pos h) f

theorem heightAvg_real_eq_integral {T : ℝ} (h : 1 < T) (f : ℝ → ℝ) :
    heightAvg T (fun x => (f x : ℂ)) = (∫ x, f x ∂mu T : ℝ) := by
  rw [heightAvg_eq_integral h, integral_complex_ofReal]

theorem continuous_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Continuous f) (u : ℝ) : Integrable f (window u) := by
  by_cases h : 0<u
  · rw [window,if_pos h]
    exact (hf.integrableOn_Ioc).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h).ne')
  · simp only [window,if_neg h]
    exact integrable_dirac (a := (0:ℝ)) (f := f) (by simp)

def D {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T v : ℝ) : ℝ :=
  (heightD χ K a T v).re

theorem coe_D {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T v : ℝ) :
    (D χ K a T v : ℂ) = heightD χ K a T v := by
  apply Complex.ext <;> simp [D,heightD,Dpoly,Complex.star_def]

theorem continuous_D {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T : ℝ) :
    Continuous (D χ K a T) := by
  let b := longCoeff χ K a T
  have h := ((dp_cont b).comp (continuous_id.div_const (W2Coeff.cT T)))
  exact Complex.continuous_re.comp ((continuous_const.sub h).sub h.star)

def energy (K : ℝ → ℝ) (a : ℝ) : ℝ := (K 0)^2+2*(∫ u in (0:ℝ)..a, u*K u^2)

theorem square_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ} (ha0 : 0<a) (ha : a<1) :
    Tendsto (fun T => ∫ v, (D χ K a T v)^2 ∂mu T) atTop (𝓝 (energy K a)) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (A2_one_normalized χ K hk hc ha0 ha)
  change Tendsto (fun T => (heightAvg T (fun v => heightD χ K a T v^2)).re) _ _ at ht
  have hE : (((K 0 : ℂ)^2 + 2*((∫ u in (0:ℝ)..a,u*K u^2:ℝ):ℂ))).re = energy K a := by
    unfold energy; norm_cast
  rw [hE] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hi := heightAvg_real_eq_integral hT (fun x => D χ K a T x ^ 2)
  simp only [Complex.ofReal_pow,coe_D] at hi
  rw [hi,Complex.ofReal_re]

/-- The zero-energy case includes all height-dependent selectors. -/
theorem zero_energy_selectors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ} (ha0 : 0<a) (ha : a<1)
    (he : energy K a = 0) (A : ℝ → Set ℝ) :
    Tendsto (fun T => ∫ v in A T, (D χ K a T v)^2 ∂mu T) atTop (𝓝 0) := by
  have h := square_mass χ K hk hc ha0 ha
  rw [he] at h
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ h
  intro T
  apply setIntegral_le_integral (continuous_integrable ((continuous_D χ K a T).pow 2) _)
  exact Eventually.of_forall fun _ => sq_nonneg _

end W2Window
