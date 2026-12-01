module

public import SelectedAnalysis.W2Mean
public import SelectedAnalysis.W2ShortDerivative
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace W2Calls
open W2Coeff W2Mean

def loss (N : ℕ) (H : ℝ) := 4 * (N:ℝ) / H * (1 + Real.log N)

def meanSquare {N : ℕ} (a : Fin N → ℂ) (S H : ℝ) : ℝ :=
  H⁻¹ * ∫ t in S..S+H, ‖dp a t‖^2

theorem cross_self {N : ℕ} (a : Fin N → ℂ) (S H : ℝ) :
    crossMean a a S H = (meanSquare a S H : ℂ) := by
  unfold crossMean meanSquare
  push_cast
  simp only [Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq,
    intervalIntegral.integral_ofReal]

theorem diag_self {N : ℕ} (a : Fin N → ℂ) : diag a a = (∑ i, ‖a i‖^2 : ℝ) := by
  simp [diag,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem relative_square {N : ℕ} (a : Fin N → ℂ) (S H : ℝ) (hN : 0 < N) (hH : 0 < H) :
    |meanSquare a S H - ∑ i, ‖a i‖^2| ≤ loss N H * ∑ i, ‖a i‖^2 := by
  have b := elementary_log a a S H hN hH
  rw [cross_self, diag_self, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at b
  have hsq : size a * size a = ∑ i, ‖a i‖^2 := Real.mul_self_sqrt (by positivity)
  simpa only [loss,mul_assoc,hsq] using b

def fourierWeight (K : ℝ → ℝ) (u : ℝ) : ℝ := (FourierTransform.fourier (fun v : ℝ => (K v:ℂ)) u).re

/-- Opposite signs for P=1, with the V3 Fourier weights, actual characters and prime cutoffs. -/
theorem long_prime_mean {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (T a : ℝ)
    (hT : 1<T) (ha : 0 ≤ a) :
    let N := ⌊T^a⌋₊
    let b := longVec χ (fourierWeight K) T (Z T) N
    |meanSquare b T T - ∑ i, ‖b i‖^2| ≤ loss N T * ∑ i, ‖b i‖^2 := by
  exact relative_square _ _ _ (Nat.floor_pos.2 (Real.one_le_rpow hT.le ha)) (by linarith)

/-- In the count-envelope window the extension changes the integration length to T+2.
The Fourier coefficients and height cutoffs still use the original T. -/
theorem long_prime_extended {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ → ℝ)
    (T z : ℝ) (N : ℕ) (hN : 0<N) (hT : 1<T) :
    let b := longVec χ Khat T z N
    |meanSquare b (T-1) (T+2) - ∑ i, ‖b i‖^2| ≤ loss N (T+2) * ∑ i, ‖b i‖^2 :=
  relative_square _ _ _ hN (by linarith)

/-- A1 smoothed logarithm, prime-power remainder before normalization by sqrt W. -/
theorem log_prime_powers {q : ℕ} (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ)
    (hN : 0<N) (hT : 0<T) :
    let b := logPowerVec χ x N
    |meanSquare b T T - ∑ i, ‖b i‖^2| ≤ loss N T * ∑ i, ‖b i‖^2 :=
  relative_square _ _ _ hN hT

/-- Prime-power plus small-prime part of the explicit-formula polynomial. -/
theorem explicit_remainder {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (T z : ℝ) (N : ℕ) (hN : 0<N) (hT : 0<T) :
    let b := explicitErrorVec χ (fourierWeight K) T z N
    |meanSquare b T T - ∑ i, ‖b i‖^2| ≤ loss N T * ∑ i, ‖b i‖^2 :=
  relative_square _ _ _ hN hT

theorem dp_continuous {N : ℕ} (a : Fin N → ℂ) : Continuous (dp a) := by
  unfold dp
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (osc_continuous _)

/-- A6 in the normalized v-window. Differentiation, integral change of variables
and the factor relative to the shrinking diagonal are all explicit. -/
theorem normalized_derivative_mean {q : ℕ} (χ : DirichletCharacter ℂ q) (T x : ℝ)
    (N : ℕ) (hN : 0<N) (hT : 1<T) :
    ((cT T)*T)⁻¹ * (∫ v in (cT T)*T..(cT T)*(T+T), (deriv (shortU χ T x N) v)^2) ≤
      (1 + loss N T) * ∑ i, ‖derivVec χ T x N i‖^2 := by
  let b := derivVec χ T x N
  let f := fun v => (deriv (shortU χ T x N) v)^2
  have hc : 0 < cT T := div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)
  have ht : 0<T := by linarith
  have eqv (t : ℝ) : f (cT T*t) = (dp b t).re^2 := by
    dsimp [f,b]
    rw [short_derivative,mul_div_cancel_left₀ _ hc.ne']
  have cf : Continuous (fun t => f (cT T*t)) := by
    simp_rw [eqv]
    exact (Complex.continuous_re.comp (dp_continuous b)).pow 2
  have hI : (∫ t in T..T+T, f (cT T*t)) ≤ ∫ t in T..T+T, ‖dp b t‖^2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (cf.intervalIntegrable _ _)
      (((dp_continuous b).norm.pow 2).intervalIntegrable _ _)
    intro t _
    rw [eqv,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have subs := intervalIntegral.integral_comp_mul_left (a:=T) (b:=T+T) f hc.ne'
  change _ = (cT T)⁻¹ * _ at subs
  have hb := relative_square b T T hN ht
  have hu := (le_abs_self _).trans hb
  calc
    _ = T⁻¹ * ∫ t in T..T+T, f (cT T*t) := by rw [subs, mul_inv]; ring
    _ ≤ meanSquare b T T := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr ht.le)
    _ ≤ _ := by dsimp [b] at *; linarith

end W2Calls
