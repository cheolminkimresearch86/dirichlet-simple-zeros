module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Polynomial FourierTransform
open scoped Polynomial FourierTransform Real

namespace W8GaussianFourier

def envelope (p : ℚ[X]) (x : ℝ) : ℝ :=
  aeval (2 * π * x ^ 2) p * Real.exp (-π * x ^ 2)

def wave (p : ℚ[X]) (x : ℝ) : ℂ := envelope p x

def Pair (p q : ℚ[X]) : Prop := 𝓕 (wave p) = wave q

theorem moment_integrable (p : ℚ[X]) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * envelope p x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    ext x
    simp only [envelope, map_add, Pi.add_apply]
    ring
  | monomial k a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (s := ((n + 2*k : ℕ) : ℝ)) (by exact_mod_cast (show (-1 : ℤ) < ((n + 2*k : ℕ):ℤ) by omega))
    simp only [Real.rpow_natCast] at h
    convert h.const_mul ((a : ℝ) * (2 * π) ^ k) using 1
    ext x
    simp only [envelope, aeval_monomial, add_comm n, pow_add,
      mul_pow, pow_mul]
    change x ^ n * (((a : ℝ) * _) * _) = _
    ring

theorem wave_integrable (p : ℚ[X]) : Integrable (wave p) := by
  change Integrable (fun x => ((envelope p x : ℝ) : ℂ))
  simpa using (moment_integrable p 0).ofReal (𝕜 := ℂ)

def D (p : ℚ[X]) : ℚ[X] := 2 * derivative p - p
def B (p : ℚ[X]) : ℚ[X] := -D p - X * D (D p)

theorem hasDeriv_envelope (p : ℚ[X]) (x : ℝ) :
    HasDerivAt (envelope p) ((2 * π * x) * envelope (D p) x) x := by
  have hs : HasDerivAt (fun y : ℝ => 2 * π * y ^ 2) (2*π*(2*x)) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (2*π) using 1 <;> simp <;> ring
  have ht : HasDerivAt (fun y : ℝ => -π * y ^ 2) (-π*(2*x)) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (-π) using 1 <;> simp <;> ring
  convert ((p.hasDerivAt_aeval _).comp x hs).mul ht.exp using 1
  · rfl
  · have e2 : (aeval (2*π*x^2)) (2:ℚ[X]) = 2 := by exact map_ofNat _ 2
    simp only [envelope, D, map_sub, map_mul, e2, Function.comp_apply]
    ring

theorem second_envelope (p : ℚ[X]) :
    iteratedDeriv 2 (wave p) = fun x => ((-2 * π : ℝ) : ℂ) * wave (B p) x := by
  have h₁ : deriv (wave p) = fun x => ((2*π*x * envelope (D p) x : ℝ) : ℂ) := by
    funext x
    exact (hasDeriv_envelope p x).ofReal_comp.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
  funext x
  have hlin : HasDerivAt (fun y : ℝ => 2*π*y) (2*π) x := by
    simpa using (hasDerivAt_id x).const_mul (2*π)
  have hv := ((hlin.mul (hasDeriv_envelope (D p) x)).ofReal_comp).deriv
  simp only [Pi.mul_apply] at hv
  rw [hv]
  simp only [wave, B, envelope, map_sub, map_neg, map_mul, aeval_X]
  push_cast
  ring

private theorem fourier_const (c : ℂ) (f : ℝ → ℂ) :
    𝓕 (fun x => c * f x) = fun x => c * 𝓕 f x := by
  funext w
  simp only [fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem Pair.mul_X {p q : ℚ[X]} (h : Pair p q) : Pair (X*p) (B q) := by
  have hf (n : ℕ) : Integrable (fun x : ℝ => x ^ n • wave p x) := by
    simpa [wave, Complex.real_smul, Complex.ofReal_mul] using
      (moment_integrable p n).ofReal (𝕜 := ℂ)
  have h2 := Real.iteratedDeriv_fourier (N := 2) (n := 2) (fun n _ => hf n) le_rfl
  rw [show 𝓕 (wave p) = wave q from h, second_envelope] at h2
  have harg : (fun x : ℝ => (-2 * (π : ℂ) * I * x) ^ 2 • wave p x) =
      fun x => ((-2 * π : ℝ) : ℂ) * wave (X*p) x := by
    funext x
    simp only [wave, envelope, smul_eq_mul, map_mul, aeval_X]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [harg, fourier_const] at h2
  funext x
  exact mul_left_cancel₀ (by exact_mod_cast (show (-2*π:ℝ) ≠ 0 by positivity))
    (congrFun h2.symm x)

theorem Pair.one : Pair 1 1 := by
  have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
  have e : wave 1 = fun x : ℝ => cexp (-(↑π * (x:ℂ)^2)) := by
    funext x
    simp [wave, envelope, Complex.ofReal_exp]
  simpa [Pair,e] using h

theorem Pair.scale {p q : ℚ[X]} (hp : Pair p q) (a : ℚ) : Pair (C a*p) (C a*q) := by
  have h (s : ℚ[X]) : wave (C a*s) = fun x => (a : ℂ)*wave s x := by
    funext x
    simp [wave,envelope, mul_assoc]
  unfold Pair at *
  rw [h, fourier_const, hp, h]

theorem Pair.add {p q r s : ℚ[X]} (hp : Pair p q) (hr : Pair r s) :
    Pair (p+r) (q+s) := by
  have h (a b : ℚ[X]) : wave (a+b) = (wave a)+(wave b) := by
    funext x
    simp [wave,envelope,add_mul]
  unfold Pair at *
  rw [h, h]
  ext x
  simp only [fourier_real_eq_integral_exp_smul, smul_eq_mul, Pi.add_apply, mul_add]
  rw [integral_add]
  · have hh := congrArg₂ (·+·) (congrFun hp x) (congrFun hr x)
    simpa only [fourier_real_eq_integral_exp_smul, smul_eq_mul] using hh
  all_goals
    apply Integrable.bdd_mul (c := 1) (wave_integrable _)
    · fun_prop
    · filter_upwards with y
      simp [Complex.norm_exp]

end W8GaussianFourier
