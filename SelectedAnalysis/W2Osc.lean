module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
noncomputable section

namespace W2Mean

def osc (u t : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I * (t : ℂ))

def oscMean (S H u : ℝ) : ℂ := (H : ℂ)⁻¹ * ∫ t in S..S+H, osc u t

theorem osc_continuous (u : ℝ) : Continuous (osc u) := by
  unfold osc
  fun_prop

@[simp] theorem osc_zero (t : ℝ) : osc 0 t = 1 := by simp [osc]

theorem osc_mul (u v t : ℝ) : osc u t * osc v t = osc (u+v) t := by
  unfold osc
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem osc_star (u t : ℝ) : star (osc u t) = osc (-u) t := by
  unfold osc
  simp [Complex.star_def, ← Complex.exp_conj, map_mul]

theorem norm_osc (u t : ℝ) : ‖osc u t‖ = 1 := by
  simp [osc,Complex.norm_exp, Complex.mul_re]

@[simp] theorem oscMean_zero (S H : ℝ) (hH : H ≠ 0) : oscMean S H 0 = 1 := by
  simp [oscMean, intervalIntegral.integral_const,Complex.real_smul,hH]

/-- Integral of one oscillating frequency, uniformly in the starting point. -/
theorem oscMean_bound (S H u : ℝ) (hH : 0 < H) (hu : u ≠ 0) :
    ‖oscMean S H u‖ ≤ 2 / (H * |u|) := by
  have h : (u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have h2 := norm_sub_le (osc u (S+H)) (osc u S)
  simp only [norm_osc] at h2
  unfold oscMean osc
  rw [integral_exp_mul_complex h, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hH, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  calc _ ≤ H⁻¹ * (2 / |u|) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH.le)
            apply div_le_div_of_nonneg_right _ (abs_nonneg _)
            simpa only [osc,one_add_one_eq_two] using h2
       _ = _ := by ring

/-- Index i corresponds to the positive integer i.val+1. -/
def freq {N : ℕ} (i : Fin N) : ℝ := Real.log ((i.val : ℝ) + 1)
def dp {N : ℕ} (a : Fin N → ℂ) (t : ℝ) : ℂ := ∑ i, a i * osc (-freq i) t
def crossMean {N : ℕ} (a b : Fin N → ℂ) (S H : ℝ) : ℂ :=
  (H : ℂ)⁻¹ * ∫ t in S..S+H, dp a t * star (dp b t)
def diag {N : ℕ} (a b : Fin N → ℂ) : ℂ := ∑ i, a i * star (b i)
def size {N : ℕ} (a : Fin N → ℂ) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)

end W2Mean
