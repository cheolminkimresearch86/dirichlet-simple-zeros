module

public import SelectedAnalysis.W2Coefficients
public import SelectedAnalysis.W2Osc
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
set_option backward.isDefEq.respectTransparency false


noncomputable section
open scoped BigOperators
namespace W2Coeff
open W2Mean

def shortU {q : ℕ} (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ) (v : ℝ) : ℝ :=
  (dp (shortVec χ T x N) (v / cT T)).re

/-- Derivative of the true short logarithm polynomial with respect to v=c_T t. -/
theorem short_hasDerivAt {q : ℕ} (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ) (v : ℝ) :
    HasDerivAt (shortU χ T x N) (dp (derivVec χ T x N) (v / cT T)).re v := by
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
  unfold dp
  apply HasDerivAt.fun_sum
  intro i _
  let k : ℂ := (((-freq i / cT T : ℝ) : ℂ) * Complex.I)
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 v := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=v))
  have hd := ((hid.const_mul k).cexp).const_mul (shortVec χ T x N i)
  have e (u : ℝ) : osc (-freq i) (u / cT T) = Complex.exp (k * (u : ℂ)) := by
    unfold osc k
    rw [Complex.ofReal_div,Complex.ofReal_div]
    congr 1
    ring
  simp only [e]
  convert hd using 1
  unfold derivVec shortDerivAt shortVec k freq
  push_cast
  ring

theorem short_derivative {q : ℕ} (χ : DirichletCharacter ℂ q) (T x : ℝ) (N : ℕ) (v : ℝ) :
    deriv (shortU χ T x N) v = (dp (derivVec χ T x N) (v / cT T)).re :=
  (short_hasDerivAt _ _ _ _ _).deriv

theorem short_derivative_norm_at_physical {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ}
    (x : ℝ) (N : ℕ) (hT : 1 < T) (t : ℝ) :
    |deriv (shortU χ T x N) (cT T * t)| ≤ ‖dp (derivVec χ T x N) t‖ := by
  have h : cT T ≠ 0 := (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne'
  rw [short_derivative, mul_div_cancel_left₀ _ h]
  apply Complex.abs_re_le_norm

end W2Coeff
