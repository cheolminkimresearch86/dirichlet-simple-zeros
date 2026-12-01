module

public import SelectedAnalysis.W5AbelDifference
public import Mathlib.Analysis.PSeries

public section
noncomputable section
open Set
open scoped BigOperators
namespace W5AbelDifference

theorem norm_kernel_right (s : ℂ) (m : ℕ) {x : ℝ} (hx : 1≤x) (hs : 2≤s.re+m) :
    ‖kernel s m x‖ ≤ (‖s‖+m)^m * (x^(-(2:ℝ))) := by
  have hxpos : 0<x := by linarith
  have prod : (∏ j∈Finset.range m, ‖s+(j:ℂ)‖) ≤ (‖s‖+m)^m := by
    have hp : (∏ j∈Finset.range m, ‖s+(j:ℂ)‖) ≤ ∏ _j∈Finset.range m, (‖s‖+(m:ℝ)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i hi
      exact (norm_add_le _ _).trans (by
        rw [Complex.norm_natCast]
        gcongr
        exact_mod_cast (Finset.mem_range.mp hi).le)
    simpa using hp
  refine (norm_kernel_le s m hxpos (B:=x^(-(2:ℝ))) ?_).trans
    (mul_le_mul_of_nonneg_right prod (by positivity))
  intro y hy
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hxpos.trans_le hy.1)]
  simp only [Complex.sub_re,Complex.neg_re,Complex.natCast_re]
  exact (Real.rpow_le_rpow_of_exponent_le (hx.trans hy.1) (by linarith : -s.re-(m:ℝ)≤ -2)).trans
    (Real.rpow_le_rpow_of_nonpos hxpos hy.1 (by norm_num))

theorem norm_kernel_bounded_mesh (s : ℂ) (j : ℕ) {x Y A : ℝ} (hx : 1≤x)
    (hy : x+j ≤ Y) (ha : 0≤A) (hs : -s.re≤A) :
    ‖kernel s j x‖ ≤ (2:ℝ)^j * Y^A := by
  induction j generalizing x with
  | zero =>
    rw [kernel,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re,pow_zero,one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hx hs).trans (Real.rpow_le_rpow (by linarith) (by simpa using hy) ha)
  | succ j ih =>
    have h1 := ih hx (by push_cast at hy; linarith)
    have h2 := ih (x:=x+1) (by linarith) (by push_cast at hy; linarith)
    rw [kernel,pow_succ]
    exact (norm_sub_le _ _).trans (by linarith only [h1,h2])

theorem differentiable_kernel (m : ℕ) {x : ℝ} (hx : 0<x) :
    Differentiable ℂ (fun s => kernel s m x) := by
  induction m generalizing x with
  | zero =>
    have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [kernel, Complex.cpow_def_of_ne_zero hn]
    fun_prop
  | succ m ih =>
    exact (ih hx).sub (ih (x:=x+1) (by linarith))

end W5AbelDifference
