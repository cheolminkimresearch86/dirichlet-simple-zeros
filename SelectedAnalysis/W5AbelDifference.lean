module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace W5AbelDifference

/-- Repeated forward subtraction of the genuine Dirichlet series kernel. -/
def kernel (s : ℂ) : ℕ → ℝ → ℂ
  | 0, x => (x:ℂ)^(-s)
  | j+1, x => kernel s j x - kernel s j (x+1)

theorem deriv_kernel (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (kernel s j) ((-s)*kernel (s+1) j x) x := by
  induction j generalizing x with
  | zero =>
    by_cases hs : s=0
    · subst s; simpa [kernel] using (hasDerivAt_const x (1:ℂ))
    · have hd := hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)
      change HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) ((-s)*(x:ℂ)^(-(s+1))) x
      rw [show -(s+1) = -s-1 by ring]
      exact hd
  | succ j ih =>
    have hp : 0<x+1 := by linarith
    have h := (ih hx).sub ((ih hp).comp_add_const x 1)
    change HasDerivAt (fun y => kernel s j y-kernel s j (y+1))
      ((-s)*(kernel (s+1) j x-kernel (s+1) j (x+1))) x
    rw [mul_sub]; exact h

/-- Uniform finite-difference estimate on an entire unit mesh. It requires
only an upper bound on the highest derivative's power factor on [x,x+m]. -/
theorem norm_kernel_le (s : ℂ) (m : ℕ) {x B : ℝ} (hx : 0<x)
    (hb : ∀ y∈Icc x (x+m), ‖(y:ℂ)^(-s-(m:ℂ))‖ ≤ B) :
    ‖kernel s m x‖ ≤ (∏ j∈Finset.range m, ‖s+(j:ℂ)‖)*B := by
  induction m generalizing s x with
  | zero => simpa [kernel] using hb x (by simp)
  | succ m ih =>
    let Q := (∏ j∈Finset.range m, ‖s+1+(j:ℂ)‖)*B
    have bound (y : ℝ) (hy : y∈Ico x (x+1)) : ‖(-s)*kernel (s+1) m y‖ ≤ ‖s‖*Q := by
      rw [norm_mul,norm_neg]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply ih (s+1) (hx.trans_le hy.1)
      intro u hu
      have hh := hb u ⟨hy.1.trans hu.1, by push_cast; linarith [hu.2,hy.2]⟩
      rwa [show -(s+1)-(m:ℂ) = -s-((m+1:ℕ):ℂ) by push_cast; ring]
    have ht := norm_image_sub_le_of_norm_deriv_le_segment' (a:=x) (b:=x+1)
      (fun y hy => (deriv_kernel s m (hx.trans_le hy.1)).hasDerivWithinAt)
      bound (x+1) (by constructor <;> linarith)
    rw [Finset.prod_range_succ'] 
    rw [kernel,norm_sub_rev]
    convert ht using 1
    simp only [add_sub_cancel_left, mul_one,Q,Nat.cast_zero,add_zero,Nat.cast_succ]
    have h : (∏ j∈Finset.range m, ‖s+1+(j:ℂ)‖) = ∏ j∈Finset.range m, ‖s+((j:ℂ)+1)‖ := by
      apply Finset.prod_congr rfl
      intro j _; congr 1; ring
    rw [h]; ring

end W5AbelDifference
