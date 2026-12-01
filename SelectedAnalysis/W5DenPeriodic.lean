module

public import SelectedAnalysis.W2FixedStrip
public import Mathlib.Data.Nat.Periodic

@[expose] public section

noncomputable section
open Finset Function W2FixedStrip SelectedEnergy.Analytic
open scoped BigOperators

namespace W5Den
variable {q J : ℕ} [NeZero q]

theorem coeff_periodic (d : Family q J) : Function.Periodic (coeff d) q := by
  intro n
  simp [coeff,Finset.sum_apply,Pi.smul_apply,Nat.cast_add,ZMod.natCast_self]

private theorem sum_residues (f : ZMod q → ℂ) :
    ∑ k ∈ range q, f (k : ZMod q) = ∑ z, f z := by
  apply sum_bij' (fun (k : ℕ) _ => (k:ZMod q)) (fun (z : ZMod q) _ => z.val)
  · intros; exact mem_univ _
  · intro z _
    exact mem_range.mpr (ZMod.val_lt z)
  · intro k hk
    exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  · intro z _
    exact ZMod.natCast_zmod_val z
  · intros; rfl

theorem coeff_mean_zero (d : Family q J) : ∑ k ∈ range q, coeff d k = 0 := by
  simp only [coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro j _
  rw [←mul_sum,sum_residues,(d.χ j).sum_eq_zero_of_ne_one (d.nonprincipal j),mul_zero]

/-- The discrete antiderivative through index n, including its endpoint. -/
def primitive (q : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ range (n+1), a k) -
  (∑ h ∈ range q, ∑ k ∈ range (h+1), a k) / (q:ℂ)

theorem primitive_diff (q : ℕ) (a : ℕ→ℂ) (n : ℕ) :
    primitive q a (n+1) - primitive q a n = a (n+1) := by
  simp only [primitive,sum_range_succ (f:=a) (n+1)]
  abel

theorem primitive_mean_zero (a : ℕ→ℂ) :
    ∑ k ∈ range q, primitive q a k = 0 := by
  simp only [primitive,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)] <;> ring

theorem primitive_periodic {a : ℕ→ℂ} (ha : Function.Periodic a q)
    (hz : ∑ k ∈ range q, a k = 0) : Function.Periodic (primitive q a) q := by
  intro n
  unfold primitive
  congr 1
  rw [show n+q+1=q+(n+1) by omega,sum_range_add,hz,zero_add]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm q k,ha]

/-- The averaging constant is fixed independently at every iteration. -/
def primitives (q : ℕ) (a : ℕ→ℂ) : ℕ → ℕ → ℂ
  | 0 => a
  | m+1 => primitive q (primitives q a m)

theorem primitives_periodic_mean (d : Family q J) (m : ℕ) :
    Function.Periodic (primitives q (coeff d) m) q ∧
      ∑ k ∈ range q, primitives q (coeff d) m k = 0 := by
  induction m with
  | zero => exact ⟨coeff_periodic d,coeff_mean_zero d⟩
  | succ m ih => exact ⟨primitive_periodic ih.1 ih.2,primitive_mean_zero _⟩

theorem primitives_diff (d : Family q J) (m n : ℕ) :
    primitives q (coeff d) (m+1) (n+1) - primitives q (coeff d) (m+1) n =
      primitives q (coeff d) m (n+1) := primitive_diff ..

theorem primitives_bound (d : Family q J) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖primitives q (coeff d) m n‖ ≤ B := by
  let a := primitives q (coeff d) m
  refine ⟨∑ k ∈ range q, ‖a k‖,sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro n
  have hp := (primitives_periodic_mean d m).1
  rw [←hp.map_mod_nat n]
  exact single_le_sum (f:=fun k => ‖a k‖) (fun k _ => norm_nonneg _) (mem_range.mpr (Nat.mod_lt n (NeZero.pos q)))

/-- Δ f(n)=f(n)−f(n+1). Powers iterate with the index n fixed. -/
def difference (f : ℕ→ℂ) : ℕ → ℕ → ℂ
  | 0 => f
  | m+1 => fun n => difference f m n - difference f m (n+1)

private theorem abel_segment (a b f : ℕ→ℂ)
    (hb : ∀ n, b (n+1) - b n = a (n+1)) (M K : ℕ) :
    ∑ i ∈ range K, a (M+i+1)*f (M+i+1) =
      b (M+K)*f (M+K+1) - b M*f (M+1) +
        ∑ i ∈ range K, b (M+i+1)*(f (M+i+1)-f (M+i+1+1)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,ih,←hb]
    simp only [Nat.add_succ]
    ring

def edgeTerm (q : ℕ) (a f : ℕ→ℂ) (m X : ℕ) : ℂ :=
  ∑ j ∈ range m, primitives q a (j+1) X * difference f j (X+1)

/-- Finite exact m-fold summation by parts, with the lower endpoint excluded
and upper endpoint included. This identity has no convergence hypothesis. -/
theorem repeated_partial_summation (d : Family q J) (f : ℕ→ℂ) (m M K : ℕ) :
    ∑ i ∈ range K, coeff d (M+i+1)*f (M+i+1) =
      edgeTerm q (coeff d) f m (M+K) - edgeTerm q (coeff d) f m M +
      ∑ i ∈ range K, primitives q (coeff d) m (M+i+1) * difference f m (M+i+1) := by
  induction m with
  | zero => simp [edgeTerm,primitives,difference]
  | succ m ih =>
    have h := abel_segment (primitives q (coeff d) m) (primitives q (coeff d) (m+1))
      (difference f m) (primitives_diff d m) M K
    rw [ih,h]
    simp only [edgeTerm,sum_range_succ,difference]
    ring

end W5Den
