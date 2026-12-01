/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Portions adapted from Zeta23 under Apache-2.0, commit
11b6c7e3c927df2658f513b6b68ea7f8929c62c5.
-/
module

public import SelectedAnalysis.W5FormulaPrime
public import SelectedAnalysis.W3ClassicalBridge

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex MeasureTheory Real Set Filter Topology W3Actual
open scoped FourierTransform ComplexConjugate ArithmeticFunction BigOperators
open SelectedEnergy.Analytic
namespace W5Formula

theorem Hfn_mirror (k : ℝ → ℂ) (c t : ℝ) :
    Hfn k (1 - c - t * I) = Hfn (fun u => k (-u)) ((c:ℂ) + t * I) := by
  rw [Hfn_line]
  unfold Hfn tilt paperFT
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [neg_neg]
  have harg : I * ((1 - (c:ℂ) - t * I - 1/2) / I) * u
      = (((- ((c - 1/2) * u) : ℝ)) : ℂ) + I * ↑t * ↑(-u : ℝ) := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  ring

variable {q J : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem inv_coeff_eq_conj (a : ZMod q) : (χ⁻¹ a : ℂ) = (starRingEnd ℂ) (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv' χ a, Complex.inv_eq_conj]
    exact χ.unit_norm_eq_one ha.unit
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, map_zero]

/-- The Čebyshev prime sum of a compactly supported test has finite support. -/
theorem summable_prime_terms (g : ℝ → ℂ) (hc : HasCompactSupport g) (cf : ℕ → ℂ) :
    Summable (fun n : ℕ => cf n * ((Λ n / Real.sqrt n : ℝ) : ℂ) * g (Real.log n)) := by
  obtain ⟨B, hb⟩ := exists_abs_le_of_hasCompactSupport hc
  refine summable_of_hasFiniteSupport ?_
  refine (Set.finite_Iic ⌈Real.exp B⌉₊).subset ?_
  intro n hn
  rw [Function.mem_support] at hn
  have hg : g (Real.log n) ≠ 0 := fun h => hn (by rw [h, mul_zero])
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
    · exact h
  have hnR : (0:ℝ) < n := by exact_mod_cast npos
  have hle : (n:ℝ) ≤ Real.exp B := by
    calc (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log hnR).symm
         _ ≤ Real.exp B := Real.exp_le_exp.mpr ((le_abs_self _).trans (hb _ hg))
  rw [Set.mem_Iic]
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- The normalized, positively oriented right-hand integral of −L'/L. -/
def primeLeg (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ, Hfn k ((c:ℂ) + t * I)
      * (-logDeriv χ.LFunction ((c:ℂ) + t * I))

/-- The opposite leg uses the inverse character and the reflected test.
The two integrals add to the exact complex prime term used by Work 4. -/
theorem primeLeg_pair (hχ : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) {c : ℝ} (h1 : 1 < c) :
    primeLeg χ k c + primeLeg χ⁻¹ (fun u => k (-u)) c =
      ∑' n : ℕ, W3WeilPrime.term χ k n := by
  have hr : HasCompactSupport (fun u : ℝ => k (-u)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  have he : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have h₂ := prime_side_line_chi he (k := fun u : ℝ => k (-u)) (hk.comp contDiff_neg) hr h1
  unfold primeLeg
  rw [prime_side_line_chi hχ hk hc h1, h₂, ← Summable.tsum_add
    (summable_prime_terms k hc (fun n => χ n))
    (summable_prime_terms (fun u => k (-u)) hr (fun n => χ⁻¹ n))]
  refine tsum_congr (fun n => ?_)
  rw [inv_coeff_eq_conj]
  unfold W3WeilPrime.term
  ring

/-- The upstream completion on the contour includes the conductor factor. -/
def completed (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.completedLFunction s

def contour (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) (c : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ,
    Hfn k ((c:ℂ) + t * I) * logDeriv (completed χ) ((c:ℂ) + t * I) +
    Hfn k (1 - (c:ℂ) - t * I) * logDeriv (completed χ⁻¹) ((c:ℂ) + t * I)

def arch (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * ((W3Gamma.bracket χ r : ℝ) : ℂ)

def zeroTerm (d : Family q J) (j : Fin J) (k : ℝ → ℂ) (z : carrier d j) : ℂ :=
  ((analyticOrderAt (d.χ j).LFunction z.val).toNat : ℂ) * Hfn k z.val

/-- Absolute convergence and the rectangle limit, at the single line needed by the formula. -/
def ResidueLimit (d : Family q J) (j : Fin J) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (zeroTerm d j k) ∧ contour (d.χ j) k (5/4) = ∑' z, zeroTerm d j k z

/-- Removing the two uncompleted L logarithmic derivatives leaves the gamma/conductor
integral. The input is a vertical-line equality with no zero or prime sums. -/
def ArchimedeanShift (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    contour χ k (5/4) + primeLeg χ k (5/4) +
      primeLeg χ⁻¹ (fun u => k (-u)) (5/4) = arch χ k

/-- The source-level reduction of the literal E to the rectangle limit and Archimedean shift. -/
theorem explicitFormula_of_residue_and_shift (d : Family q J) (j : Fin J)
    (hres : ResidueLimit d j) (harch : ArchimedeanShift (d.χ j)) :
    W3ClassicalBridge.ExplicitFormula d j := by
  intro k hk hc
  obtain ⟨hs, hrect⟩ := hres k hk hc
  refine ⟨hs, ?_⟩
  change (∑' z, zeroTerm d j k z) = -(∑' n : ℕ, W3WeilPrime.term (d.χ j) k n) + arch (d.χ j) k
  rw [← hrect, ← primeLeg_pair (d.nonprincipal j) hk hc (c := 5/4) (by norm_num)]
  linear_combination harch k hk hc

end W5Formula
