module

public import SelectedAnalysis.OriginalStatement
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Prime.Infinite

public section

noncomputable section
open SelectedEnergy.Analytic
namespace W6Nonvacuity

/- The next two proofs are the unchanged Work 4 audit helpers from
   port/audit/W4FamilyExample.lean, made importable by project clients. -/
theorem phase {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ θ : ℝ, (Complex.exp ((θ : ℂ)*Complex.I))^2 = star χ.rootNumber := by
  let z := star χ.rootNumber
  refine ⟨Complex.arg z / 2, ?_⟩
  have hz : ‖z‖ = 1 := by simpa [z] using χ.norm_rootNumber hp
  have hz' := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at hz'
  rw [←Complex.exp_nat_mul]
  convert hz' using 2
  push_cast
  ring

theorem prime_primitive {p : ℕ} [NeZero p] (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (h : χ ≠ 1) : χ.IsPrimitive :=
  (hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left
    (fun he => h (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he))

private theorem select_parity {q J : ℕ} [NeZero q] (hq : Nat.Prime q) (hsize : 2 * J + 2 ≤ q) :
    ∃ χ : Fin J ↪ DirichletCharacter ℂ q,
      (∀ j, χ j ≠ 1) ∧ ((∀ j, (χ j).Even) ∨ (∀ j, (χ j).Odd)) := by
  classical
  let U : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
  let E := U.filter (fun χ => χ.Even)
  let O := U.filter (fun χ => ¬ χ.Even)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q - 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q,
      Nat.totient_prime hq]
  have hu : U.card = q - 2 := by
    change (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card = q - 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] <;> omega
  have hsplit : E.card + O.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun χ => χ.Even)
  have enough : J ≤ E.card ∨ J ≤ O.card := by omega
  rcases enough with he | ho
  · obtain ⟨χ, hχ⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin J) (s := E)
        (by simpa only [Fintype.card_fin] using he)
    have hmem (j : Fin J) : χ j ∈ E := hχ ⟨j, rfl⟩
    refine ⟨χ, fun j => (Finset.mem_erase.mp (Finset.mem_filter.mp (hmem j)).1).1, Or.inl ?_⟩
    exact fun j => (Finset.mem_filter.mp (hmem j)).2
  · obtain ⟨χ, hχ⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin J) (s := O)
        (by simpa only [Fintype.card_fin] using ho)
    have hmem (j : Fin J) : χ j ∈ O := hχ ⟨j, rfl⟩
    refine ⟨χ, fun j => (Finset.mem_erase.mp (Finset.mem_filter.mp (hmem j)).1).1, Or.inr ?_⟩
    exact fun j => (χ j).even_or_odd.resolve_left (Finset.mem_filter.mp (hmem j)).2

/-- For any prime with at least 2J nonprincipal characters, one parity class
    supplies a family. Coefficients are all one. -/
theorem family_at_prime {q J : ℕ} [NeZero q] (hq : Nat.Prime q) (hJ : 0 < J)
    (hsize : 2 * J + 2 ≤ q) : Nonempty (Family q J) := by
  classical
  obtain ⟨χ,hn,hpar⟩ := select_parity hq hsize
  have hp (j : Fin J) := prime_primitive hq (χ j) (hn j)
  choose θ hθ using fun j => phase (χ j) (hp j)
  exact ⟨{ conductor_gt_one := hq.one_lt
           allowed_size := hJ
           χ := χ
           distinct := χ.injective
           primitive := hp
           nonprincipal := hn
           sameParity := hpar
           b := fun _ => 1
           coeff_ne_zero := fun _ => one_ne_zero
           θ := θ
           phase_compatible := hθ }⟩

/-- The family data exist in every positive finite dimension, independently
    of the component-GRH hypothesis used in the density theorems. -/
theorem family_exists (J : ℕ) (hJ : 0 < J) :
    ∃ q : ℕ, Nat.Prime q ∧ ∃ hq : NeZero q, Nonempty (@Family q J hq) := by
  obtain ⟨q,hsize,hq⟩ := Nat.exists_infinite_primes (2 * J + 2)
  letI : NeZero q := ⟨hq.ne_zero⟩
  exact ⟨q,hq,inferInstance,family_at_prime hq hJ hsize⟩

theorem family_one : Nonempty (Family 5 1) := family_at_prime (by decide) (by decide) (by decide)
theorem family_four : Nonempty (Family 11 4) := family_at_prime (by decide) (by decide) (by decide)
theorem family_ten : Nonempty (Family 23 10) := family_at_prime (by decide) (by decide) (by decide)
theorem family_zero {q : ℕ} [NeZero q] : ¬ Nonempty (Family q 0) := by
  rintro ⟨d⟩
  exact (Nat.lt_irrefl 0) d.allowed_size

end W6Nonvacuity
