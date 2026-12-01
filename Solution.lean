module

public import DirichletStrictDefinitions
import W10CGLProfile
import W10CGLRawEnd

public section

noncomputable section
open Filter
open scoped BigOperators

namespace DirichletStrict

variable {q J : ℕ} [NeZero q]

/-- Each data projection is the given argument, including all phases and coefficients. -/
private def toOriginal (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ)
    (h : Admissible χ b θ) : SelectedEnergy.Analytic.Family q J where
  conductor_gt_one := h.1
  allowed_size := h.2.1
  χ := χ
  distinct := h.2.2.1
  primitive := h.2.2.2.1
  nonprincipal := h.2.2.2.2.1
  sameParity := h.2.2.2.2.2.1
  b := b
  coeff_ne_zero := h.2.2.2.2.2.2.1
  θ := θ
  phase_compatible := h.2.2.2.2.2.2.2

private theorem ofOriginal (d : SelectedEnergy.Analytic.Family q J) : Admissible d.χ d.b d.θ :=
  ⟨d.conductor_gt_one, d.allowed_size, d.distinct, d.primitive, d.nonprincipal,
    d.sameParity, d.coeff_ne_zero, d.phase_compatible⟩

private theorem sum_eq (d : SelectedEnergy.Analytic.Family q J) :
    SelectedEnergy.Analytic.familySum d = actualSum d.χ d.b d.θ := rfl

private theorem order_eq (d : SelectedEnergy.Analytic.Family q J) (z : ℂ) :
    SelectedEnergy.Analytic.multiplicity d z =
      (analyticOrderAt (actualSum d.χ d.b d.θ) z).toNat := rfl

private theorem simple_eq (d : SelectedEnergy.Analytic.Family q J) (H : ℝ) :
    SelectedEnergy.Analytic.simpleLocations d H = simpleSet (actualSum d.χ d.b d.θ) H := by
  simp only [SelectedEnergy.Analytic.simpleLocations, simpleSet, order_eq, sum_eq]

private theorem tagged_eq (d : SelectedEnergy.Analytic.Family q J) (l r H : ℝ) :
    SelectedEnergy.Analytic.occurrences d l r H = taggedSet (actualSum d.χ d.b d.θ) l r H := by
  simp only [SelectedEnergy.Analytic.occurrences, taggedSet, order_eq, sum_eq]

/-- A fixed family and strip precede the real-height limit. Both raw counts use F. -/
theorem strict_bound (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ)
    (ha : Admissible χ b θ) :
    let F := fun z : ℂ =>
      ∑ j, ((b j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) * (χ j).LFunction z
    (∀ (j : Fin J) (z : ℂ), 0 < z.re → z.re < 1 → (χ j).LFunction z = 0 → z.re = 1/2) →
    ∀ l r : ℝ, (l < 1/2 ∧ 1/2 < r ∧ ∃ H₀ : ℝ, ∀ z : ℂ, H₀ < z.im → F z = 0 →
      l < z.re ∧ z.re < r) →
    (6792/10000 : ℝ) < liminf (fun H : ℝ =>
      (({z : ℂ | z.re = 1/2 ∧ 0 < z.im ∧ z.im ≤ H ∧ F z = 0 ∧
        (@analyticOrderAt ℂ ℂ _ _ (@InnerProductSpace.toNormedSpace ℂ ℂ Complex.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ Complex.instNormedAddCommGroup) (@RCLike.innerProductSpace ℂ Complex.instRCLike)) F z).toNat = 1} : Set ℂ).ncard : ℝ) /
      (({v : ℂ × ℕ | l < v.1.re ∧ v.1.re < r ∧ 0 < v.1.im ∧ v.1.im ≤ H ∧
        F v.1 = 0 ∧ v.2 < (@analyticOrderAt ℂ ℂ _ _ (@InnerProductSpace.toNormedSpace ℂ ℂ Complex.instRCLike (@NormedAddCommGroup.toSeminormedAddCommGroup ℂ Complex.instNormedAddCommGroup) (@RCLike.innerProductSpace ℂ Complex.instRCLike)) F v.1).toNat} : Set (ℂ × ℕ)).ncard : ℝ)) atTop := by
  change ComponentGRH χ → ∀ l r : ℝ, ValidStrip (actualSum χ b θ) l r →
    (6792/10000 : ℝ) < liminf (fun H : ℝ =>
      ((simpleSet (actualSum χ b θ) H).ncard : ℝ) /
      ((taggedSet (actualSum χ b θ) l r H).ncard : ℝ)) atTop
  intro hg l r hs
  let d := toOriginal χ b θ ha
  have h := W10CGL.simple_CGL_strict d hg l r hs
  simpa only [SelectedEnergy.Analytic.simpleCount, SelectedEnergy.Analytic.wholeCount,
    simple_eq, tagged_eq, d, toOriginal] using h

/-- Nonempty strip range, finite actual counts for every real height and eventually positive denominator. -/
theorem valid_counts (χ : Fin J → DirichletCharacter ℂ q) (b θ : Fin J → ℝ)
    (ha : Admissible χ b θ) (hg : ComponentGRH χ) :
    (∃ l r : ℝ, ValidStrip (actualSum χ b θ) l r) ∧
    ∀ l r : ℝ, ValidStrip (actualSum χ b θ) l r →
      (∀ H : ℝ, (simpleSet (actualSum χ b θ) H).Finite ∧
        (taggedSet (actualSum χ b θ) l r H).Finite) ∧
      (∀ᶠ H : ℝ in atTop, 0 < (taggedSet (actualSum χ b θ) l r H).ncard) := by
  let d := toOriginal χ b θ ha
  obtain ⟨strip, count⟩ := W10CGLRaw.fixed_strip_counts d hg
  refine ⟨strip, fun l r hs => ?_⟩
  simpa only [SelectedEnergy.Analytic.wholeCount, simple_eq, tagged_eq, d, toOriginal] using count l r hs

/-- Family existence at each fixed positive size is unconditional. -/
theorem families_exist (size : ℕ) (hsize : 0 < size) :
    ∃ q : ℕ, Nat.Prime q ∧ ∃ hq : NeZero q,
      ∃ (χ : Fin size → DirichletCharacter ℂ q) (b θ : Fin size → ℝ), @Admissible q size hq χ b θ := by
  obtain ⟨q, hp, hq, ⟨d⟩⟩ := W6Nonvacuity.family_exists size hsize
  letI : NeZero q := hq
  exact ⟨q, hp, hq, d.χ, d.b, d.θ, ofOriginal d⟩

theorem singleton_mod_five :
    ∃ (χ : Fin 1 → DirichletCharacter ℂ 5) (b θ : Fin 1 → ℝ), Admissible χ b θ := by
  obtain ⟨d⟩ := W6Nonvacuity.family_one
  exact ⟨d.χ, d.b, d.θ, ofOriginal d⟩

end DirichletStrict
