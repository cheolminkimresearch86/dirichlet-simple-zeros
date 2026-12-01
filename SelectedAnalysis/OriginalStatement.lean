module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import SelectedAnalysis.Order436
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/- The closed proposition `OriginalV3` is a verification target. There is no
   declaration of type `OriginalV3` in this pilot. -/

open scoped BigOperators
open Filter

noncomputable section
namespace SelectedEnergy.Analytic

/-- Polarity is uniform; the two choices of square root can be absorbed in the
    signs of the real coefficients. The phase is stored as a real angle. -/
structure Family (q J : ℕ) [NeZero q] where
  conductor_gt_one : 1 < q
  allowed_size : 0 < J
  χ : Fin J → DirichletCharacter ℂ q
  distinct : Function.Injective χ
  primitive : ∀ j, (χ j).IsPrimitive
  nonprincipal : ∀ j, χ j ≠ 1
  sameParity : (∀ j, (χ j).Even) ∨ (∀ j, (χ j).Odd)
  b : Fin J → ℝ
  coeff_ne_zero : ∀ j, b j ≠ 0
  θ : Fin J → ℝ
  phase_compatible : ∀ j,
    (Complex.exp ((θ j : ℂ) * Complex.I)) ^ 2 = star ((χ j).rootNumber)

variable {q J : ℕ} [NeZero q]

/-- Every quantifier here concerns just one component L-function at a time. -/
def ComponentGRH (d : Family q J) : Prop :=
  ∀ (j : Fin J) (s : ℂ), 0 < s.re → s.re < 1 →
    (d.χ j).LFunction s = 0 → s.re = (1 : ℝ) / 2

def familySum (d : Family q J) (s : ℂ) : ℂ :=
  ∑ j, ((d.b j : ℂ) * Complex.exp ((d.θ j : ℂ) * Complex.I)) * (d.χ j).LFunction s

theorem differentiable_familySum (d : Family q J) : Differentiable ℂ (familySum d) := by
  unfold familySum
  apply Differentiable.fun_sum
  intro j _
  exact (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).const_mul _

theorem analytic_familySum (d : Family q J) (s : ℂ) : AnalyticAt ℂ (familySum d) s :=
  (differentiable_familySum d).analyticAt s

/-- The finite order, with infinity mapped to 0 by the library convention.
    Local identically-zero germs are explicitly excluded by the theorem
    target's regularity clause, and no finite-order data are assumed. -/
def multiplicity (d : Family q J) (z : ℂ) : ℕ :=
  (analytic_familySum d z).order.toNat

def FixedStrip (d : Family q J) (l r : ℝ) : Prop :=
  l < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < r ∧
  ∃ H₀ : ℝ, ∀ z : ℂ, H₀ < z.im → familySum d z = 0 →
    l < z.re ∧ z.re < r

/-- Tag a zero of order m by 0,...,m-1. -/
def occurrences (d : Family q J) (l r H : ℝ) : Set (ℂ × ℕ) :=
  {v | l < v.1.re ∧ v.1.re < r ∧ 0 < v.1.im ∧ v.1.im ≤ H ∧
    familySum d v.1 = 0 ∧ v.2 < multiplicity d v.1}

/-- No tag here: a single odd-order point contributes one element. -/
def oddLocations (d : Family q J) (H : ℝ) : Set ℂ :=
  {z | z.re = (1 : ℝ) / 2 ∧ 0 < z.im ∧ z.im ≤ H ∧
    familySum d z = 0 ∧ Odd (multiplicity d z)}

def simpleLocations (d : Family q J) (H : ℝ) : Set ℂ :=
  {z | z.re = (1 : ℝ) / 2 ∧ 0 < z.im ∧ z.im ≤ H ∧
    familySum d z = 0 ∧ multiplicity d z = 1}

def wholeCount (d : Family q J) (l r H : ℝ) : ℕ := (occurrences d l r H).ncard
def oddCount (d : Family q J) (H : ℝ) : ℕ := (oddLocations d H).ncard
def simpleCount (d : Family q J) (H : ℝ) : ℕ := (simpleLocations d H).ncard

/-- Decimal approximations are absent. cot(x) is the ratio cos(x)/sin(x). -/
def bStar : ℝ :=
  let x : ℝ := 1 / Real.sqrt 2
  3 / 2 - (Real.cos x / Real.sin x) / Real.sqrt 2

def oddProportion (d : Family q J) (l r H : ℝ) : ℝ :=
  (oddCount d H : ℝ) / (wholeCount d l r H : ℝ)

/-- The finite counts, eventually positive denominator and existence of a
    zero strip are explicit obligations of the closed proposition. This
    prevents a vacuous strip implication or use of ncard's infinite-set
    convention. Only component GRH is an analytic hypothesis. -/
def OriginalV3 : Prop :=
  ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
    (∀ z : ℂ, (analytic_familySum d z).order ≠ ⊤) ∧
    (∃ l r : ℝ, FixedStrip d l r) ∧
    ∀ l r : ℝ, FixedStrip d l r →
      (∀ H : ℝ, (occurrences d l r H).Finite ∧ (oddLocations d H).Finite) ∧
      (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) ∧
      bStar ≤ Filter.liminf (oddProportion d l r) atTop


theorem simple_subset_odd (d : Family q J) (H : ℝ) :
    simpleLocations d H ⊆ oddLocations d H := by
  rintro z ⟨hre, hpos, htop, hz, hm⟩
  exact ⟨hre, hpos, htop, hz, by rw [hm]; exact ⟨0, rfl⟩⟩

/-- The library's ncard_prod in this pinned release has both factors in
the same type. Positions and tags have different types. -/
private theorem locationTagCard (s : Set ℂ) (t : Set ℕ) :
    (s ×ˢ t).ncard = s.ncard * t.ncard := by
  exact Set.ncard_prod

/-- A direct charge on actual analytic zeros, retaining complex positions.
    The only analytic conditions used are finiteness at this height and the
    presence of the line in the strip. Tags 1 and 2 are charged only at
    nonsimple odd zeros, while tag 0 pays for every odd location. -/
theorem simple_multiplicity_bound (d : Family q J) (l r H : ℝ)
    (hl : l < (1 : ℝ) / 2) (hr : (1 : ℝ) / 2 < r)
    (hN : (occurrences d l r H).Finite) (hO : (oddLocations d H).Finite) :
    simpleCount d H + 3 * (oddCount d H - simpleCount d H) ≤ wholeCount d l r H := by
  classical
  let O := oddLocations d H
  let S := simpleLocations d H
  let A : Set (ℂ × ℕ) := O ×ˢ ({0} : Set ℕ)
  let B : Set (ℂ × ℕ) := (O \ S) ×ˢ ({1, 2} : Set ℕ)
  have hs : S ⊆ O := simple_subset_odd d H
  have ha : A.Finite := hO.prod (Set.finite_singleton _)
  have hb : B.Finite := hO.diff.prod ((Set.finite_singleton 2).insert 1)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro ⟨z, k⟩ ha' hb'
    have hk : k = 0 := ha'.2
    have ht : k = 1 ∨ k = 2 := hb'.2
    omega
  have hsub : A ∪ B ⊆ occurrences d l r H := by
    rintro ⟨z, k⟩ (ha' | hb')
    · have hzO : z ∈ O := ha'.1
      rcases hzO with ⟨hre, hpos, htop, hz, t, ht⟩
      have hk : k = 0 := ha'.2
      exact ⟨lt_of_lt_of_eq hl hre.symm, lt_of_eq_of_lt hre hr, hpos, htop, hz,
        (show k < multiplicity d z by omega)⟩
    · have hzO : z ∈ O := hb'.1.1
      have hzS : z ∉ S := hb'.1.2
      rcases hzO with ⟨hre, hpos, htop, hz, t, ht⟩
      have hne : multiplicity d z ≠ 1 := fun hm => hzS ⟨hre, hpos, htop, hz, hm⟩
      have hk : k = 1 ∨ k = 2 := hb'.2
      exact ⟨lt_of_lt_of_eq hl hre.symm, lt_of_eq_of_lt hre hr, hpos, htop, hz,
        (show k < multiplicity d z by omega)⟩
  have hcount := Set.ncard_le_ncard hsub hN
  rw [Set.ncard_union_eq hd ha hb] at hcount
  change (O ×ˢ ({0} : Set ℕ)).ncard + ((O \ S) ×ˢ ({1, 2} : Set ℕ)).ncard ≤ _ at hcount
  simp only [locationTagCard, Set.ncard_singleton, Set.ncard_pair (by decide : (1 : ℕ) ≠ 2), Nat.mul_one] at hcount
  have hdiff := Set.ncard_diff_add_ncard_of_subset hs hO
  change S.ncard + 3 * (O.ncard - S.ncard) ≤ (occurrences d l r H).ncard
  omega

end SelectedEnergy.Analytic
