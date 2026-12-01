module

public import SelectedAnalysis.W2Mean
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

noncomputable section
namespace W2Polarization
open scoped BigOperators Topology
open Finset Filter MeasureTheory

/-- Apply one forward difference per index in the finite set. -/
def difference {I : Type*} (s : Finset I) (x : I → ℝ) (m : ℕ) :=
  ∑ t ∈ s.powerset, (-1:ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i)^m

private theorem binomial_remove (x y : ℝ) (m : ℕ) :
    (x+y)^m-y^m = ∑ k ∈ range m, ((m.choose k:ℕ):ℝ)*x^(m-k)*y^k := by
  rw [add_comm x y,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one,add_sub_cancel_right]
  apply sum_congr rfl
  intro k _
  ring

private theorem advance {I : Type*} [DecidableEq I] (s : Finset I) {i : I} (hi : i∉s)
    (x : I → ℝ) (m : ℕ) :
    difference (insert i s) x m =
      ∑ k ∈ range m, (m.choose k:ℝ) * (x i)^(m-k) * difference s x k := by
  unfold difference
  rw [sum_powerset_insert hi,← sum_add_distrib]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hs := mem_powerset.mp ht
  have hcard := card_le_card hs
  have hn : i∉t := fun h => hi (hs h)
  simp only [card_insert_of_notMem hi,card_insert_of_notMem hn,Finset.sum_insert hn,
    Nat.succ_sub_succ_eq_sub]
  rw [show s.card+1-t.card = (s.card-t.card)+1 by omega,pow_succ]
  rw [show (-1:ℝ) ^ (s.card - t.card) * -1 * (∑ j ∈ t, x j) ^ m +
      (-1:ℝ) ^ (s.card - t.card) * (x i + ∑ j ∈ t, x j) ^ m =
      (-1:ℝ) ^ (s.card - t.card) *
        ((x i + ∑ j ∈ t, x j)^m - (∑ j ∈ t, x j)^m) by ring,
    binomial_remove,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- Lower-degree monomials vanish under more forward differences than their degree. -/
theorem degree {I : Type*} (s : Finset I) (x : I→ℝ) :
    ∀ m ≤ s.card, difference s x m =
      if m = s.card then (s.card.factorial : ℝ) * ∏ i ∈ s,x i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    have : m=0 := by simpa using hm
    subst m
    simp [difference]
  | @insert i s hi ih =>
    intro m hm
    rw [advance s hi, card_insert_of_notMem hi]
    rw [card_insert_of_notMem hi] at hm
    by_cases h : m=s.card+1
    · subst m
      rw [if_pos rfl,sum_range_succ]
      have hz : (∑ k ∈ range s.card, ((s.card+1).choose k:ℝ) * x i ^ (s.card+1-k) *
          difference s x k) = 0 := by
        apply sum_eq_zero
        intro k hk
        have lt := mem_range.mp hk
        rw [ih k lt.le, if_neg lt.ne,mul_zero]
      rw [hz, zero_add, ih s.card le_rfl,if_pos rfl,Finset.prod_insert hi,
        Nat.factorial_succ, Nat.choose_succ_self_right]
      simp
      ring
    · rw [if_neg h]
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      have hks : k<s.card := by omega
      rw [ih k hks.le,if_neg hks.ne,mul_zero]

theorem product_eq_subset_powers {J r : ℕ} (j : Fin r → Fin J) (x : Fin J→ℝ) :
    (∏ i, x (j i)) = (r.factorial : ℝ)⁻¹ *
      ∑ t ∈ (univ : Finset (Fin r)).powerset, (-1:ℝ)^(r-t.card)*(∑ i ∈ t, x (j i))^r := by
  have h := degree (univ : Finset (Fin r)) (fun i => x (j i)) r (by simp)
  simp only [card_univ,Fintype.card_fin,if_pos rfl] at h
  have hfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold difference at h
  simp only [card_univ,Fintype.card_fin] at h
  rw [h,if_true,←mul_assoc,inv_mul_cancel₀ hfac,one_mul]

/-- Each subset sum with repeated coordinates is an ordinary real projection. -/
def direction {J r : ℕ} (j : Fin r→Fin J) (t : Finset (Fin r)) (k : Fin J) : ℝ :=
  ∑ i ∈ t, if j i = k then 1 else 0

theorem dot_direction {J r : ℕ} (j : Fin r→Fin J) (t : Finset (Fin r)) (x : Fin J→ℝ) :
    (∑ k, direction j t k * x k) = ∑ i ∈ t,x (j i) := by
  simp only [direction,Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def projection {J : ℕ} (u x : Fin J → ℝ) := ∑ k,u k*x k

theorem integral_product {B : Type*} [MeasurableSpace B] (μ : Measure B) {J r : ℕ}
    (j : Fin r → Fin J) (X : B → Fin J → ℝ)
    (hi : ∀ u, Integrable (fun y => (projection u (X y))^r) μ) :
    (∫ y, ∏ i, X y (j i) ∂μ) = (r.factorial : ℝ)⁻¹ *
      ∑ t ∈ (univ : Finset (Fin r)).powerset, (-1:ℝ)^(r-t.card) *
        ∫ y, projection (direction j t) (X y)^r ∂μ := by
  simp_rw [product_eq_subset_powers j (X _),←dot_direction]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [projection,integral_const_mul]
  · intro t _
    exact (hi (direction j t)).const_mul _

/-- The source measure and even its ambient space may depend on the parameter.
The target projection moments are integrals under the supplied limiting law. -/
theorem joint_moments {ι B : Type*} {Ω : ι → Type*} [∀ t,MeasurableSpace (Ω t)]
    [MeasurableSpace B] {l : Filter ι} {J r : ℕ}
    (μ : ∀ t,Measure (Ω t)) (ν : Measure B)
    (V : ∀ t,Ω t → Fin J → ℝ) (Y : B → Fin J → ℝ)
    (hI : ∀ t u, Integrable (fun y => projection u (V t y)^r) (μ t))
    (hY : ∀ u, Integrable (fun y => projection u (Y y)^r) ν)
    (hp : ∀ u, Tendsto (fun t => ∫ y, projection u (V t y)^r ∂(μ t)) l
       (𝓝 (∫ y, projection u (Y y)^r ∂ν))) (j : Fin r → Fin J) :
    Tendsto (fun t => ∫ y, ∏ i, V t y (j i) ∂(μ t)) l (𝓝 (∫ y, ∏ i, Y y (j i) ∂ν)) := by
  simp_rw [integral_product _ j _ (hI _),integral_product _ j _ hY]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro t _
  exact (hp (direction j t)).const_mul _

end W2Polarization
