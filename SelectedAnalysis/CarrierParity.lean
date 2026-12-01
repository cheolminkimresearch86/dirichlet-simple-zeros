module

public import SelectedAnalysis.OddBracket
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace SelectedAnalysis.CarrierParity
open Set

/-- Each occurrence contributes one linear factor, even when ordinates coincide. -/
def factors (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | z :: zs => f z * factors f zs

theorem factors_pos (f : ℝ → ℝ) (zs : List ℝ) (hp : ∀ z ∈ zs, 0 < f z) :
    0 < factors f zs := by
  induction zs with
  | nil => exact zero_lt_one
  | cons z zs ih =>
    exact mul_pos (hp z (by simp)) (ih (fun y hy => hp y (by simp [hy])))

theorem left_sign (a : ℝ) (zs : List ℝ) :
    factors (fun z => a-z) zs = (-1:ℝ)^zs.length * factors (fun z => z-a) zs := by
  induction zs with
  | nil => simp [factors]
  | cons z zs ih => simp only [factors,List.length_cons,pow_succ,ih]; ring

theorem nonvanishing_same_sign {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hn : ∀ z ∈ Icc a b, g z ≠ 0) :
    0 < g a * g b := by
  rcases lt_or_gt_of_ne (hn a ⟨le_rfl,hab.le⟩) with ha | ha <;>
    rcases lt_or_gt_of_ne (hn b ⟨hab.le,le_rfl⟩) with hb | hb
  · exact mul_pos_of_neg_of_neg ha hb
  · obtain ⟨z,hz,he⟩ := intermediate_value_Icc hab.le hg (show 0 ∈ Icc (g a) (g b) from ⟨ha.le,hb.le⟩)
    exact (hn z hz he).elim
  · obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hab.le hg (show 0 ∈ Icc (g b) (g a) from ⟨hb.le,ha.le⟩)
    exact (hn z hz he).elim
  · exact mul_pos ha hb

/-- Conditional on a complete factorization of the carrier on the closed
bracket by its occurrence list with a continuous nonvanishing quotient. -/
theorem odd_carrier_switch {a b : ℝ} {carrier g : ℝ → ℝ} (zs : List ℝ)
    (hab : a < b) (inside : ∀ z ∈ zs, z ∈ Ioo a b) (ho : Odd zs.length)
    (factorization : ∀ t ∈ Icc a b, carrier t = g t * factors (fun z => t-z) zs)
    (hg : ContinuousOn g (Icc a b)) (hn : ∀ t ∈ Icc a b, g t ≠ 0) :
    carrier a * carrier b < 0 := by
  have hg' := nonvanishing_same_sign hab hg hn
  have p := factors_pos (fun z => z-a) zs (fun z h => sub_pos.mpr (inside z h).1)
  have q := factors_pos (fun z => b-z) zs (fun z h => sub_pos.mpr (inside z h).2)
  rw [factorization a ⟨le_rfl,hab.le⟩, factorization b ⟨hab.le,le_rfl⟩, left_sign, ho.neg_one_pow]
  calc _ = -((g a * g b) * (factors (fun z => z-a) zs * factors (fun z => b-z) zs)) := by ring
       _ < 0 := neg_neg_of_pos (mul_pos hg' (mul_pos p q))

/-- A strict winner at both endpoints passes the carrier's sign flip to the sum. -/
theorem transfer_switch {u v x y : ℝ} (hw : x*y < 0) (ha : 0<u*x) (hb : 0<v*y) :
    u*v < 0 := by
  have positive : 0 < (u*v)*(x*y) := by
    convert mul_pos ha hb using 1; ring
  rcases mul_pos_iff.mp positive with h | h
  · exact (not_lt_of_gt h.2 hw).elim
  · exact h.1

/-- Pointwise absolute dominance is sufficient for endpoint sign agreement. -/
theorem dominance_at {a residual : ℝ} (h : |residual| < |a|) : 0 < (a+residual)*a := by
  rcases le_or_gt 0 a with p | p
  · rw [abs_of_nonneg p] at h
    have hh := abs_lt.mp h
    exact mul_pos (by linarith [hh.1]) (lt_of_le_of_lt (abs_nonneg _) h)
  · rw [abs_of_neg p] at h
    have hh := abs_lt.mp h
    exact mul_pos_of_neg_of_neg (by linarith [hh.2]) p

/-- Multiplicities are counts of occurrence labels at a position. -/
def multiplicity (x : ℝ) : List ℝ → ℕ
  | [] => 0
  | z::zs => (if x=z then 1 else 0) + multiplicity x zs

def polynomial (zs : List ℝ) (t : ℝ) := factors (fun z => t-z) zs

theorem polynomial_analytic (zs : List ℝ) (x : ℝ) : AnalyticAt ℝ (polynomial zs) x := by
  induction zs with
  | nil => exact analyticAt_const
  | cons z zs ih => exact (analyticAt_id.sub analyticAt_const).mul ih

theorem polynomial_order (zs : List ℝ) (x : ℝ) :
    (polynomial_analytic zs x).order = (multiplicity x zs : ℕ∞) := by
  induction zs with
  | nil => exact (polynomial_analytic [] x).order_eq_zero_iff.mpr one_ne_zero
  | cons z zs ih =>
    have hf : AnalyticAt ℝ (fun t : ℝ => t-z) x := analyticAt_id.sub analyticAt_const
    have h : hf.order = ((if x=z then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases he : x=z
      · subst x
        simp only [if_pos rfl]
        apply hf.order_eq_nat_iff.mpr
        exact ⟨fun _ => (1:ℝ),analyticAt_const,one_ne_zero,by simp⟩
      · simp only [he,if_false,Nat.cast_zero]
        exact hf.order_eq_zero_iff.mpr (sub_ne_zero.mpr he)
    change (hf.mul (polynomial_analytic zs x)).order = ↑((if x=z then 1 else 0 : ℕ) + multiplicity x zs)
    rw [hf.order_mul (polynomial_analytic zs x), h, ih, Nat.cast_add]

/-- If the list records the complete real analytic multiplicity at each point
of the open bracket, an odd cluster forces a carrier sign change. No global
factorization or already-known sign-change premise is used. -/
theorem analytic_carrier_switch {a b : ℝ} {f : ℝ → ℝ}
    (zs : List ℝ) (hab : a<b) (inside : ∀ z ∈ zs, z ∈ Ioo a b)
    (ho : Odd zs.length) (hf : AnalyticOnNhd ℝ f (Icc a b)) (ha : f a ≠ 0) (hb : f b ≠ 0)
    (complete : ∀ t (ht : t ∈ Ioo a b),
      (hf t ⟨ht.1.le,ht.2.le⟩).order = (multiplicity t zs : ℕ∞)) : f a * f b < 0 := by
  have hp : polynomial zs a * polynomial zs b < 0 := by
    apply odd_carrier_switch (g := fun _ => 1) zs hab inside ho
    · intro t _; simp [polynomial]
    · exact continuousOn_const
    · simp
  by_contra h
  have hpos : 0 < f a * f b := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (mul_ne_zero ha hb))
  have hprod : (f * polynomial zs) a * (f * polynomial zs) b < 0 := by
    change (f a * polynomial zs a) * (f b * polynomial zs b) < 0
    calc _ = (f a * f b) * (polynomial zs a * polynomial zs b) := by ring
         _ < 0 := mul_neg_of_pos_of_neg hpos hp
  let hh : AnalyticOnNhd ℝ (f * polynomial zs) (Icc a b) :=
    fun t ht => (hf t ht).mul (polynomial_analytic zs t)
  obtain ⟨t,ht,_,hodd⟩ := SelectedAnalysis.odd_zero_in_bracket hab hh hprod
  change Odd (((hf t ⟨ht.1.le,ht.2.le⟩).mul (polynomial_analytic zs t)).order.toNat) at hodd
  rw [AnalyticAt.order_mul (hf t ⟨ht.1.le,ht.2.le⟩) (polynomial_analytic zs t),complete t ht,polynomial_order,← ENat.coe_add,ENat.toNat_coe] at hodd
  rcases hodd with ⟨k,hk⟩
  omega

#print axioms polynomial_order
#print axioms analytic_carrier_switch
#print axioms odd_carrier_switch
#print axioms transfer_switch
#print axioms dominance_at
end SelectedAnalysis.CarrierParity
