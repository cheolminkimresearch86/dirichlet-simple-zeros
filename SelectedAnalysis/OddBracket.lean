module

public import SelectedAnalysis.Order436
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Ring.Basic

public section

/-! Local real-variable sign transfer, independent of the arithmetic of the carrier. -/
namespace SelectedAnalysis
open Set Filter Topology

/-- A real analytic function with strict opposite signs at two witnesses has an
odd-order zero in their open bracket. The order here is the REAL analytic order. -/
theorem odd_zero_in_bracket {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : AnalyticOnNhd ℝ f (Icc a b)) (hs : f a * f b < 0) :
    ∃ x, ∃ hx : x ∈ Ioo a b,
      f x = 0 ∧ Odd ((hf x ⟨hx.1.le,hx.2.le⟩).order.toNat) := by
  classical
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hna : f a ≠ 0 := by intro h; simp [h] at hs
  have hnb : f b ≠ 0 := by intro h; simp [h] at hs
  let U := interior {x | 0 ≤ f x}
  let V := interior {x | f x ≤ 0}
  have nf (x : ℝ) (hx : x ∈ Icc a b) : (hf x hx).order ≠ ⊤ := by
    intro ht
    exact hna (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Icc hx ((hf x hx).order_eq_top_iff.mp ht) ha)
  by_contra h
  have coverUV : Icc a b ⊆ U ∪ V := by
    intro x hx
    have he : Even (hf x hx).order.toNat := by
      apply Nat.not_odd_iff_even.mp
      intro ho
      have hz : f x = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := f) (z₀ := x)
        (fun e => Nat.not_odd_zero (e ▸ ho))
      have hin : x ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx.1 (fun e => hna (e.symm ▸ hz)),
         lt_of_le_of_ne hx.2 (fun e => hnb (e ▸ hz))⟩
      exact h ⟨x,hin,hz,ho⟩
    obtain ⟨g,hg,hg0,heq⟩ := (hf x hx).order_ne_top_iff.mp (nf x hx)
    rcases lt_or_gt_of_ne hg0 with hneg | hpos
    · right
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hg.continuousAt.eventually_lt continuousAt_const hneg, heq] with y hy heqy
      exact heqy ▸ mul_nonpos_of_nonneg_of_nonpos (he.pow_nonneg _) hy.le
    · left
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [continuousAt_const.eventually_lt hg.continuousAt hpos, heq] with y hy heqy
      exact heqy ▸ mul_nonneg (he.pow_nonneg _) hy.le
  have hU {x : ℝ} (hx : x ∈ Icc a b) (hpos : 0 < f x) : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr <| (continuousAt_const.eventually_lt (hf x hx).continuousAt hpos).mono
      (fun _ hy => hy.le)
  have hV {x : ℝ} (hx : x ∈ Icc a b) (hneg : f x < 0) : x ∈ V :=
    mem_interior_iff_mem_nhds.mpr <| ((hf x hx).continuousAt.eventually_lt continuousAt_const hneg).mono
      (fun _ hy => hy.le)
  have hits : (Icc a b ∩ U).Nonempty ∧ (Icc a b ∩ V).Nonempty := by
    rcases mul_neg_iff.mp hs with ⟨ap,bn⟩ | ⟨an,bp⟩
    · exact ⟨⟨a,ha,hU ha ap⟩,⟨b,hb,hV hb bn⟩⟩
    · exact ⟨⟨b,hb,hU hb bp⟩,⟨a,ha,hV ha an⟩⟩
  obtain ⟨x,hx,hu,hv⟩ := isPreconnected_Icc U V isOpen_interior isOpen_interior coverUV hits.1 hits.2
  apply nf x hx
  apply (hf x hx).order_eq_top_iff.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hu, mem_interior_iff_mem_nhds.mp hv] with y yp yn
  exact le_antisymm yn yp

end SelectedAnalysis
