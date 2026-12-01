module

public import SelectedAnalysis.W5FormulaGoodHeight
public import SelectedAnalysis.W5FormulaHorizontal
public import SelectedAnalysis.W5ResidueActual
public import SelectedAnalysis.W5FormulaRectangleLimit
public import SelectedAnalysis.W5FormulaReduced
public import SelectedAnalysis.W5ShiftCanonical
public import SelectedAnalysis.W4EndpointInputs

public section

noncomputable section
open Complex Filter Topology SelectedEnergy.Analytic
open scoped ComplexConjugate

namespace W5Formula
variable {q J : ℕ} [NeZero q]

theorem rectangle_unconditional (d : Family q J) (j : Fin J) :
    RectangleIdentity d j := by
  intro k hk hsupp
  obtain ⟨Cg,hCg,hgood⟩ := good_heights_chi d j
  choose R hR₀ hR₁ hR using fun n : ℕ => hgood (n+7) (by omega)
  have h (n : ℕ) : (n:ℝ)+7≤R n ∧ R n≤(n:ℝ)+8 ∧
      ∀ s : ℂ, (s.im=R n ∨ s.im= -R n) → 1/2≤s.re → s.re≤2 →
        (d.χ j).LFunction s≠0 ∧ ‖logDeriv (d.χ j).LFunction s‖ ≤
        Cg*(Real.log ((q:ℝ)*((n:ℝ)+10)))^2 := by
    refine ⟨by exact_mod_cast hR₀ n,?_,?_⟩
    · have hv := hR₁ n
      push_cast at hv
      linarith
    · intro s him h₁ h₂
      have hh := hR n s him h₁ h₂
      convert hh using 1 <;> push_cast <;> ring_nf
  have hRtop : Tendsto R atTop atTop := tendsto_atTop_mono'
    atTop (Eventually.of_forall fun n => (h n).1)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpos n : 0<R n := by linarith [(h n).1,Nat.cast_nonneg (α:=ℝ) n]
  have right_ne n (s : ℂ) (him : s.im=R n ∨ s.im= -R n) (h₁ : 1/2≤s.re)
      (h₂ : s.re≤2) : (d.χ j).completedLFunction s≠0 := by
    have h₀ : 0<s.re := by linarith
    rw [W5Shift.completed_right d j h₀]
    exact mul_ne_zero (W3Actual.gamma_ne_zero _ h₀) (((h n).2.2 s him h₁ h₂).1)
  have hedges n (s : ℂ) (him : s.im=R n ∨ s.im= -R n) (hlo : 1-(5/4:ℝ)≤s.re)
      (hhi : s.re≤5/4) : (d.χ j).completedLFunction s≠0 := by
    by_cases hr : 1/2≤s.re
    · exact right_ne n s him hr (by linarith)
    let z : ℂ := 1-conj s
    have zr : z.re=1-s.re := by simp [z]
    have zi : z.im=s.im := by simp [z]
    have zz : 1-conj z=s := by simp [z]
    have hn := right_ne n z (zi ▸ him) (by linarith) (by linarith)
    have hh := W5Shift.completed_norm_reflect d j (z:=z) (by linarith : 0<z.re)
    rw [zz] at hh
    apply norm_pos_iff.mp
    rw [hh]
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos q)) _) (norm_pos_iff.mpr hn)
  choose Z hZ hrect using fun n => finite_rectangle d j hk hsupp (c:=5/4) (R:=R n)
    (by norm_num) (hpos n) (hedges n)
  obtain ⟨C,hC,hbound⟩ := completed_edges_bound d j hk hsupp hCg h
  have ht := horizontal_error_tendsto (q:=q) (1-5/4) (5/4)
    (fun s => Hfn k s*logDeriv (completed (d.χ j)) s) (by norm_num)
    (fun n => (h n).1) hC hbound
  exact rectangle_limit d j hk hsupp hRtop Z hZ hrect ht

theorem rectangle_identity (d : Family q J) (_grh : ComponentGRH d) (j : Fin J) :
    RectangleIdentity d j := rectangle_unconditional d j

theorem explicit_for_family (d : Family q J) (j : Fin J) :
    W3ClassicalBridge.ExplicitFormula d j := by
  obtain ⟨B,hB,hcount⟩ := W5ComponentCount.unit_count d j
  exact explicitFormula_of_localCount_rectangle d j (le_max_left 1 B)
    (W5Selberg.carrier_integer_count d j hB hcount) (rectangle_unconditional d j)

end W5Formula

namespace W5End

/-- The literal Work 4 Guinand–Weil input, including ordinary and inverse-character
prime terms and the same analytic multiplicity on every nontrivial zero. -/
theorem formula : W4End.FormulaInput := by
  intro q J _ d _ j
  exact W5Formula.explicit_for_family d j

end W5End

#print axioms W5End.formula
