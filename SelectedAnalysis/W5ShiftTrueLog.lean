module

public import SelectedAnalysis.W5ShiftDivisor
public import SelectedAnalysis.W5ShiftProduct

public section

noncomputable section
open Real Complex Complex.Hadamard Set Filter MeasureTheory SelectedEnergy.Analytic
namespace W5Shift
variable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)

/-- Actual Dirichlet completed horizontal log identity. Only component GRH
and the off-zero ordinate are assumed; multiplicities come from the divisor. -/
theorem true_log_hasSum (grh : ComponentGRH d) (t h : ℝ) (hh : 0<h)
    (ht : ∀ p : zeroOccurrence d j, t ≠ (divisorZeroIndex₀_val p).im) :
    let C := (d.χ j).completedLFunction
    let s := atHeight (1/2) t
    HasSum (fun p : zeroOccurrence d j => loss h (t-(divisorZeroIndex₀_val p).im))
      (Real.log ‖C (s+h)‖-Real.log ‖C s‖+(h/2)*Real.log (q:ℝ)) := by
  let C := (d.χ j).completedLFunction
  let P := divisorCanonicalProduct 1 C univ
  let γ := fun p : zeroOccurrence d j => (divisorZeroIndex₀_val p).im
  have eqn (p : zeroOccurrence d j) : atHeight (1/2) (γ p) = divisorZeroIndex₀_val p := by
    apply Complex.ext <;> simp [atHeight,γ,occurrence_on_line d j grh p]
  have hs := actual_inverse_square d j grh
  obtain ⟨A,B,hf⟩ := actual_hadamard d j grh
  apply actual_general_log_hasSum d j γ P A B _ _ hf t h hh ht
  · intro z
    simp_rw [eqn]
    exact (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 1 C hs).hasProd (mem_univ _)
  · intro z hz
    apply divisorCanonicalProduct_ne_zero_of_forall_ne 1 C hs
    intro p he
    exact hz ⟨p,(eqn p).trans he.symm⟩

end W5Shift
