module

public import SelectedAnalysis.W5ShiftGrowth
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

noncomputable section
open Real Complex Complex.Hadamard Set SelectedEnergy.Analytic
namespace W5Shift

variable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)

theorem actual_entire_order_one : EntireOfOrderAtMost 1 (d.χ j).completedLFunction :=
  ⟨DirichletCharacter.differentiable_completedLFunction (d.nonprincipal j), fun _ he => completedGrowth d j he⟩

abbrev zeroOccurrence := divisorZeroIndex₀ (d.χ j).completedLFunction (univ : Set ℂ)

theorem occurrence_on_line (grh : ComponentGRH d) (p : zeroOccurrence d j) :
    (divisorZeroIndex₀_val p).re=1/2 := by
  let C := (d.χ j).completedLFunction
  have hAn : AnalyticOnNhd ℂ C univ := fun z _ =>
    ((DirichletCharacter.differentiable_completedLFunction (d.nonprincipal j)).analyticAt z)
  apply completed_zeros_on_line d grh j
  by_contra h
  have hp := divisorZeroIndex₀_val_mem_divisor_support p
  change MeromorphicOn.divisor C univ (divisorZeroIndex₀_val p) ≠ 0 at hp
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAn (mem_univ _), (hAn _ (mem_univ _)).analyticOrderAt_eq_zero.mpr h] at hp
  simpa using hp

theorem actual_inverse_square (grh : ComponentGRH d) :
    Summable (fun p : zeroOccurrence d j => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (1+1)) := by
  have hh := (actual_entire_order_one d j).summable_norm_inv_pow_divisorZeroIndex₀
    (by norm_num : 0≤(1:ℝ)) ⟨0,completed_at_zero d grh j⟩
  simpa using hh

/-- Actual Hadamard formula on the occurrence type of the actual analytic divisor.
There is no enumeration hypothesis, even if that divisor is finite or empty. -/
theorem actual_hadamard (grh : ComponentGRH d) :
    ∃ A B : ℂ, ∀ z : ℂ, (d.χ j).completedLFunction z = Complex.exp (A*z+B) *
      divisorCanonicalProduct 1 (d.χ j).completedLFunction univ z := by
  let C := (d.χ j).completedLFunction
  have nz : C 0≠0 := completed_at_zero d grh j
  obtain ⟨P,hd,hp⟩ := hadamard_factorization_of_order (by norm_num : 0≤(1:ℝ)) ⟨0,nz⟩ (actual_entire_order_one d j)
  have hdeg : P.degree≤1 := by simpa using hd
  have form := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  have hz : analyticOrderNatAt C 0 = 0 := by
    unfold analyticOrderNatAt
    rw [((DirichletCharacter.differentiable_completedLFunction (d.nonprincipal j)).analyticAt 0).analyticOrderAt_eq_zero.mpr nz]
    rfl
  refine ⟨P.coeff 1,P.coeff 0,?_⟩
  intro z
  have eval : P.eval z=P.coeff 1*z+P.coeff 0 := by
    conv_lhs => rw [form]
    simp
  simpa [C,hz,eval] using hp z

end W5Shift
