module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct
public import SelectedAnalysis.W5ShiftKernel
public import SelectedAnalysis.W3LogHorizontal
public import SelectedAnalysis.W3Actual
public import SelectedAnalysis.W2Completion

@[expose] public section

noncomputable section
open Complex Set MeasureTheory Real Filter SelectedEnergy.Analytic
open scoped ComplexConjugate Topology
namespace W5Shift

/-- A symmetric displacement cancels the genus-one exponential correction,
including its phase, at every zero, before any infinite products are taken. -/
theorem factor_symmetric (r s h : ℂ) (hr : r ≠ 0) :
    (s-r)^2 * (weierstrassFactor 1 ((s+h)/r) * weierstrassFactor 1 ((s-h)/r)) =
      ((s-r)^2-h^2) * (weierstrassFactor 1 (s/r))^2 := by
  have form (z : ℂ) : weierstrassFactor 1 z = (1-z)*Complex.exp z := by
    simp [weierstrassFactor_def,partialLogSum_eq_sum]
  simp_rw [form]
  rw [mul_pow]
  have e : Complex.exp ((s+h)/r) * Complex.exp ((s-h)/r) = (Complex.exp (s/r))^2 := by
    rw [←Complex.exp_add,pow_two,←Complex.exp_add]
    congr 1; ring
  calc _ = (s-r)^2 * ((1-(s+h)/r)*(1-(s-h)/r)) *
        (Complex.exp ((s+h)/r)*Complex.exp ((s-h)/r)) := by ring
       _ = _ := by rw [e]; field_simp [hr]; ring

def atHeight (σ t : ℝ) : ℂ := σ + (t:ℂ)*Complex.I

theorem ratio_on_line (h t γ : ℝ) (ht : t ≠ γ) :
    (((atHeight (1/2) t-atHeight (1/2) γ)^2-(h:ℂ)^2) /
       (atHeight (1/2) t-atHeight (1/2) γ)^2) = ((1+(h/(t-γ))^2 : ℝ) : ℂ) := by
  have e : atHeight (1/2) t-atHeight (1/2) γ = ↑(t-γ)*Complex.I := by
    unfold atHeight; push_cast; ring
  have h0 : (↑(t-γ):ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr ht
  rw [e,mul_pow,Complex.I_sq]
  push_cast at h0 ⊢
  field_simp [h0] <;> ring

theorem completed_right {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    {s : ℂ} (hs : 0<s.re) :
    (d.χ j).completedLFunction s = (d.χ j).gammaFactor s * (d.χ j).LFunction s := by
  rw [(d.χ j).LFunction_eq_completed_div_gammaFactor s (Or.inr (ne_of_gt d.conductor_gt_one))]
  field_simp [W3Actual.gamma_ne_zero _ hs]

theorem completed_nonzero_right {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {s : ℂ} (hs : 1/2<s.re) : (d.χ j).completedLFunction s ≠ 0 := by
  have he : 0<s.re := by linarith
  rw [completed_right d j he]
  exact mul_ne_zero (W3Actual.gamma_ne_zero _ he) (W3Log.component_ne_zero_right d grh j hs)

theorem rootNumber_nonzero {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) :
    (d.χ j).rootNumber ≠ 0 := by
  intro h
  have e := d.phase_compatible j
  rw [h,star_zero] at e
  exact (pow_ne_zero _ (Complex.exp_ne_zero _)) e

/-- Actual completed component zeros all lie in the same (open) strip under
the project's original GRH; the outer region uses the primitive functional equation. -/
theorem completed_zeros_on_line {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {s : ℂ} (hz : (d.χ j).completedLFunction s = 0) : s.re = 1/2 := by
  by_cases hs : 1/2 < s.re
  · exact False.elim (completed_nonzero_right d grh j hs hz)
  by_contra! hne
  have hlt : s.re < 1/2 := lt_of_le_of_ne (le_of_not_gt hs) hne
  let w := 1-s
  have hw : 1/2 < w.re := by dsimp [w]; simp; linarith
  have hL : (d.χ j).LFunction (conj w) ≠ 0 := W3Log.component_ne_zero_right d grh j (by simpa using hw)
  have hcon : ((d.χ j)⁻¹).LFunction w ≠ 0 := by
    have hl := W2Completion.L_conjugation (d.χ j) (d.nonprincipal j) (conj w)
    rw [conj_conj] at hl
    rw [hl]; simpa using hL
  have hcomp : ((d.χ j)⁻¹).completedLFunction w ≠ 0 := by
    intro h
    apply hcon
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ w (Or.inr (ne_of_gt d.conductor_gt_one)), h,zero_div]
  have hcp : (q:ℂ)^(w-1/2) ≠ 0 := by
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne q)))
  have e := (d.primitive j).completedLFunction_one_sub w
  have ws : 1-w=s := by dsimp [w]; ring
  rw [ws,hz] at e
  exact ((mul_ne_zero (mul_ne_zero hcp (rootNumber_nonzero d j)) hcomp) e.symm)


theorem completed_at_zero {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) : (d.χ j).completedLFunction 0 ≠ 0 := by
  intro hz
  have e := completed_zeros_on_line d grh j hz
  norm_num at e

/-- Mathlib omits q^(s/2) from completedLFunction; this reflection records
the conductor factor before taking any logarithms. -/
theorem completed_norm_reflect {q J : ℕ} [NeZero q] (d : Family q J)
    (j : Fin J) {z : ℂ} (hz : 0<z.re) :
    ‖(d.χ j).completedLFunction (1-conj z)‖ =
      (q:ℝ)^(z.re-1/2) * ‖(d.χ j).completedLFunction z‖ := by
  let c := d.χ j
  have hi : 0<(conj z).re := by simpa using hz
  have hc : (c⁻¹).completedLFunction (conj z) = (c⁻¹).gammaFactor (conj z) * (c⁻¹).LFunction (conj z) := by
    rw [(c⁻¹).LFunction_eq_completed_div_gammaFactor _ (Or.inr (ne_of_gt d.conductor_gt_one))]
    field_simp [W3Actual.gamma_ne_zero _ hi]
  have con : (c⁻¹).completedLFunction (conj z) = conj (c.completedLFunction z) := by
    rw [hc,W2Completion.gammaFactor_reflect,W2Completion.L_conjugation c (d.nonprincipal j),
      completed_right d j hz,map_mul]
  have hr : ‖c.rootNumber‖=1 := by
    have e := congrArg norm (d.phase_compatible j)
    simpa [c,norm_pow,Complex.norm_exp_ofReal_mul_I] using e.symm
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e := congrArg norm ((d.primitive j).completedLFunction_one_sub (conj z))
  change ‖c.completedLFunction (1-conj z)‖ =
    ‖(q:ℂ)^(conj z-1/2) * c.rootNumber * (c⁻¹).completedLFunction (conj z)‖ at e
  simp only [norm_mul,con,Complex.norm_conj,hr,mul_one,Complex.norm_natCast_cpow_of_pos hq] at e
  simpa [c] using e

end W5Shift
