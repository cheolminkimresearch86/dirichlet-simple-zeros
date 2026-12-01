module

public import SelectedAnalysis.W3LogKernelMean

public section

noncomputable section
open Filter Set MeasureTheory W3Log SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

/-- Positive-real horizontal damping, integrated over any finite upper
cutoff. The bound is uniform in that cutoff. -/
theorem damping_integral {l h b : ℝ} (hl : 0 < l) (hh : 0 ≤ h) :
    (∫ u in h..b, Real.exp (-l*u)) ≤ 1/l := by
  let F := fun u : ℝ => Real.exp (-l*u) / (-l)
  have dif (u : ℝ) : HasDerivAt F (Real.exp (-l*u)) u := by
    have h := (((hasDerivAt_id u).const_mul (-l)).exp).div_const (-l)
    simp only [id_eq,mul_one] at h
    convert h using 1 <;> field_simp [hl.ne'] <;> ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=fun u => Real.exp (-l*u)) (a:=h) (b:=b)
    (fun u _ => dif u) ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [eqn]
  change Real.exp (-l*b) / (-l) - Real.exp (-l*h) / (-l) ≤ 1/l
  have one : Real.exp (-l*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hl.le hh])
  calc _ = (Real.exp (-l*h)-Real.exp (-l*b))/l := by ring
       _ ≤ 1/l := div_le_div_of_nonneg_right
         (by linarith only [one, (Real.exp_pos (-l*b)).le]) hl.le

/-- A bank of any finite number of actual roots, counted with multiplicities.
The double integral is first taken in physical t, then in horizontal shift u.
Its growth is card / log X, uniformly in b. -/
theorem zero_bank_horizontal {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {ι : Type*} [Fintype ι] (ρ : ι → ℂ)
    (strip : ∀ i,0<(ρ i).re ∧ (ρ i).re<1) (zeros : ∀ i,(d.χ j).LFunction (ρ i)=0)
    {x : ℝ} (hx : 1<x) (T b : ℝ) (hb : 1/Real.log x ≤ b) :
    (∫ u in (1/Real.log x)..b, ∫ t in Ioc T (2*T),
      ‖∑ i, smoothingKernel x (ρ i-horizontal (1/2+u) t)‖) ≤
      2*Real.pi*(Fintype.card ι : ℝ) / Real.log x := by
  let l := Real.log x
  let h := 1/l
  let A : ℝ := 2*Real.pi*(Fintype.card ι : ℝ)
  have hl : 0<l := Real.log_pos hx
  have hh : 0<h := one_div_pos.mpr hl
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have bound (u : ℝ) (hu : h ≤ u) : (∫ t in Ioc T (2*T),
      ‖∑ i, smoothingKernel x (ρ i-horizontal (1/2+u) t)‖) ≤ A*Real.exp (-l*u) := by
    have up : 0<u := hh.trans_le hu
    have prod : 1 ≤ l*u := by
      have hmul := (div_le_iff₀ hl).mp hu
      simpa only [mul_comm u l] using hmul
    apply (actual_zero_kernel_window d grh j ρ strip zeros hx up T).trans
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hx),show Real.log x*(-u) = -l*u by unfold l; ring]
    change 2*Real.exp (-l*u)/l*((Fintype.card ι:ℝ)*(Real.pi/u)) ≤ A*Real.exp (-l*u)
    rw [show 2*Real.exp (-l*u)/l*((Fintype.card ι:ℝ)*(Real.pi/u)) =
      A*Real.exp (-l*u)/(l*u) by dsimp [A]; field_simp [hl.ne',up.ne'] <;> ring]
    apply div_le_self (mul_nonneg hA (Real.exp_pos _).le) prod
  have hc : Continuous (fun u : ℝ => A*Real.exp (-l*u)) := by fun_prop
  change (∫ u in h..b, _) ≤ A/l
  rw [intervalIntegral.integral_of_le hb]
  calc
    _ ≤ ∫ u in Ioc h b, A*Real.exp (-l*u) := by
      apply integral_mono_of_nonneg
      · exact .of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
      · exact hc.integrableOn_Ioc
      · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
        exact bound u hu.1.le
    _ = A * (∫ u in h..b, Real.exp (-l*u)) := by rw [←intervalIntegral.integral_of_le hb,intervalIntegral.integral_const_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (damping_integral hl hh.le) hA).trans_eq (by ring)

/-- The family-level bound pays one constant for all numerical upper horizontal
cutoffs. Only the cardinality of this bank is used; roots outside the bank are separate. -/
theorem near_bank_budget {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {ι : Type*} [Fintype ι] (ρ : ι → ℂ)
    (strip : ∀ i,0<(ρ i).re ∧ (ρ i).re<1) (zeros : ∀ i,(d.χ j).LFunction (ρ i)=0)
    {C T x b : ℝ} (hx : 1<x) (ht : 0<T) (hb : 1/Real.log x ≤ b)
    (cnt : (Fintype.card ι : ℝ) ≤ C*T*Real.log T) :
    (∫ u in (1/Real.log x)..b, ∫ t in Ioc T (2*T),
      ‖∑ i, smoothingKernel x (ρ i-horizontal (1/2+u) t)‖) / T ≤
      (2*Real.pi*C)*(Real.log T/Real.log x) := by
  have h := zero_bank_horizontal d grh j ρ strip zeros hx T b hb
  apply (div_le_div_of_nonneg_right h ht.le).trans
  calc _ ≤ (2*Real.pi*(C*T*Real.log T)/Real.log x)/T :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left cnt (by positivity)) (Real.log_pos hx).le) ht.le
       _ = _ := by field_simp [ht.ne',(Real.log_pos hx).ne'] <;> ring
end W5Selberg
