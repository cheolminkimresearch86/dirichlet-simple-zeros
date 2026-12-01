module

public import SelectedAnalysis.W3ClassicalBridge
public import SelectedAnalysis.W3EndFourth
public import SelectedAnalysis.W3Wide

@[expose] public section

noncomputable section
open MeasureTheory Filter Real Set W3ClassicalBridge W2Coeff W2Calls W2ComponentCount
open W3EndMajorant W3ZeroShell SelectedEnergy.Analytic W2Mean W2ProductMean W2ExplicitBridge
open scoped Topology
namespace W3NarrowFourth
variable {q J : ℕ} [NeZero q]

def primes (χ : DirichletCharacter ℂ q) (T : ℝ) (t : ℝ) : ℂ :=
  sparse (W2Fourth.primeSet ⌊T^(1/4:ℝ)⌋₊) (longAt χ (fourierWeight H) T 0) t

private theorem primes_cont (χ : DirichletCharacter ℂ q) (T : ℝ) : Continuous (primes χ T) := by
  unfold primes sparse
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (osc_continuous _)

/-- Truncating a sum with a nonnegative narrow kernel can only decrease it.
This uses actual analytic orders and the summability clause of the classical formula. -/
theorem positive_truncation (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) {T : ℝ} (hT : 1<T) (v : ℝ) :
    0 ≤ actualD d j H T v ∧ actualD d j H T v ≤ signedD d j H T v := by
  have sm := (W3Actual.paper_summable_iff d grh j H H_even hT H_band v).mp
    (ef (W3Actual.test H T v) (W3Actual.test_contDiff H T v)
      (W3Actual.test_compact H hT H_band v)).1
  constructor
  · exact Finset.sum_nonneg (fun z _ => mul_nonneg (Nat.cast_nonneg _) (H_nonneg _))
  · calc actualD d j H T v = ∑ z ∈ (zeros_finite d j T).toFinset, mass d j z * H (v-cT T*z.im) := by
          unfold actualD
          apply Finset.sum_congr rfl
          intro z hz
          have mem := (zeros_finite d j T).mem_toFinset.mp hz
          rw [W3ZeroShell.mass,if_pos (show 0 < z.re ∧ z.re < 1 ∧ (d.χ j).LFunction z = 0 from
            ⟨mem.1,mem.2.1,mem.2.2.2.2⟩)]
        _ ≤ _ := sm.sum_le_tsum _ fun z _ => mul_nonneg (mass_nonneg d j z) (H_nonneg _)

private theorem fourth_bound {x y w : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hw : 0≤w) (h : w≤x+2*y) : w^4 ≤ 8*x^4+128*y^4 := by
  apply (pow_le_pow_left₀ hw h 4).trans
  nlinarith only [mul_nonneg (sq_nonneg (x-2*y))
    (show 0≤7*x^2+20*x*y+28*y^2 by positivity)]

theorem from_residual (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) {E : ℝ} (hE : 0 ≤ E)
    (res : ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      ‖dp (allCoeff (d.χ j) (fourierWeight H) (1/4) T) t - primes (d.χ j) T t‖ ≤ E) :
    ∃ M : ℝ, ∀ᶠ T : ℝ in atTop,
      (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1), actualD d j H T (cT T*t)^4) ≤ M := by
  obtain ⟨C,hC⟩ := W3Gamma.bracket_global (d.χ j)
  obtain ⟨A,hA,bd⟩ := W3ArchWindow.expanded_bound _ hC H
  let P := 16*(∫x:ℝ,|H x|)^4
  let B := 8*(A+2*E)^4
  refine ⟨B + 128*P,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),bd,res,narrow_prime_fourth (d.χ j)] with T hT ha hr hp
  have hlen : 0<T+2 := by linarith
  have hc : cT T≠0 := (div_pos (Real.log_pos hT) (by positivity : 0<2*π)).ne'
  have idy := all_signed_identity d grh j ef H H_even hT H_band
  let f := fun t => actualD d j H T (cT T*t)^4
  let p := fun t => ‖primes (d.χ j) T t‖^4
  have cf : Continuous f := ((actual_cont d j H.continuous T).comp (continuous_const.mul continuous_id)).pow 4
  have cp : Continuous p := (primes_cont _ _).norm.pow 4
  have ub (t : ℝ) (ht : t ∈ Icc (T-1) (2*T+1)) : f t ≤ B+128*p t := by
    obtain ⟨hn,hpos⟩ := positive_truncation d grh j ef hT (cT T*t)
    apply fourth_bound (by positivity : 0≤A+2*E) (norm_nonneg _) hn
    have eqn := idy (cT T*t)
    unfold fullD at eqn
    rw [mul_div_cancel_left₀ t hc] at eqn
    let s := dp (allCoeff (d.χ j) (fourierWeight H) (1/4) T) t
    have hs : ‖s‖ ≤ E + ‖primes (d.χ j) T t‖ :=
      (norm_le_norm_sub_add s (primes (d.χ j) T t)).trans (add_le_add (hr t) le_rfl)
    have hh := ((neg_le_abs (s.re)).trans (Complex.abs_re_le_norm s)).trans hs
    change signedD d j H T (cT T*t) - (fourierWeight H 0 - 2*s.re) =
      W3ArchWindow.arch (W3Gamma.bracket (d.χ j)) H T (cT T*t) - fourierWeight H 0 at eqn
    linarith only [hpos,eqn,ha t ht,hh]
  have hwin : T-1 ≤ 2*T+1 := by linarith
  have cb : Continuous (fun t => B+128*p t) := continuous_const.add (continuous_const.mul cp)
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hwin (cf.intervalIntegrable _ _) (cb.intervalIntegrable _ _) ub
  have eqn : (∫ t in (T-1)..(2*T+1), B+128*p t) =
      (T+2)*B + 128*(∫ t in (T-1)..(2*T+1),p t) := by
    have ig : IntervalIntegrable (fun t => 128*p t) volume (T-1) (2*T+1) := (cp.intervalIntegrable _ _).const_mul _
    rw [intervalIntegral.integral_add (f:=fun _ => B) (g:=fun t => 128*p t) intervalIntegrable_const ig,intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
    ring
  rw [eqn] at hi
  have hp' : (T+2)⁻¹*(∫ t in (T-1)..(2*T+1),p t) ≤ P := hp
  apply (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hlen).le).trans
  calc (T+2)⁻¹*((T+2)*B+128*∫ t in (T-1)..(2*T+1),p t) =
      B + 128*((T+2)⁻¹*(∫ t in (T-1)..(2*T+1),p t)) := by field_simp [hlen.ne'] <;> ring
       _ ≤ _ := by linarith

/-- Actual extended physical window, conditional solely on literal EF and the component GRH. -/
theorem extended_actual_fourth (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) : ∃ M : ℝ, ∀ᶠ T : ℝ in atTop,
      (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1), actualD d j H T (cT T*t)^4) ≤ M := by
  obtain ⟨E,hE,hr⟩ := W3EndFourth.uniform_residual (d.χ j)
  exact from_residual d grh j ef hE hr

/-- Whole-real-line norm of the actual multiplicity-weighted microscopic count,
normalized by the original window volume. -/
theorem normalized_cell_fourth (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) : ∃ B : ℝ, 0≤B ∧ ∀ᶠ T : ℝ in atTop,
      (cT T*T)⁻¹ * (∫ v : ℝ, actualD d j cell T v ^ 4) ≤ B := by
  obtain ⟨M,hm⟩ := extended_actual_fourth d grh j ef
  refine ⟨2*|M|, by positivity, ?_⟩
  filter_upwards [hm,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (2*π)]
    with T h hT hL
  have hc : 1≤cT T := (le_div_iff₀ (by positivity : 0<2*π)).mpr (by simpa using hL)
  have hcp : 0<cT T := by linarith
  have ht : 0<T := by linarith
  have hlen : 0<T+2 := by linarith
  let f := fun v => actualD d j H T v ^ 4
  have hw : cT T*(T-1) ≤ cT T*(2*T+1) := mul_le_mul_of_nonneg_left (by linarith) hcp.le
  have eqn : (∫ v in W3Wide.enlarged T, f v) =
      cT T * ∫ t in (T-1)..(2*T+1), f (cT T*t) := by
    unfold W3Wide.enlarged
    rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le hw,
      ←intervalIntegral.smul_integral_comp_mul_left f (cT T),smul_eq_mul]
  have he := W3Wide.cell_fourth_le_enlarged d j hc
  change (∫ v : ℝ, actualD d j cell T v ^ 4) ≤ ∫ v in W3Wide.enlarged T, f v at he
  rw [eqn] at he
  change (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1), f (cT T*t)) ≤ M at h
  rw [←div_eq_inv_mul,div_le_iff₀ hlen] at h
  rw [←div_eq_inv_mul,div_le_iff₀ (mul_pos hcp ht)]
  refine he.trans ((mul_le_mul_of_nonneg_left h hcp.le).trans ?_)
  have e : M*(T+2) ≤ |M| *(2*T) := mul_le_mul (le_abs_self _) (by linarith) hlen.le (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left e hcp.le).trans_eq (by ring)

end W3NarrowFourth
