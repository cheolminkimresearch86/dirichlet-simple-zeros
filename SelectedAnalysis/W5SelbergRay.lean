module

public import SelectedAnalysis.W5SelbergNear
public import SelectedAnalysis.W3ActualCount

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory W3Log W3ZeroShell W2Coeff SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

/-- Pointwise horizontal damping transfers to the true limit of the signed
finite integrals, with no Fubini interchange or infinite-ray integrability
assumption. The physical starting point is 1/2 + h. -/
theorem ray_budget {f : ℝ → ℝ} {l h A L : ℝ} (hl : 0<l) (hh : 0≤h) (hA : 0≤A)
    (lim : Tendsto (fun b : ℝ => ∫ σ in (1/2+h)..b, f σ) atTop (𝓝 L))
    (bound : ∀ u ≥ h, |f (1/2+u)| ≤ A*Real.exp (-l*u)) : |L|≤A/l := by
  apply le_of_tendsto lim.abs
  filter_upwards [eventually_ge_atTop (1/2+h)] with b hb
  let g := fun σ : ℝ => A*Real.exp (-l*(σ-1/2))
  have maj : ∀ σ∈Ioc (1/2+h) b, ‖f σ‖ ≤ g σ := by
    intro σ hσ
    have m := bound (σ-1/2) (by linarith [hσ.1])
    rwa [show 1/2 + (σ-1/2) = σ by ring, ←Real.norm_eq_abs] at m
  have cg : Continuous g := by dsimp [g]; fun_prop
  have bd := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hb
    (Filter.Eventually.of_forall maj) (cg.intervalIntegrable _ _)
  rw [Real.norm_eq_abs] at bd
  apply bd.trans
  unfold g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => Real.exp (-l*u)) (1/2), show 1/2+h-1/2=h by ring]
  exact (mul_le_mul_of_nonneg_left (damping_integral hl hh) hA).trans_eq (by ring)

/-- A finite set covering exactly the near ordinates, with both endpoints
included. The finite superset from Work 3 pays the left unit of padding. -/
def nearZeros {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T : ℝ) : Finset ℂ := by
  classical
  exact (W3ActualCount.signedWindow_finite d j (-3*T-1) (3*T)).toFinset.filter
    (fun z => |z.im|≤3*T)

theorem mem_nearZeros {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T : ℝ) (z : ℂ) :
    z∈nearZeros d j T ↔ z∈W3Actual.carrier d j ∧ |z.im|≤3*T := by
  classical
  simp only [nearZeros,Finset.mem_filter,Set.Finite.mem_toFinset]
  change (_ ∧ _) ∧ _ ↔ _ ∧ _
  constructor
  · rintro ⟨⟨hz,_⟩,hw⟩
    exact ⟨hz,hw⟩
  · rintro ⟨hz,hw⟩
    exact ⟨⟨hz,by linarith [(abs_le.mp hw).1],(abs_le.mp hw).2⟩,hw⟩

def cauchyBank {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T h t : ℝ) : ℝ :=
  ∑ z∈nearZeros d j T, mass d j z * (1/(h^2+(t-z.im)^2))

theorem cauchyBank_nonneg {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T h t : ℝ) :
    0≤cauchyBank d j T h t := Finset.sum_nonneg fun z _ => mul_nonneg (mass_nonneg d j z) (by positivity)

theorem cauchyBank_cont {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) (T : ℝ) {h : ℝ}
    (hh : 0<h) : Continuous (cauchyBank d j T h) := by
  apply continuous_finsetSum
  intro z _
  exact continuous_const.mul (continuous_const.div
    (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))))

/-- Integrating each near zero with its genuine analytic multiplicity yields a
bound directly from W3's unit-window count. -/
theorem cauchyBank_window {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {C T h : ℝ}
    (hc : 0≤C) (count : UnitCount (mass d j) C) (ht : 3≤T) (hh : 0<h) :
    (∫ t in Ioc T (2*T), cauchyBank d j T h t) ≤ (21*C*T*Real.log T)*(Real.pi/h) := by
  have cont (z : ℂ) : Continuous (fun t : ℝ => 1/(h^2+(t-z.im)^2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _)))
  let F := nearZeros d j T
  have one (z : ℂ) : (∫ t in Ioc T (2*T), 1/(h^2+(t-z.im)^2)) ≤ Real.pi/h := by
    have s := (W2ShiftKernels.actual_shift_kernels (fun _ : Unit => z.im) hh (Ioc T (2*T))).2
    simpa using s
  unfold cauchyBank
  rw [integral_finsetSum (μ:=volume.restrict (Ioc T (2*T))) (f:=fun z t => mass d j z * (1/(h^2+(t-z.im)^2)))
    _ fun z _ => by
      simpa only [IntegrableOn,Pi.mul_def] using
        ((continuous_const (y:=mass d j z)).mul (cont z)).integrableOn_Ioc (μ:=volume) (a:=T) (b:=2*T)]
  simp_rw [integral_const_mul]
  apply (Finset.sum_le_sum (fun z (_ : z∈F) => mul_le_mul_of_nonneg_left (one z) (mass_nonneg d j z))).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (near_mass hc count ht F
    (fun z hz => ((mem_nearZeros d j T z).mp hz).2)) (div_nonneg Real.pi_pos.le hh.le)

/-- Exact rescaling of the height probability measure, valid for all real f. -/
theorem physical_mean {T : ℝ} (ht : 1<T) (f : ℝ→ℝ) :
    (∫ v, f (v/cT T) ∂W2Window.mu T) = (∫ t in Ioc T (2*T), f t)/T := by
  have hc : 0<cT T := div_pos (Real.log_pos ht) (by positivity)
  have hT : 0<T := by linarith
  have hv : 0<cT T*T := mul_pos hc hT
  rw [W2Window.mu,W2Window.window,if_pos hv,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hv.le,smul_eq_mul,←intervalIntegral.integral_of_le
      (show cT T*T ≤ cT T*T+cT T*T by linarith),
    intervalIntegral.integral_comp_div f hc.ne',smul_eq_mul,
    show cT T*T / cT T=T by field_simp,show (cT T*T+cT T*T)/cT T=2*T by field_simp; ring,
    intervalIntegral.integral_of_le (show T≤2*T by linarith)]
  field_simp [hc.ne',hT.ne']

end W5Selberg
