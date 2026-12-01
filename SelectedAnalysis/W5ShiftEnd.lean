module

public import SelectedAnalysis.W5ShiftDomination
public import SelectedAnalysis.W5ComponentCount
public import SelectedAnalysis.W4EndpointInputs

public section

noncomputable section
open Real Complex Complex.Hadamard Set MeasureTheory Filter SelectedEnergy.Analytic W2Coeff
open scoped Topology BigOperators
namespace W5Shift
variable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)

private theorem mean_major {C G T h : ℝ} (hc : 0≤C) (hu : W3ZeroShell.UnitCount (W3ZeroShell.mass d j) C)
    (ht : 3≤T) (hl : 1≤Real.log T) (hh : 0<h) (h1 : h≤1) :
    (∫ t in Ioc T (2*T), nearBank d j T h t + 8*h^2*invMassTotal d j + G*h*Real.log T)/T ≤
      (Real.pi*(21*C)+8*invMassTotal d j+G)*h*Real.log T := by
  classical
  let F := nearOccurrences d j T
  let B := fun t => nearBank d j T h t
  have Tp : 0<T := by linarith
  have hi (p : zeroOccurrence d j) : Integrable (fun t => loss h (t-(divisorZeroIndex₀_val p).im)) :=
    (loss_integrable hh).comp_sub_right _
  have BI : Integrable B := integrable_finsetSum _ (fun p _ => hi p)
  have bound : (∫ t in Ioc T (2*T), B t) ≤ ((F.card:ℝ)*(Real.pi*h)) := by
    change (∫ t in Ioc T (2*T), ∑ p∈F, loss h (t-(divisorZeroIndex₀_val p).im)) ≤ _
    rw [integral_finsetSum _ (fun p _ => (hi p).integrableOn)]
    calc _ ≤ ∑ _p∈F, (Real.pi*h) := by
           apply Finset.sum_le_sum
           intro p _
           exact (setIntegral_le_integral (hi p) (.of_forall (fun t => loss_nonneg _ _))).trans_eq
             ((integral_sub_right_eq_self (loss h) _).trans (loss_mass hh))
         _ = _ := by simp
  have fc : (F.card:ℝ)≤(21*C)*T*Real.log T := near_card d j hc hu ht
  have ne := bound.trans (mul_le_mul_of_nonneg_right fc (mul_pos Real.pi_pos hh).le)
  have s0 := invMass_nonneg d j
  have hs : h^2 ≤ h*Real.log T := calc
    h^2 = h*h := pow_two _
    _ ≤ h*Real.log T := mul_le_mul_of_nonneg_left (h1.trans hl) hh.le
  let K := 8*h^2*invMassTotal d j + G*h*Real.log T
  change (∫ t in Ioc T (2*T), B t + 8*h^2*invMassTotal d j + G*h*Real.log T)/T ≤ _
  simp_rw [add_assoc]
  rw [integral_add BI.integrableOn (g:=fun _ => K) continuous_const.integrableOn_Ioc,
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (by linarith : 0≤2*T-T),smul_eq_mul]
  apply (div_le_iff₀ Tp).2
  dsimp [K]
  nlinarith only [ne,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs s0) Tp.le]

/-- The physical absolute log mean has the required bound with constants
independent of T and h. It is genuinely integrable, including central zeros. -/
theorem physical_shift (grh : ComponentGRH d) : ∃ A : ℝ, 0≤A ∧
    ∀ {T h : ℝ}, 3≤T → 1≤Real.log T → 0<h → h≤1 →
    let f := fun t : ℝ => |Real.log ‖(d.χ j).LFunction (atHeight (1/2) t)‖ -
      Real.log ‖(d.χ j).LFunction (atHeight (1/2+h) t)‖|
    IntegrableOn f (Ioc T (2*T)) ∧ (∫ t in Ioc T (2*T), f t)/T ≤ A*h*Real.log T := by
  obtain ⟨C,hC,hu⟩ := W5ComponentCount.unit_count d j
  obtain ⟨G,hG,hg⟩ := ordinary_log_control d j grh
  have inv := invMass_nonneg d j
  refine ⟨Real.pi*(21*C)+8*invMassTotal d j+G,by positivity,?_⟩
  intro T h hT hl hh h1
  let D := fun t => nearBank d j T h t + 8*h^2*invMassTotal d j + G*h*Real.log T
  have nb : Integrable (nearBank d j T h) := integrable_finsetSum _ (fun p _ => (loss_integrable hh).comp_sub_right _)
  have DI : IntegrableOn D (Ioc T (2*T)) :=
    (nb.integrableOn.add continuous_const.integrableOn_Ioc).add continuous_const.integrableOn_Ioc
  let f := fun t : ℝ => |Real.log ‖(d.χ j).LFunction (atHeight (1/2) t)‖-
      Real.log ‖(d.χ j).LFunction (atHeight (1/2+h) t)‖|
  have meas (a : ℝ) : Measurable (fun t : ℝ => Real.log ‖(d.χ j).LFunction (atHeight a t)‖) := by
    apply Real.measurable_log.comp
    apply Continuous.measurable
    apply Continuous.norm
    apply ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).continuous).comp
    unfold atHeight; fun_prop
  have mf : Measurable f := continuous_abs.measurable.comp ((meas (1/2)).sub (meas (1/2+h)))
  have ctrl : f ≤ᵐ[volume.restrict (Ioc T (2*T))] D :=
    (ae_restrict_iff' measurableSet_Ioc).mpr ((hg hT hh h1).mono fun t ht hI => ht (Ioc_subset_Icc_self hI))
  have fi : IntegrableOn f (Ioc T (2*T)) :=
    DI.mono' mf.aestronglyMeasurable (ctrl.mono fun t ht => by simpa [f,Real.norm_eq_abs] using ht)
  refine ⟨fi,?_⟩
  exact (div_le_div_of_nonneg_right (integral_mono_ae fi DI ctrl) (by linarith : 0≤T)).trans
    (mean_major d j hC hu hT hl hh h1)

theorem shift_input : W4End.ShiftInput := by
  intro q J _ d grh
  choose A ha havg using fun j => physical_shift d j grh
  refine ⟨∑ j, A j,?_⟩
  intro j
  have xlim : Tendsto (fun T : ℝ => Real.log (X T)) atTop atTop :=
    Real.tendsto_log_atTop.comp W2Scales.X_atTop
  filter_upwards [eventually_ge_atTop (3:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    xlim.eventually_ge_atTop 1] with T hT hlog hx
  let h := 1/Real.log (X T)
  have hh : 0<h := one_div_pos.mpr (by linarith)
  have h1 : h≤1 := (div_le_one (by linarith : 0<Real.log (X T))).mpr hx
  let f := fun t : ℝ => |Real.log ‖(d.χ j).LFunction (atHeight (1/2) t)‖ -
      Real.log ‖(d.χ j).LFunction (atHeight (1/2+h) t)‖|
  have pi := (havg j hT hlog hh h1).2
  have norm := W5Selberg.physical_mean (T:=T) (by linarith) f
  change (∫ v, f (v/cT T) ∂W2Window.mu T) ≤ _
  rw [norm]
  have sub := Finset.single_le_sum (f:=A) (fun k _ => ha k) (Finset.mem_univ j)
  apply pi.trans
  change A j*(1/Real.log (X T))*Real.log T ≤ _
  calc _ = A j*(Real.log T/Real.log (X T)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right sub (by positivity)

end W5Shift
