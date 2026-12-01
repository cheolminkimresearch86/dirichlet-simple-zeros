module

public import W7Analytic
public import W7Prime

public section

noncomputable section
open Filter Set MeasureTheory W2Calls W2Mean W2Coeff W2Selection W2Window W3Log
open W5Selberg SelectedEnergy.Analytic
open scoped Topology BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
namespace W7Analytic
variable {q J : ℕ} [NeZero q]

theorem prime_mean (χ : DirichletCharacter ℂ q) :
    ∃ A : ℝ, ∀ᶠ T : ℝ in atTop, (∫ t in Ioc T (2*T), ‖primePart χ T t‖)/T ≤ A*Real.log T := by
  obtain ⟨A,ha⟩ := W7Prime.square_mean χ
  refine ⟨|A|+1,?_⟩
  filter_upwards [ha,eventually_gt_atTop (1:ℝ),W2Scales.X_atTop.eventually_gt_atTop 1,
    W2Scales.W_atTop.eventually_ge_atTop 1] with T h ht hx hw
  let l := Real.log (X T)
  let f := dp (W7Prime.coeffAt χ T)
  have cf : Continuous f := dp_continuous _
  have hl : 0<l := Real.log_pos hx
  have hr : 0<T := by linarith
  have sq : (∫ t in Ioc T (2*T), ‖f t‖^2)/T ≤ A*l^2 := by
    change T⁻¹*(∫ t in T..T+T, ‖f t‖^2) ≤ _ at h
    rwa [show 2*T=T+T by ring, ←intervalIntegral.integral_of_le (by linarith : T≤T+T),div_eq_inv_mul]
  have dom : (∫ t in Ioc T (2*T), ‖f t‖) ≤ ∫ t in Ioc T (2*T), l+‖f t‖^2/l := by
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((continuous_const.add ((cf.norm.pow 2).div_const l)).integrableOn_Ioc)
    apply Filter.Eventually.of_forall
    intro t
    change ‖f t‖ ≤ l+‖f t‖^2/l
    field_simp [hl]
    nlinarith [sq_nonneg (‖f t‖-l), mul_nonneg (norm_nonneg (f t)) hl.le]
  have eqn (t : ℝ) : primePart χ T t = f t := W7Prime.truncated_dp χ T t
  simp_rw [eqn]
  apply (div_le_div_of_nonneg_right dom hr.le).trans
  have i₁ : Integrable (fun _ : ℝ => l) (volume.restrict (Ioc T (2*T))) := continuous_const.integrableOn_Ioc
  have i₂ : Integrable (fun t : ℝ => ‖f t‖^2/l) (volume.restrict (Ioc T (2*T))) := ((cf.norm.pow 2).div_const l).integrableOn_Ioc
  rw [integral_add i₁ i₂,
    setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤2*T-T),
    smul_eq_mul,integral_div]
  have hlog : l≤Real.log T := by
    dsimp [l,X];rw [Real.log_rpow hr]
    change 1≤W T at hw
    exact mul_le_of_le_one_left (Real.log_pos ht).le
      (Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num))
  calc _ = l + ((∫ t in Ioc T (2*T), ‖f t‖^2)/T)/l := by field_simp [hl.ne',hr.ne'];ring
       _ ≤ l+(A*l^2)/l := by gcongr
       _ ≤ (|A|+1)*Real.log T := by
         rw [show A*l^2/l = A*l by field_simp [hl.ne']]
         exact (show l+A*l ≤ (|A|+1)*l by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) hl.le]).trans
           (mul_le_mul_of_nonneg_left hlog (by positivity))

theorem logDeriv_cont (d : Family q J) (hg : ComponentGRH d) (j : Fin J) {T : ℝ} (hx : 1<X T) :
    Continuous (logDeriv (d.χ j) T) := by
  have hd := (d.χ j).differentiable_LFunction (d.nonprincipal j)
  have cy : Continuous (horizontal (1/2+shift T)) := by unfold horizontal;fun_prop
  apply ((hd.deriv.continuous).comp cy).div (hd.continuous.comp cy)
  intro t
  apply component_ne_zero_right d hg j
  simpa [horizontal,shift] using Real.log_pos hx

theorem R2 (d : Family q J) (hg : ComponentGRH d) (j : Fin J) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop, (∫ t in Ioc T (2*T), ‖logDeriv (d.χ j) T t‖)/T ≤ B*Real.log T := by
  obtain ⟨A,hA⟩ := chs_error_mean d hg j
  obtain ⟨B,hB⟩ := prime_mean (d.χ j)
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB,eventually_gt_atTop (1:ℝ),W2Scales.X_atTop.eventually_gt_atTop 1] with T a b ht hx
  let f := logDeriv (d.χ j) T
  let g := primePart (d.χ j) T
  have cf : Continuous f := logDeriv_cont d hg j hx
  have cg : Continuous g := by
    rw [show g = dp (W7Prime.coeffAt (d.χ j) T) by funext t;exact W7Prime.truncated_dp _ _ _]
    exact dp_continuous _
  have le : (∫ t in Ioc T (2*T), ‖f t‖) ≤ ∫ t in Ioc T (2*T), ‖f t+g t‖+‖g t‖ := by
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (((cf.add cg).norm.add cg.norm).integrableOn_Ioc)
    exact .of_forall fun t => by simpa using norm_sub_le (f t+g t) (g t)
  have hi : Integrable (fun t => ‖f t+g t‖) (volume.restrict (Ioc T (2*T))) := (cf.add cg).norm.integrableOn_Ioc
  rw [integral_add hi cg.norm.integrableOn_Ioc] at le
  have he := div_le_div_of_nonneg_right le (by linarith : 0≤T)
  rw [add_div] at he
  exact he.trans ((add_le_add a b).trans_eq (by ring))

theorem shifted_deriv (d : Family q J) (hg : ComponentGRH d) (j : Fin J) {T : ℝ}
    (hx : 1<X T) (v : ℝ) :
    HasDerivAt (shifted (d.χ j) T)
      ((Real.sqrt (2/W T)/cT T) * (-(logDeriv (d.χ j) T (v/cT T)).im)) v := by
  have h := log_vertical d hg j (show 1/2<1/2+shift T from lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx))) (v/cT T)
  have hh := (h.comp v ((hasDerivAt_id v).div_const (cT T))).const_mul (Real.sqrt (2/W T))
  convert hh using 1
  · rfl
  change _ = Real.sqrt (2/W T) * ((-(logDeriv (d.χ j) T (v/cT T)).im) * (1/cT T))
  ring

theorem R3 (d : Family q J) (hg : ComponentGRH d) (j : Fin J) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop, (∫ v in omega T, |deriv (shifted (d.χ j) T) v|)
      ≤ V T*B*W T^(-(1/2:ℝ)) := by
  obtain ⟨A,hA⟩ := R2 d hg j
  refine ⟨Real.sqrt 2*(2*Real.pi)*A,?_⟩
  filter_upwards [hA,eventually_gt_atTop (1:ℝ),W2Scales.W_atTop.eventually_gt_atTop 0,
    W2Scales.X_atTop.eventually_gt_atTop 1] with T a ht hw hx
  have cpos : 0<cT T := div_pos (Real.log_pos ht) (by positivity)
  let k := Real.sqrt (2/W T)/cT T
  have kp : 0≤k := div_nonneg (Real.sqrt_nonneg _) cpos.le
  have cf := logDeriv_cont d hg j hx
  have cV : Continuous (fun v : ℝ => ‖logDeriv (d.χ j) T (v/cT T)‖) := cf.norm.comp (continuous_id.div_const _)
  have dom : (∫ v, |deriv (shifted (d.χ j) T) v| ∂mu T) ≤ k*∫ v, ‖logDeriv (d.χ j) T (v/cT T)‖ ∂mu T := by
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (continuous_integrable (continuous_const.mul cV) _)
    apply Filter.Eventually.of_forall
    intro v
    change |deriv (shifted (d.χ j) T) v| ≤ k*_
    rw [(shifted_deriv d hg j hx v).deriv,abs_mul,abs_neg,abs_of_nonneg kp]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) kp
  rw [physical_mean ht (fun t => ‖logDeriv (d.χ j) T t‖)] at dom
  have bound := dom.trans (mul_le_mul_of_nonneg_left a kp)
  have Vp : 0<V T := mul_pos cpos (by linarith)
  have me : mu T = (ENNReal.ofReal (V T))⁻¹ • volume.restrict (omega T) := by
    simp only [mu,window,show 0 < cT T*T from Vp,ite_eq_left,omega,V,two_mul]
  rw [me, integral_smul_measure,ENNReal.toReal_inv, ENNReal.toReal_ofReal Vp.le,smul_eq_mul] at bound
  have h := mul_le_mul_of_nonneg_left bound Vp.le
  rw [←mul_assoc,mul_inv_cancel₀ Vp.ne',one_mul] at h
  apply h.trans_eq
  change 0<W T at hw
  dsimp [k,cT]
  rw [Real.sqrt_div (by norm_num), Real.rpow_neg hw.le,← Real.sqrt_eq_rpow]
  field_simp [(Real.log_pos ht).ne',Real.pi_ne_zero,(Real.sqrt_pos.mpr hw).ne']

theorem shifted_deriv_cont (d : Family q J) (hg : ComponentGRH d) (j : Fin J) {T : ℝ}
    (hx : 1<X T) : Continuous (deriv (shifted (d.χ j) T)) := by
  rw [show deriv (shifted (d.χ j) T) = fun v =>
      (Real.sqrt (2/W T)/cT T) * (-(logDeriv (d.χ j) T (v/cT T)).im) by
    funext v; exact (shifted_deriv d hg j hx v).deriv]
  exact continuous_const.mul (Complex.continuous_im.comp ((logDeriv_cont d hg j hx).comp (continuous_id.div_const _))).neg

theorem R3_family (d : Family q J) (hg : ComponentGRH d) :
    ∃ H : ℝ, ∀ᶠ T : ℝ in atTop, ∀ j, (∫ v in omega T, |deriv (shifted (d.χ j) T) v|)
      ≤ V T*H*W T^(-(1/2:ℝ)) := by
  choose A hA using R3 d hg
  refine ⟨∑ j, |A j|,?_⟩
  filter_upwards [Filter.eventually_all.mpr hA, eventually_gt_atTop (1:ℝ),
     W2Scales.W_atTop.eventually_gt_atTop 0] with T hh ht hw j
  have vpos : 0 ≤ V T := mul_nonneg (div_nonneg (Real.log_pos ht).le (by positivity)) (by linarith)
  have hb : A j ≤ ∑ k, |A k| := (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (A k)) (Finset.mem_univ j))
  exact (hh j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb vpos) (Real.rpow_nonneg (show 0≤W T from hw.le) _))

end W7Analytic
