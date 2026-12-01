module

public import SelectedAnalysis.W5Final

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W2Coeff W2Window W2Selection W2Mean W2Calls W2Moments
open W3Log W3Actual W3ZeroShell W5Formula W5Selberg SelectedEnergy.Analytic
open scoped Topology BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
namespace W7Analytic
variable {q J : ℕ} [NeZero q]
theorem nontriv_indicator (d : Family q J) (j : Fin J) (T σ t : ℝ) :
    (carrier d j).indicator (fun z : ℂ => (↑(analyticOrderAt (d.χ j).LFunction z).toNat : ℂ) *
      smoothingKernel (X T) (z-horizontal σ t)) = nontrivTerm d j T σ t := by
  classical
  funext z
  by_cases hz : z∈carrier d j
  · obtain ⟨hh,ha,hb⟩ := hz
    have hz : z∈carrier d j := ⟨hh,ha,hb⟩
    simp [nontrivTerm,indicator_of_mem hz,mass,ha,hb,hh]
  · have hn : ¬(0<z.re ∧ z.re<1 ∧ (d.χ j).LFunction z=0) := fun e => hz ⟨e.2.2,e.1,e.2.1⟩
    simp [nontrivTerm,indicator_of_notMem hz,mass,hn]

theorem complex_chs (d : Family q J) (hg : ComponentGRH d) (j : Fin J)
    {T σ : ℝ} (hx : 1<X T) (hσ : 1/2<σ) (t : ℝ) :
    deriv (d.χ j).LFunction (horizontal σ t)/(d.χ j).LFunction (horizontal σ t)
      + truncated (d.χ j) T (horizontal σ t) =
    (∑' z : ℂ, nontrivTerm d j T σ t z) + ∑' n, trivTerm d j T σ t n := by
  have hs : 1/2<(horizontal σ t).re := by simpa [horizontal] using hσ
  have eqn := chs_extend d j hg hx (fun s hs => W5End.right_chs d hg j hx hs) hs
  let g := fun z : ℂ => (↑(analyticOrderAt (d.χ j).LFunction z).toNat : ℂ) * smoothingKernel (X T) (z-horizontal σ t)
  change deriv (d.χ j).LFunction (horizontal σ t)/(d.χ j).LFunction (horizontal σ t) + truncated (d.χ j) T (horizontal σ t) =
    (∑' v : carrier d j,g v) + ∑' n : ℕ, parityTerm _ _ _ n at eqn
  have ind := nontriv_indicator d j T σ t
  change (carrier d j).indicator g=nontrivTerm d j T σ t at ind
  rw [tsum_subtype _ g,ind] at eqn
  have eqv (n : ℕ) : parityTerm (W3Gamma.parity (d.χ j)) (X T) (horizontal σ t) n = trivTerm d j T σ t n := by
    unfold parityTerm trivTerm horizontal
    congr 1
    push_cast
    ring
  simp_rw [eqv] at eqn
  exact eqn

private theorem deriv_log_modulus {f : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hf : HasDerivAt f w x) (hn : f x ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (w/f x).re x := by
  have h := (hf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2
  have eqn : (fun u => Real.log ‖f u‖) = (fun u => Real.log (‖f u‖^2)/2) := by
    funext u
    rw [Real.log_pow]
    ring
  rw [eqn]
  convert h using 1
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp
  ring

theorem log_vertical (d : Family q J) (hg : ComponentGRH d) (j : Fin J)
    {σ : ℝ} (hσ : 1/2<σ) (t : ℝ) :
    HasDerivAt (fun y => Real.log ‖(d.χ j).LFunction (horizontal σ y)‖)
      (-(deriv (d.χ j).LFunction (horizontal σ t)/(d.χ j).LFunction (horizontal σ t)).im) t := by
  let f := (d.χ j).LFunction
  have hD := ((d.χ j).differentiable_LFunction (d.nonprincipal j) (horizontal σ t)).hasDerivAt
  have hh : HasDerivAt (fun z : ℂ => (σ:ℂ)+z*Complex.I) Complex.I t := by
    simpa using (((hasDerivAt_id (t:ℂ)).mul_const Complex.I).const_add (σ:ℂ))
  have h := deriv_log_modulus ((hD.comp (t:ℂ) hh).comp_ofReal)
    (component_ne_zero_right d hg j (by simpa [horizontal] using hσ))
  change HasDerivAt _ ((deriv f (horizontal σ t)*Complex.I)/f (horizontal σ t)).re t at h
  rwa [mul_div_right_comm,Complex.mul_I_re] at h

private theorem Vpos {T : ℝ} (hT : 1<T) : 0<V T :=
  mul_pos (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)) (by linarith)

private theorem mu_eq {T : ℝ} (hT : 1<T) :
    mu T = (ENNReal.ofReal (V T))⁻¹ • volume.restrict (omega T) := by
  simp only [mu,window,show 0 < cT T*T from Vpos hT,if_pos,omega,V,two_mul]

private theorem line_int {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ≠1)
    (σ : ℝ) {T : ℝ} (hT : 1<T) : Integrable (lineLog χ σ T) (mu T) := by
  rw [mu_eq hT]
  exact (logNorm_intervalIntegrable χ hn σ (cT T) (V T) (2*V T)).1.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Vpos hT)).ne')

private theorem normalization {T : ℝ} (hT : 1<T) (hW : 0<W T) :
    Real.sqrt (2/W T) * (Real.log T / Real.log (X T)) =
    Real.sqrt 2 * W T^(-(3/8:ℝ)) := by
  rw [X,Real.log_rpow (show 0<T by linarith),Real.sqrt_div (by norm_num),
    Real.rpow_neg hW.le,Real.sqrt_eq_rpow (W T)]
  rw [show -(3/8:ℝ) = 1/8 - 1/2 by norm_num, Real.rpow_sub hW]
  field_simp [(Real.log_pos hT).ne', (Real.rpow_pos_of_pos hW (1/8)).ne',
    (Real.rpow_pos_of_pos hW (1/2)).ne']

def shifted (χ : DirichletCharacter ℂ q) (T v : ℝ) : ℝ :=
  Real.sqrt (2/W T)*lineLog χ (1/2+1/Real.log (X T)) T v

theorem shifted_proxy (d : Family q J) (hg : ComponentGRH d) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ j,
      (∫ v in omega T, |shifted (d.χ j) T v - proxy (d.χ j) T v|)
        ≤ V T*C*W T^(-(3/8:ℝ)) := by
  obtain ⟨B,hB⟩ := W5End.selberg q J d hg
  refine ⟨(B+powerAllowance)*Real.sqrt 2, eventually_all.mpr fun j => ?_⟩
  let χ := d.χ j
  filter_upwards [hB j,power_abs_mean χ,eventually_gt_atTop (1:ℝ),
    W2Scales.W_atTop.eventually_gt_atTop 1] with T he hp ht hw
  change 1<W T at hw
  let k := Real.sqrt (2/W T)
  let u := 1/2+1/Real.log (X T)
  let r := Real.log T/Real.log (X T)
  have hk : 0≤k := Real.sqrt_nonneg _
  have Vp := Vpos ht
  have hr_eq : r = W T ^ (1/8:ℝ) := by
    dsimp [r,X]
    rw [Real.log_rpow (show 0<T by linarith),Real.rpow_neg (by linarith : 0≤W T)]
    field_simp [(Real.log_pos ht).ne', (Real.rpow_pos_of_pos (show 0<W T by linarith) (1/8)).ne']
  have rr : 1 ≤ r := by rw [hr_eq]; exact Real.one_le_rpow hw.le (by norm_num)
  have cu : Continuous (selbergPoly χ T) :=
    Complex.continuous_re.comp ((dp_continuous _).comp (continuous_id.div_const _))
  have i₂ := ((line_int χ (d.nonprincipal j) u ht).sub (continuous_integrable cu _)).abs
  change Integrable (fun v => |lineLog χ u T v - selbergPoly χ T v|) (mu T) at i₂
  have cp : Continuous (powerPoly χ T) :=
    Complex.continuous_re.comp ((dp_continuous _).comp (continuous_id.div_const _))
  have i₃ := continuous_integrable cp.abs (cT T*T)
  change Integrable (fun v => |powerPoly χ T v|) (mu T) at i₃
  have est : (∫ v, |shifted χ T v-proxy χ T v| ∂mu T) ≤ k*(B*r+powerAllowance) := by
    calc
      _ ≤ ∫ v, k*(|lineLog χ u T v-selbergPoly χ T v|+|powerPoly χ T v|) ∂mu T := by
        apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((i₂.add i₃).const_mul k)
        apply Filter.Eventually.of_forall
        intro v
        have e := selberg_split χ T v
        change k*_ = _+k*_ at e
        change |k*lineLog χ u T v-proxy χ T v| ≤ _
        rw [show k*lineLog χ u T v-proxy χ T v =
          k*((lineLog χ u T v-selbergPoly χ T v)+powerPoly χ T v) by linarith only [e],
          abs_mul,abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hk
      _ ≤ _ := by
        rw [integral_const_mul,integral_add i₂ i₃]
        exact mul_le_mul_of_nonneg_left (add_le_add he hp) hk
  have hpn := (integral_nonneg (μ:=mu T) (fun v => abs_nonneg (powerPoly χ T v))).trans hp
  have hb : (∫ v, |shifted χ T v-proxy χ T v| ∂mu T) ≤ ((B+powerAllowance)*Real.sqrt 2)*W T^(-(3/8:ℝ)) := by
    have e := normalization ht (show 0<W T by linarith)
    change k*r = _ at e
    calc _ ≤ k*((B+powerAllowance)*r) := est.trans (mul_le_mul_of_nonneg_left
           (by nlinarith [mul_le_mul_of_nonneg_left rr hpn]) hk)
         _ = _ := by rw [show k*((B+powerAllowance)*r) = (B+powerAllowance)*(k*r) by ring,e]; ring
  rw [mu_eq ht, integral_smul_measure,ENNReal.toReal_inv, ENNReal.toReal_ofReal Vp.le,smul_eq_mul] at hb
  have fin := mul_le_mul_of_nonneg_left hb Vp.le
  rw [←mul_assoc,mul_inv_cancel₀ Vp.ne',one_mul] at fin
  linarith only [fin]

def shift (T : ℝ) := 1/Real.log (X T)
def logDeriv (χ : DirichletCharacter ℂ q) (T t : ℝ) : ℂ :=
  deriv χ.LFunction (horizontal (1/2+shift T) t)/χ.LFunction (horizontal (1/2+shift T) t)
def primePart (χ : DirichletCharacter ℂ q) (T t : ℝ) : ℂ :=
  truncated χ T (horizontal (1/2+shift T) t)

/-- The full complex remainder, on the physical line. No real-part projection. -/
theorem chs_error_bound (d : Family q J) (hg : ComponentGRH d) (j : Fin J)
    {T t : ℝ} (hx : 2 ≤ X T) (hT : 1 ≤ T) (ht : t ∈ Icc T (2*T)) :
    ‖logDeriv (d.χ j) T t + primePart (d.χ j) T t‖ ≤
    (2*cauchyBank d j T (shift T) t + (36*invTotal d j+3))/Real.log (X T) := by
  let x := X T
  let l := Real.log x
  let h := shift T
  have hx' : 1<x := by change 2≤x at hx; linarith
  have hl : 0<l := Real.log_pos hx'
  have hh : 0<h := one_div_pos.mpr hl
  obtain ⟨C,hC,hu⟩ := W5ComponentCount.unit_count d j
  have sm := summable_mass_inv_sq d hg j hC hu
  have z := zero_ray d hg j hx' hT ht hh le_rfl sm
  have w := (trivial_series hx (show 0<1/2+h by linarith)
    (Nat.cast_nonneg (W3Gamma.parity (d.χ j))) (show 0<t by linarith [ht.1])).2
  have t2 : 1≤t^2 := by nlinarith [ht.1, sq_nonneg (t-1)]
  have ex : x^(-(1/2+h)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx'.le (by linarith)
  have eh : x^(-h) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx'.le (by linarith)
  have D : 0≤2*cauchyBank d j T h t +36*invTotal d j := by
    have this : 0 ≤ invTotal d j := tsum_nonneg (invMass_nonneg d j)
    change 0 ≤ invTotal d j at this
    linarith [cauchyBank_nonneg d j T h t]
  change ‖∑' n, trivTerm d j T (1/2+h) t n‖ ≤ (2*x^(-(1/2+h))/(l*t^2))*(1-(1/4:ℝ))⁻¹ at w
  have ww : (2*x^(-(1/2+h))/(l*t^2))*(1-(1/4:ℝ))⁻¹ ≤ 3/l := by
    rw [←div_div]
    have e₁ := div_le_self (div_nonneg (show 0≤2*x^(-(1/2+h)) by positivity [hx'.le]) hl.le) t2
    have e₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ex (by norm_num : (0:ℝ)≤2)) hl.le
    norm_num at *
    nlinarith only [e₁,e₂,one_div_pos.mpr hl,show 3/l=3*(1/l) by ring,show 2/l=2*(1/l) by ring]
  unfold logDeriv primePart
  rw [complex_chs d hg j hx' (show 1/2<1/2+h by linarith)]
  apply (norm_add_le _ _).trans
  apply (add_le_add z (w.trans ww)).trans
  have ge := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right eh hl.le) D
  linarith only [ge,show (1/l)*(2*cauchyBank d j T h t+36*invTotal d j)+3/l =
     (2*cauchyBank d j T h t+(36*invTotal d j+3))/Real.log (X T) by dsimp [l,x];ring]

theorem chs_error_mean (d : Family q J) (hg : ComponentGRH d) (j : Fin J) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      (∫ t in Ioc T (2*T), ‖logDeriv (d.χ j) T t+primePart (d.χ j) T t‖)/T ≤ B*Real.log T := by
  obtain ⟨C,hC,hcnt⟩ := W5ComponentCount.unit_count d j
  let D := 36*invTotal d j+3
  have dp : 0≤D := by
    have h : 0 ≤ invTotal d j := tsum_nonneg (invMass_nonneg d j)
    dsimp [D]; linarith
  refine ⟨42*Real.pi*C+D,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),W2Scales.X_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp W2Scales.X_atTop).eventually_ge_atTop 1] with T hT hx hlog hl'
  let l := Real.log (X T)
  change 1≤l at hl'
  have hl : 0<l := by linarith
  have hr : 0<T := by linarith
  let K := cauchyBank d j T (shift T)
  have hh : 0<shift T := one_div_pos.mpr hl
  have cK : Continuous K := cauchyBank_cont d j T hh
  have hK := cauchyBank_window d j hC hcnt hT hh
  have cc : Continuous (fun t => (2*K t+D)/l) := (continuous_const.mul cK).add continuous_const |>.div_const _
  have mi : (∫ t in Ioc T (2*T), ‖logDeriv (d.χ j) T t+primePart (d.χ j) T t‖)
      ≤ ∫ t in Ioc T (2*T), (2*K t+D)/l := by
    apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) cc.integrableOn_Ioc
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact chs_error_bound d hg j hx (by linarith) ⟨ht.1.le,ht.2⟩
  apply (div_le_div_of_nonneg_right mi hr.le).trans
  have iK : Integrable (fun t => 2*K t) (volume.restrict (Ioc T (2*T))) :=
    ((cK.const_mul 2).integrableOn_Ioc (μ:=volume) (a:=T) (b:=2*T)).integrable
  have iD : Integrable (fun _ : ℝ => D) (volume.restrict (Ioc T (2*T))) :=
    ((continuous_const (y:=D)).integrableOn_Ioc (μ:=volume) (a:=T) (b:=2*T)).integrable
  rw [integral_div,integral_add iK iD,integral_const_mul,setIntegral_const,
    Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤2*T-T),smul_eq_mul]
  have m := mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ)≤2)
  change 2*(∫ t in Ioc T (2*T), K t) ≤ _ at m
  calc _ ≤ ((2*((21*C*T*Real.log T)*(Real.pi/shift T))+(2*T-T)*D)/l)/T :=
       div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add m le_rfl) hl.le) hr.le
       _ = (42*Real.pi*C)*Real.log T +D/l := by change ((2*(21*C*T*Real.log T*(Real.pi/(1/l)))+(2*T-T)*D)/l)/T = _;field_simp [hr.ne',hl.ne'];ring
       _ ≤ _ := by
         have dl := div_le_self dp hl'
         nlinarith [mul_le_mul_of_nonneg_left hlog dp]
end W7Analytic
