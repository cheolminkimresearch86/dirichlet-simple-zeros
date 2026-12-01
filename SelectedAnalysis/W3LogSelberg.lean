module

public import SelectedAnalysis.W3LogIntegrable
public import SelectedAnalysis.W2PowerCosts

@[expose] public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2Selection W2Mean W2Calls W2Moments W2Window
open SelectedEnergy.Analytic
open scoped Topology BigOperators ENNReal symmDiff
namespace W3Log

/-- The coefficient of the entire smoothed logarithm polynomial before normalization.
The n=1 term vanishes under the project's total division convention. -/
def selbergCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) {N : ℕ} (i : Fin N) : ℂ :=
  let n := i.val+1
  ((taper x n * ArithmeticFunction.vonMangoldt n / Real.log n *
      (n:ℝ)^(-(1/2 + 1/Real.log x : ℝ)) : ℝ) : ℂ) * χ n

def selbergPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (T v : ℝ) : ℝ :=
  (dp (selbergCoeff χ (X T) (N := W2A6.N T)) (v/cT T)).re

def powerPoly {q : ℕ} (χ : DirichletCharacter ℂ q) (T v : ℝ) : ℝ :=
  (dp (logPowerVec χ (X T) (W2A6.N T)) (v/cT T)).re

private theorem coeff_identity {q : ℕ} (χ : DirichletCharacter ℂ q) (x T : ℝ) {N : ℕ} (i : Fin N) :
    (Real.sqrt (2/W T) : ℂ) * selbergCoeff χ x i = shortVec χ T x N i +
      (Real.sqrt (2/W T) : ℂ) * logPowerVec χ x N i := by
  by_cases h : (i.val+1).Prime
  · have hl := (Real.log_pos (show (1:ℝ)<(i.val+1:ℕ) by exact_mod_cast h.one_lt)).ne'
    simp only [selbergCoeff,shortVec,shortAt,logPowerVec,if_pos h,
      ArithmeticFunction.vonMangoldt_apply_prime h,mul_div_cancel_right₀ _ hl,mul_zero,add_zero,
      Complex.ofReal_mul]
    ring
  · simp [selbergCoeff,shortVec,shortAt,logPowerVec,h]

/-- Exact separate treatment of all prime powers in the actual A1 taper. -/
theorem selberg_split {q : ℕ} (χ : DirichletCharacter ℂ q) (T v : ℝ) :
    Real.sqrt (2/W T)*selbergPoly χ T v =
      proxy χ T v + Real.sqrt (2/W T)*powerPoly χ T v := by
  have e : (Real.sqrt (2/W T) : ℂ) * dp (selbergCoeff χ (X T) (N:=W2A6.N T)) (v/cT T) =
      dp (shortVec χ T (X T) (W2A6.N T)) (v/cT T) +
      (Real.sqrt (2/W T) : ℂ) * dp (logPowerVec χ (X T) (W2A6.N T)) (v/cT T) := by
    simp only [dp,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_assoc,coeff_identity,add_mul,mul_assoc]
  simpa [selbergPoly,proxy,shortU,powerPoly] using congrArg Complex.re e

def powerAllowance : ℝ :=
  1+2*((∑' n,SelectedEnergy.Mertens.extra n)/Real.log 2)

private theorem power_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Continuous (powerPoly χ T) :=
  Complex.continuous_re.comp ((dp_continuous _).comp (continuous_id.div_const _))

/-- An absolute first moment, uniform in the height, for the omitted prime powers
in the actual normalized window. -/
theorem power_abs_mean {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ᶠ T : ℝ in atTop, (∫ v, |powerPoly χ T v| ∂mu T) ≤ powerAllowance := by
  filter_upwards [W2PowerCosts.log_power_mean_bound χ,eventually_gt_atTop (1:ℝ)] with T h hT
  let b := logPowerVec χ (X T) (W2A6.N T)
  let f := fun v => dp b (v/cT T)
  have cf : Continuous f := (dp_continuous b).comp (continuous_id.div_const _)
  have hnorm : (∫ v, ‖f v‖^2 ∂mu T) = meanSquare b T T := by
    apply Complex.ofReal_inj.mp
    rw [←heightAvg_real_eq_integral hT]
    change avg (cT T*T) (cT T*T) (fun v => ((‖dp b (v/cT T)‖^2:ℝ):ℂ)) = _
    rw [avg_rescale (cT T) T T (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne'
      (fun t => ((‖dp b t‖^2:ℝ):ℂ))]
    simp only [avg,meanSquare,Complex.ofReal_mul,Complex.ofReal_inv,intervalIntegral.integral_ofReal]
  have hi : Integrable (fun v => ‖f v‖^2) (mu T) := continuous_integrable (cf.norm.pow 2) _
  calc
    _ ≤ ∫ v,(1+‖f v‖^2) ∂mu T := by
      apply integral_mono (continuous_integrable (power_cont χ T).abs _) ((integrable_const 1).add hi)
      intro v
      change |(f v).re| ≤ 1 + ‖f v‖^2
      exact (Complex.abs_re_le_norm (f v)).trans (by nlinarith [sq_nonneg (‖f v‖-1)])
    _ ≤ _ := by
      rw [integral_add (integrable_const 1) hi, hnorm]
      change meanSquare b T T ≤ _ at h
      simpa [powerAllowance,add_comm] using (add_le_add_right h 1)

/-- Actual critical and shifted logs, with horizontal shift h=1/log X. -/
def lineLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T v : ℝ) : ℝ :=
  Real.log ‖χ.LFunction ((σ:ℂ) + (v/cT T : ℝ)*Complex.I)‖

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

private theorem three_errors (k l s f p e : ℝ) (hk : 0≤k) (hp : k*f=p+k*e) :
    |k*l-p| ≤ k*(|l-s|+|s-f|+|e|) := by
  have eqn : k*l-p = k*((l-s)+(s-f)+e) := by linarith only [hp]
  rw [eqn, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le (l-s) (s-f)) le_rfl)) hk

/-- Conditional quantitative A1. The only inequalities supplied here are the two
raw logarithmic estimates on the actual functions; the contribution of all prime
powers, normalization, and singular-point integrability are proved. -/
theorem rate_from_two_log_estimates {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) {A B : ℝ}
    (hshift : ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog χ (1/2) T v-lineLog χ (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T)))
    (hsel : ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog χ (1/2+1/Real.log (X T)) T v-selbergPoly χ T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T))) :
    ∀ᶠ T : ℝ in atTop, (∫ v in omega T, logError χ T v) ≤
       V T * ((A+B+powerAllowance)*Real.sqrt 2) * W T^(-(3/8:ℝ)) := by
  filter_upwards [hshift,hsel,power_abs_mean χ,eventually_gt_atTop (1:ℝ),
    W2Scales.W_atTop.eventually_gt_atTop 1] with T hs he hp ht hw
  change 1<W T at hw
  let k := Real.sqrt (2/W T)
  let u := 1/2+1/Real.log (X T)
  let r := Real.log T / Real.log (X T)
  have hk : 0≤k := Real.sqrt_nonneg _
  have hcrit (v : ℝ) : lineLog χ (1/2) T v = Real.log ‖χ.LFunction (point T v)‖ := by
    simp [lineLog,point,SelectedAnalysis.crit]
  have Vp := Vpos ht
  have hr_eq : r = W T ^ (1/8:ℝ) := by
    dsimp [r,X]
    rw [Real.log_rpow (show 0<T by linarith),Real.rpow_neg (by linarith : 0≤W T)]
    field_simp [(Real.log_pos ht).ne', (Real.rpow_pos_of_pos (show 0<W T by linarith) (1/8)).ne']
  have rr : 1 ≤ r := by rw [hr_eq]; exact Real.one_le_rpow hw.le (by norm_num)
  have cu : Continuous (selbergPoly χ T) :=
    Complex.continuous_re.comp ((dp_continuous _).comp (continuous_id.div_const _))
  have i₁ := ((line_int χ hn (1/2) ht).sub (line_int χ hn u ht)).abs
  have i₂ := ((line_int χ hn u ht).sub (continuous_integrable cu _)).abs
  change Integrable (fun v => |lineLog χ (1/2) T v - lineLog χ u T v|) (mu T) at i₁
  change Integrable (fun v => |lineLog χ u T v - selbergPoly χ T v|) (mu T) at i₂
  have i₃ : Integrable (fun v => |powerPoly χ T v|) (mu T) := continuous_integrable (power_cont χ T).abs (cT T*T)
  have ierr : Integrable (logError χ T) (mu T) := by
    rw [mu_eq ht]
    exact (logError_integrable χ hn T).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Vp).ne')
  have est : (∫ v, logError χ T v ∂mu T) ≤ k*(A*r+B*r+powerAllowance) := by
    calc
      _ ≤ ∫ v, k*(|lineLog χ (1/2) T v-lineLog χ u T v|+
            |lineLog χ u T v-selbergPoly χ T v|+|powerPoly χ T v|) ∂mu T := by
        apply integral_mono ierr (((i₁.add i₂).add i₃).const_mul k)
        intro v
        change |k * Real.log ‖χ.LFunction (point T v)‖ - proxy χ T v| ≤ k*(_+_+_)
        rw [←hcrit v]
        exact three_errors k _ (lineLog χ u T v) _ _ _ hk (selberg_split χ T v)
      _ ≤ _ := by
        have i₁₂ : Integrable (fun v => |lineLog χ (1/2) T v - lineLog χ u T v| + |lineLog χ u T v - selbergPoly χ T v|) (mu T) := i₁.add i₂
        rw [integral_const_mul,integral_add i₁₂ i₃,integral_add i₁ i₂]
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs he) hp) hk
  have hpn := (integral_nonneg (μ:=mu T) (fun v => abs_nonneg (powerPoly χ T v))).trans hp
  have hb : (∫ v, logError χ T v ∂mu T) ≤ ((A+B+powerAllowance)*Real.sqrt 2)*W T^(-(3/8:ℝ)) := by
    have e := normalization ht (show 0<W T by linarith)
    change k*r = _ at e
    calc _ ≤ k*((A+B+powerAllowance)*r) := est.trans (mul_le_mul_of_nonneg_left
           (by nlinarith [mul_le_mul_of_nonneg_left rr hpn]) hk)
         _ = _ := by rw [show k*((A+B+powerAllowance)*r) = (A+B+powerAllowance)*(k*r) by ring,e]; ring
  rw [mu_eq ht, integral_smul_measure,ENNReal.toReal_inv, ENNReal.toReal_ofReal Vp.le,smul_eq_mul] at hb
  have fin := mul_le_mul_of_nonneg_left hb Vp.le
  rw [←mul_assoc,mul_inv_cancel₀ Vp.ne',one_mul] at fin
  linarith only [fin]

/-- Family-level transfer to the exact pre-existing true-winner selector. Both
remaining bounds are componentwise and uniform over the finite family. -/
theorem selector_from_two_estimates {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {A B : ℝ}
    (hshift : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2) T v-lineLog (d.χ k) (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T)))
    (hsel : ∀ k, ∀ᶠ T : ℝ in atTop,
      (∫ v, |lineLog (d.χ k) (1/2+1/Real.log (X T)) T v-selbergPoly (d.χ k) T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T))) :
    Tendsto (fun T : ℝ => (mu T).real (trueWinner d T j ∆ proxyWinner d T j))
      atTop (𝓝 0) :=
  selector_from_rate d j (C := (A+B+powerAllowance)*Real.sqrt 2)
    (eventually_all.mpr fun k =>
      rate_from_two_log_estimates (d.χ k) (d.nonprincipal k) (hshift k) (hsel k))

end W3Log
