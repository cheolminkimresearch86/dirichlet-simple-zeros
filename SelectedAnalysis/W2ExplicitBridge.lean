module

public import SelectedAnalysis.W2ComponentCount

@[expose] public section

noncomputable section
open Set Filter MeasureTheory W2Mean W2Calls W2Moments W2Coeff W2FourierActual W2Window
open scoped Topology BigOperators
namespace W2ExplicitBridge

def allCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ→ℝ) (a T : ℝ)
    (i : Fin (length a T)) : ℂ :=
  let n := i.val+1
  (((ArithmeticFunction.vonMangoldt n * Khat (Real.log n / Real.log T)) /
    (Real.sqrt n * Real.log T) : ℝ) : ℂ) * χ n

/-- The full arithmetic polynomial in the translated explicit formula, before
small primes and higher prime powers are removed. -/
def fullD {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ→ℝ) (a T v : ℝ) : ℝ :=
  Khat 0 - 2*(dp (allCoeff χ Khat a T) (v/cT T)).re

private theorem coeff_split {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ→ℝ) (a T : ℝ)
    (i : Fin (length a T)) : allCoeff χ Khat a T i = longCoeff χ Khat a T i +
      explicitErrorVec χ Khat T (W2Scales.Z T) (length a T) i := by
  by_cases h : (i.val+1).Prime ∧ W2Scales.Z T < ((i.val+1:ℕ):ℝ)
  · simp only [allCoeff,longCoeff,longVec,longAt,explicitErrorVec,if_pos h,ArithmeticFunction.vonMangoldt_apply_prime h.1,add_zero]
  · simp only [allCoeff,longCoeff,longVec,longAt,explicitErrorVec,if_neg h,zero_add]

theorem difference {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ→ℝ) (a T v : ℝ) :
    fullD χ Khat a T v - D χ Khat a T v =
      -2*(dp (explicitErrorVec χ Khat T (W2Scales.Z T) (length a T)) (v/cT T)).re := by
  have h : dp (allCoeff χ Khat a T) (v/cT T) = dp (longCoeff χ Khat a T) (v/cT T) +
      dp (explicitErrorVec χ Khat T (W2Scales.Z T) (length a T)) (v/cT T) := by
    simp only [dp,coeff_split,add_mul,Finset.sum_add_distrib]
  simp [fullD,h,D,heightD,Dpoly,Complex.star_def]
  ring

private theorem normalized_mean {N : ℕ} (b : Fin N→ℂ) {T : ℝ} (hT : 1<T) :
    (∫ v, ‖dp b (v/cT T)‖^2 ∂mu T) = meanSquare b T T := by
  apply Complex.ofReal_inj.mp
  rw [←heightAvg_real_eq_integral hT]
  change avg (cT T*T) (cT T*T) (fun v => ((‖dp b (v/cT T)‖^2:ℝ):ℂ)) = _
  rw [avg_rescale (cT T) T T (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne'
    (fun t => ((‖dp b t‖^2:ℝ):ℂ))]
  simp only [avg,meanSquare,Complex.ofReal_mul,Complex.ofReal_inv,intervalIntegral.integral_ofReal]

theorem discarded_l2 {q : ℕ} (χ : DirichletCharacter ℂ q) (K : SchwartzMap ℝ ℝ) {a : ℝ}
    (ha0 : 0<a) (ha : a<1) (hs : tsupport (transform K) ⊆ Ioo (-a) a) :
    Tendsto (fun T => ∫v,(fullD χ (fourierWeight K) a T v-D χ (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0) := by
  have lim := (explicit_fourier_mean χ K ha0 ha hs).const_mul 4
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _
    (by simpa using lim)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  let b := explicitErrorVec χ (fourierWeight K) T (W2Scales.Z T) (length a T)
  let f := fun v => dp b (v/cT T)
  have cf : Continuous f := (dp_cont b).comp (continuous_id.div_const _)
  have ir : Integrable (fun v => (-2*(f v).re)^2) (mu T) :=
    continuous_integrable ((continuous_const.mul (Complex.continuous_re.comp cf)).pow 2) _
  have inorm : Integrable (fun v => ‖f v‖^2) (mu T) := continuous_integrable (cf.norm.pow 2) _
  have hh := integral_mono ir (inorm.const_mul 4) (fun v => (by
    have e := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f v)) 2
    rw [sq_abs] at e
    nlinarith only [e] : (-2*(f v).re)^2 ≤ 4*‖f v‖^2))
  dsimp only [f] at hh
  rw [integral_const_mul,normalized_mean b hT] at hh
  simpa only [difference,b,W2Moments.length] using hh

private theorem full_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (Khat : ℝ→ℝ) (a T : ℝ) :
    Continuous (fullD χ Khat a T) := continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp ((dp_cont _).comp (continuous_id.div_const _))))

private theorem l2_trans (f g h : ℝ→ℝ→ℝ) (cf : ∀T,Continuous (f T)) (cg : ∀T,Continuous (g T))
    (ch : ∀T,Continuous (h T))
    (hfg : Tendsto (fun T => ∫v,(f T v-g T v)^2 ∂mu T) atTop (𝓝 0))
    (hgh : Tendsto (fun T => ∫v,(g T v-h T v)^2 ∂mu T) atTop (𝓝 0)) :
    Tendsto (fun T => ∫v,(f T v-h T v)^2 ∂mu T) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ (by simpa using (hfg.add hgh).const_mul 2)
  intro T
  have i1 : Integrable (fun v => (f T v-g T v)^2) (mu T) := continuous_integrable (((cf T).sub (cg T)).pow 2) _
  have i2 : Integrable (fun v => (g T v-h T v)^2) (mu T) := continuous_integrable (((cg T).sub (ch T)).pow 2) _
  rw [←integral_add i1 i2,←integral_const_mul]
  apply integral_mono (continuous_integrable (((cf T).sub (ch T)).pow 2) _) ((i1.add i2).const_mul 2)
  intro v
  change (f T v-h T v)^2 ≤ 2*((f T v-g T v)^2+(g T v-h T v)^2)
  nlinarith [sq_nonneg (f T v-2*g T v+h T v)]

theorem actual_iff_full {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J) (j : Fin J)
    (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha0 : 0<a) (ha : a<1) (hs : tsupport (transform K) ⊆ Ioo (-a) a) :
    Tendsto (fun T => ∫v,(W2ComponentCount.actualD d j K T v-D (d.χ j) (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0) ↔
    Tendsto (fun T => ∫v,(W2ComponentCount.actualD d j K T v-fullD (d.χ j) (fourierWeight K) a T v)^2 ∂mu T)
      atTop (𝓝 0) := by
  have ca := W2ComponentCount.actual_cont d j K.continuous
  have cp := continuous_D (d.χ j) (fourierWeight K) a
  have cf := full_cont (d.χ j) (fourierWeight K) a
  have h := discarded_l2 (d.χ j) K ha0 ha hs
  constructor
  · intro hp
    apply l2_trans _ _ _ ca cp cf hp
    simpa only [sub_sq_comm (D (d.χ j) (fourierWeight K) a _ _)] using h
  · intro hf
    exact l2_trans _ _ _ ca cf cp hf h

end W2ExplicitBridge
