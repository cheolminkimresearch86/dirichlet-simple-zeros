module

public import SelectedAnalysis.W2ComponentCount
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace W2ComponentCount
open SelectedEnergy.Analytic W2FourierActual W2Polynomial W2Calls W2Window W2Moments

variable {q J : ℕ} [NeZero q]

theorem poly_continuous (P : MvPolynomial (Fin J) ℝ) : Continuous (fun x : Fin J→ℝ => MvPolynomial.eval x P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_finsetProd (f:=fun j (x:Fin J→ℝ) => x j ^ i j) Finset.univ (fun j _ => (continuous_apply j).pow (i j))))

theorem heightU_cont (d : Family q J) (T : ℝ) : Continuous (heightU d.χ T) :=
  continuous_pi (fun _ => Complex.continuous_re.comp ((W2Moments.dp_cont _).comp
    (continuous_id.div_const _)))

theorem unweighted (d : Family q J) (j : Fin J) (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => ∫v,MvPolynomial.eval (heightU d.χ T v) P ∂mu T) atTop
      (𝓝 (∫x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J)) := by
  let μ := W2GaussianProjection.std J
  have hu (T k) : Continuous (fun t => timeU d.χ T t k) := Complex.continuous_re.comp (W2Moments.dp_cont _)
  have w := polynomial_of_words (timeU d.χ) (fun _ _ => (1:ℂ)) μ 1 hu (fun _ => continuous_const)
    (fun p => W2GaussianProjection.ordered_integrable p) (fun {r} p => by
      have H := SelectedEnergy.Covariance.short_time_joint_gaussian d.χ d.distinct p
      simp only [mul_one,one_mul,timeU,Complex.ofReal_prod]
      exact H) P
  simp only [one_mul,mul_one] at w
  have hv := (normalized_time d.χ (d.χ j) (fun _ => 0) 0 0 P)
  simp only [pow_zero,mul_one] at hv
  have h1 := w.congr' (hv.mono fun _ h => h.symm)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h1
  simp only [Function.comp_def,Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  change (heightAvg T (fun v => (MvPolynomial.eval (heightU d.χ T v) P:ℂ))).re = _
  rw [heightAvg_real_eq_integral hT,Complex.ofReal_re]

private theorem cs_window (T : ℝ) (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) :
    |∫v,f v*g v ∂mu T| ≤ Real.sqrt (∫v,f v^2 ∂mu T)*Real.sqrt (∫v,g v^2 ∂mu T) := by
  have mlp (h : ℝ→ℝ) (hh : Continuous h) : MemLp h 2 (mu T) :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr (continuous_integrable (hh.pow 2) _)
  have H := integral_mul_norm_le_Lp_mul_Lq (f:=f) (g:=g) (μ:=mu T) Real.HolderConjugate.two_two
    (by simpa using mlp f hf) (by simpa using mlp g hg)
  apply abs_integral_le_integral_abs.trans
  simpa only [abs_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div] using H

/-- Conditional A5 input for the genuine count. Only the analytic zero-sum
approximation in L² is required; moments of the real log are never used. -/
theorem count_polynomials_of_l2 (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (he : Function.Even (H : ℝ→ℝ)) (hm : (∫x:ℝ,H x)=1) {a : ℝ} (h0 : 0<a) (h1 : a<1)
    (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => ∫ v,MvPolynomial.eval (heightU d.χ T v) P * actualD d j H T v ∂mu T)
      atTop (𝓝 (∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J)) := by
  let F := fun T v => MvPolynomial.eval (heightU d.χ T v) P
  let B := D (d.χ j) (fourierWeight H) a
  let C := actualD d j H
  have cf (T : ℝ) : Continuous (F T) := (poly_continuous P).comp (heightU_cont d T)
  have cb (T : ℝ) : Continuous (B T) := continuous_D _ _ _ _
  have cc (T : ℝ) : Continuous (C T) := actual_cont d j H.continuous T
  have hnorm := unweighted d j (P^2)
  simp only [map_pow] at hnorm
  have hprod := (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm).mul
    (Real.continuous_sqrt.continuousAt.tendsto.comp happrox)
  simp only [Function.comp_apply,Real.sqrt_zero,mul_zero] at hprod
  have hz : Tendsto (fun T => ∫v,F T v * (C T v-B T v) ∂mu T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun T => norm_nonneg _) _ hprod
    intro T
    exact cs_window T (F T) (fun v => C T v-B T v) (cf T) ((cc T).sub (cb T))
  have hpol := (family_moments d j H he h0 h1 hs P).2
  simp only [fourier_mass_one H hm,one_mul] at hpol
  have hadd := hz.add hpol
  simp only [zero_add] at hadd
  apply hadd.congr'
  filter_upwards with T
  change (∫v,F T v*(C T v-B T v) ∂mu T) + (∫v,F T v*B T v ∂mu T) = ∫v,F T v*C T v ∂mu T
  simp_rw [mul_sub]
  rw [integral_sub (f:=fun v => F T v*C T v) (g:=fun v => F T v*B T v) (μ:=mu T) (continuous_integrable ((cf T).mul (cc T)) _) (continuous_integrable ((cf T).mul (cb T)) _),
    sub_add_cancel]

/-- This law has a nonnegative *actual* counting weight, before selection.
The finite long polynomial itself need not be a nonnegative function. -/
def countLaw (d : Family q J) (j : Fin J) (H : ℝ→ℝ) (T : ℝ) : Measure (Fin J→ℝ) :=
  ((mu T).withDensity (fun v => ENNReal.ofReal (actualD d j H T v))).map (heightU d.χ T)

theorem countLaw_finite (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ) (T : ℝ) :
    IsFiniteMeasure (countLaw d j H T) := by
  have hh : Integrable (actualD d j H T) (mu T) := continuous_integrable (actual_cont d j H.continuous T) _
  haveI := isFiniteMeasure_withDensity_ofReal hh.2
  unfold countLaw
  infer_instance

theorem countLaw_poly_integrable (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) (P : MvPolynomial (Fin J) ℝ) (T : ℝ) :
    Integrable (fun x => MvPolynomial.eval x P) (countLaw d j H T) := by
  unfold countLaw
  apply (integrable_map_measure (poly_continuous P).aestronglyMeasurable (heightU_cont d T).aemeasurable).mpr
  apply (integrable_withDensity_iff (μ:=mu T) (f:=fun v => ENNReal.ofReal (actualD d j H T v))
    (ENNReal.continuous_ofReal.comp (actual_cont d j H.continuous T)).measurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (actual_nonneg d j hn T _)]
  exact continuous_integrable (((poly_continuous P).comp (heightU_cont d T)).mul (actual_cont d j H.continuous T)) _

theorem countLaw_integral (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀ v,0≤H v) (P : MvPolynomial (Fin J) ℝ) (T : ℝ) :
    (∫x : Fin J→ℝ,MvPolynomial.eval x P ∂countLaw d j H T) =
      ∫v,MvPolynomial.eval (heightU d.χ T v) P * actualD d j H T v ∂mu T := by
  unfold countLaw
  rw [integral_map (heightU_cont d T).aemeasurable (poly_continuous P).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (μ:=mu T) (f:=fun v => ENNReal.ofReal (actualD d j H T v))
      (ENNReal.continuous_ofReal.comp (actual_cont d j H.continuous T)).measurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (actual_nonneg d j hn T _),smul_eq_mul,mul_comm]

theorem positive_count_moments (d : Family q J) (j : Fin J) (H : SchwartzMap ℝ ℝ)
    (hn : ∀v,0≤H v) (he : Function.Even (H : ℝ→ℝ)) (hm : (∫x:ℝ,H x)=1)
    {a : ℝ} (h0 : 0<a) (h1 : a<1) (hs : tsupport (transform H) ⊆ Ioo (-a) a)
    (happrox : Tendsto (fun T => ∫ v,(actualD d j H T v-D (d.χ j) (fourierWeight H) a T v)^2 ∂mu T)
      atTop (𝓝 0)) (P : MvPolynomial (Fin J) ℝ) :
    Tendsto (fun T => ∫x : Fin J→ℝ,MvPolynomial.eval x P ∂countLaw d j H T) atTop
      (𝓝 (∫x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J)) := by
  simpa only [countLaw_integral d j H hn] using count_polynomials_of_l2 d j H he hm h0 h1 hs happrox P

end W2ComponentCount
