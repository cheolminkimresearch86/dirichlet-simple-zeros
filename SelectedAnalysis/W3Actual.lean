module

public import SelectedAnalysis.W2ExplicitBridge

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology FourierTransform BigOperators
open SelectedEnergy.Analytic W2FourierActual W2ComponentCount W2Coeff

namespace W3Actual

/-- Literal positive-exponent, angular-frequency convention in Zeta23/Defs.lean. -/
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

/-- The compact-frequency test with physical height v/c_T. -/
def test (K : ℝ → ℝ) (T v u : ℝ) : ℂ :=
  (Real.log T : ℂ)⁻¹ * transform K (u / Real.log T) *
    Complex.exp (-Complex.I * (u : ℂ) * ((v / cT T : ℝ) : ℂ))

theorem test_contDiff (K : SchwartzMap ℝ ℝ) (T v : ℝ) :
    ContDiff ℝ 2 (test K T v) := by
  have hf : ContDiff ℝ 2 (transform K) :=
    Real.contDiff_fourier (fun n _ => by simpa using K.integrable_pow_mul volume n)
  unfold test
  apply ContDiff.mul
  · exact contDiff_const.mul (hf.comp (contDiff_id.div_const _))
  · exact Complex.contDiff_exp.comp (𝕜 := ℝ) ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem test_compact (K : SchwartzMap ℝ ℝ) {a T : ℝ} (hT : 1 < T)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    HasCompactSupport (test K T v) := by
  have hp := Real.log_pos hT
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (s := Icc ((-a) * Real.log T) (a * Real.log T))
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hf : transform K (u / Real.log T) ≠ 0 := by
    intro h
    exact hu (by simp [test,h])
  have hb := hs (subset_tsupport _ hf)
  exact ⟨((lt_div_iff₀ hp).mp hb.1).le, ((div_lt_iff₀ hp).mp hb.2).le⟩

/-- Shift and dilation undo the angular paper transform under our exact Haar and 2π
normalization. The real argument r can be positive, negative or zero. -/
theorem paperFT_test_real (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    {a T : ℝ} (hT : 1 < T) (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v r : ℝ) :
    paperFT (test K T v) (r : ℂ) = (K (v - cT T*r) : ℂ) := by
  have hL := Real.log_pos hT
  have hπ := Real.pi_pos
  have hi : Integrable (fun x : ℝ => (K x : ℂ)) := K.integrable.ofReal
  have hc : Continuous (fun x : ℝ => (K x : ℂ)) := Complex.continuous_ofReal.comp K.continuous
  have htf : Continuous (transform K) :=
    (Real.contDiff_fourier (N := (1 : ℕ∞)) (f := fun x : ℝ => (K x : ℂ))
      (fun n _ => by simpa using K.integrable_pow_mul volume n)).continuous
  have htc : HasCompactSupport (transform K) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Ioo_subset_Icc_self)
  let g := fun u : ℝ => Complex.exp (↑(-2 * Real.pi * u * (v - cT T*r)) * Complex.I) *
    transform K u
  have hu (u : ℝ) : test K T v u * Complex.exp (Complex.I * (r:ℂ) * (u:ℂ)) =
      (Real.log T : ℂ)⁻¹ * g (u / Real.log T) := by
    unfold test g
    rw [mul_assoc, ← Complex.exp_add]
    have heq : -Complex.I * (u:ℂ) * ((v / cT T : ℝ):ℂ) + Complex.I * (r:ℂ) * (u:ℂ) =
        ↑(-2 * Real.pi * (u / Real.log T) * (v - cT T*r)) * Complex.I := by
      unfold cT
      push_cast
      have hLc : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      field_simp [hLc, hπc]
      <;> ring
    rw [heq]
    ring
  rw [paperFT]
  simp_rw [hu]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hL, Complex.real_smul,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  change (∫ x : ℝ, Complex.exp _ * transform K x) = _
  rw [show (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * (v - cT T*r)) * Complex.I) * transform K x) =
      𝓕 (transform K) (v - cT T*r) by rw [Real.fourier_real_eq_integral_exp_smul]; rfl]
  rw [← neg_neg (v-cT T*r), ← Real.fourierInv_eq_fourier_neg]
  have hinv := hi.fourierInv_fourier_eq (htf.integrable_of_hasCompactSupport htc)
    (hc.continuousAt (x := -(v-cT T*r)))
  simpa only [neg_neg, transform] using hinv.trans (congrArg Complex.ofReal (he (v-cT T*r)))

/-- Positive real part ensures that the archimedean factor does not vanish. -/
theorem gamma_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    χ.gammaFactor z ≠ 0 := by
  unfold DirichletCharacter.gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hz
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private theorem invGamma_analytic {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) :
    AnalyticAt ℂ (fun w => (χ.gammaFactor w)⁻¹) z := by
  by_cases he : χ.Even
  · simpa [DirichletCharacter.gammaFactor, he] using Complex.differentiable_Gammaℝ_inv.analyticAt z
  · simpa [DirichletCharacter.gammaFactor, he, Function.comp_def] using
      (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)).analyticAt z

variable {q J : ℕ} [NeZero q]

/-- The nonprincipal completed function has exactly the same order as the ordinary
component anywhere in the right half-plane, including a possible central root. -/
theorem completed_order (d : Family q J) (j : Fin J) {z : ℂ} (hz : 0 < z.re) :
    analyticOrderAt (d.χ j).completedLFunction z = analyticOrderAt (d.χ j).LFunction z := by
  have hnq : q ≠ 1 := ne_of_gt d.conductor_gt_one
  have hfun : (d.χ j).LFunction = (d.χ j).completedLFunction *
      (fun w => ((d.χ j).gammaFactor w)⁻¹) := by
    funext w
    exact (d.χ j).LFunction_eq_completed_div_gammaFactor w (Or.inr hnq)
  rw [hfun, analyticOrderAt_mul
    ((DirichletCharacter.differentiable_completedLFunction (d.nonprincipal j)).analyticAt z)
    (invGamma_analytic _ _),
    (invGamma_analytic _ _).analyticOrderAt_eq_zero.mpr (inv_ne_zero (gamma_ne_zero _ hz)), add_zero]

theorem gammaOf_eq_im (d : Family q J) (h : ComponentGRH d) (j : Fin J) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) (hz : (d.χ j).LFunction z = 0) :
    (z - 1/2) / Complex.I = (z.im : ℂ) := by
  apply (div_eq_iff (by simp)).mpr
  apply Complex.ext <;> simp [h j z h0 h1 hz]

/-- Finite portion of the completed-function zero sum in the paper frequency
convention. Separate positive/negative reflection is never used. -/
def completedWindow (d : Family q J) (j : Fin J) (K : ℝ → ℝ) (T v : ℝ) : ℂ :=
  ∑ z ∈ (zeros_finite d j T).toFinset,
    ((analyticOrderAt (d.χ j).completedLFunction z).toNat : ℂ) *
      paperFT (test K T v) ((z - 1/2)/Complex.I)

theorem completedWindow_eq_actualD (d : Family q J) (h : ComponentGRH d)
    (j : Fin J) (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    {a T : ℝ} (hT : 1 < T) (hs : tsupport (transform K) ⊆ Ioo (-a) a) (v : ℝ) :
    completedWindow d j K T v = (actualD d j K T v : ℂ) := by
  classical
  unfold completedWindow actualD
  push_cast
  refine Finset.sum_congr rfl (fun z hz => ?_)
  have hmem : z ∈ zeros d j T := (zeros_finite d j T).mem_toFinset.mp hz
  rw [completed_order d j hmem.1, gammaOf_eq_im d h j hmem.1 hmem.2.1 hmem.2.2.2.2,
    paperFT_test_real K he hT hs v _]

end W3Actual
