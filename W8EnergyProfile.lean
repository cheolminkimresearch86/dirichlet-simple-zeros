module

public import W8Energy

@[expose] public section

noncomputable section

open Set MeasureTheory FourierTransform W4Four W2Boundary SelectedEnergy.Analytic

namespace W8EnergyProfile

/-- The real Schwartz inverse of an even real frequency profile. -/
def inverse (g : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  (𝓕⁻ (g.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM

theorem inverse_eq (g : SchwartzMap ℝ ℝ) : (inverse g : ℝ → ℝ) = invR g := by
  funext x
  change ((𝓕⁻ (g.postcompCLM Complex.ofRealCLM)) x).re = _
  rw [SchwartzMap.fourierInv_coe]
  rfl

theorem inverse_even (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ)) :
    Function.Even (inverse g : ℝ → ℝ) := by
  rw [inverse_eq]
  exact even_inv g he

theorem transform_inverse (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ)) :
    W2FourierActual.transform (inverse g) = liftR g := by
  let S := g.postcompCLM Complex.ofRealCLM
  have eq : liftR (inverse g) = ((𝓕⁻ S : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [inverse_eq,SchwartzMap.fourierInv_coe S]
    exact lift_inv _ he
  change 𝓕 (liftR (inverse g)) = _
  rw [eq, ←SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl

/-- The row Gram kernel is the inverse of the square of the *frequency* test. -/
theorem gram_inverse (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ)) :
    gramKernel (inverse g) = invR (fun u => g u ^ 2) := by
  let K := inverse g
  have hK : Function.Even (K : ℝ → ℝ) := inverse_even g he
  have hgram : gramKernel K = convR K K := by
    funext d
    change (∫ v, K v * K (v+d)) = ∫ v, K v * K (d-v)
    rw [← integral_neg_eq_self (fun v : ℝ => K v * K (d-v)) volume]
    apply integral_congr_ae
    filter_upwards with x
    rw [hK x,sub_neg_eq_add,add_comm d x]
  have hKc : Continuous (convR K K) := by
    have hb : BddAbove (Set.range fun x => ‖K x‖) :=
      ⟨SchwartzMap.seminorm ℝ 0 0 K,fun _ ⟨x,hx⟩ => hx ▸ K.norm_le_seminorm ℝ x⟩
    exact hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      K.integrable K.continuous
  have hKi : Integrable (convR K K) := K.integrable.integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) K.integrable
  have hhat : 𝓕 (liftR (convR K K)) = liftR (fun x => g x ^ 2) := by
    rw [lift_conv]
    funext y
    rw [Real.fourier_mul_convolution_eq (f₁:=liftR K) (f₂:=liftR K)
      K.integrable.ofReal K.integrable.ofReal]
    change W2FourierActual.transform K y * W2FourierActual.transform K y = ↑(g y ^ 2)
    rw [transform_inverse g he]
    simp [liftR,pow_two]
  have hsq : Integrable (fun x => g x ^ 2) := (g.memLp 2).integrable_sq
  have hi : Integrable (𝓕 (liftR (convR K K))) := hhat ▸ hsq.ofReal
  have eq := (Complex.continuous_ofReal.comp hKc).fourierInv_fourier_eq hKi.ofReal hi
  change 𝓕⁻ (𝓕 (liftR (convR K K))) = liftR (convR K K) at eq
  rw [hhat] at eq
  rw [hgram]
  exact funext fun x => (congrArg Complex.re (congrFun eq x)).symm

/-- Same occurrence array, count, block and square spectrum limits for every fixed even
strictly subunit-band Schwartz profile. -/
theorem square_budgets {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (j₀ : Fin J) (g : SchwartzMap ℝ ℝ) (he : Function.Even (g : ℝ → ℝ))
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (hs : tsupport (g : ℝ → ℝ) ⊆ Ioo (-b) b) :
    W7Limits.Budgets d j₀ (invR (fun u => g u ^ 2))
      (g 0 ^ 2 + 2 * ∫ u in (0:ℝ)..b, u * g u ^ 2) := by
  have hband : tsupport (W2FourierActual.transform (inverse g)) ⊆ Ioo (-b) b := by
    rw [transform_inverse g he]
    apply Set.Subset.trans _ hs
    apply closure_mono
    intro u hu hz
    exact hu (by simp [liftR,hz])
  have bud := W8Energy.schwartz_budgets d hg j₀ (inverse g) (inverse_even g he) hb hb1 hband
  simpa only [gram_inverse g he, W2SquareWinner.fourierEnergy, transform_inverse g he,
    liftR,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs] using bud

end W8EnergyProfile
