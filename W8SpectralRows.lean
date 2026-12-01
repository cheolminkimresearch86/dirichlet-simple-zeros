module

public import W7Limits

@[expose] public section

noncomputable section
open Filter MeasureTheory Real Set SelectedEnergy.Analytic W4Four
open scoped Topology

namespace W8SpectralRows

/-- Nonnegative spectral weight of every ordered occurrence pair in a fixed list. -/
def spectralWeight (l : List ℝ) (c u : ℝ) : ℝ :=
  (∑ i : Fin l.length, Real.cos (2 * π * u * (c*l[i.val])))^2 +
  (∑ i : Fin l.length, Real.sin (2 * π * u * (c*l[i.val])))^2

theorem weight_nonneg (l : List ℝ) (c u : ℝ) : 0 ≤ spectralWeight l c u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem inv_cos (w : ℝ → ℝ) (hw : Continuous w) (hi : Integrable w) (v : ℝ) :
    invR w v = ∫ u, Real.cos (2 * π * u * v) * w u := by
  let f := fun u : ℝ => Complex.exp ((↑(-2*π*u*(-v) : ℝ) : ℂ) * Complex.I) * (w u : ℂ)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have hfi : Integrable f := by
    apply hi.norm.mono' cf.aestronglyMeasurable
    filter_upwards with u
    simp [f, Complex.norm_exp]
  rw [invR, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  change RCLike.re (∫ u, f u) = _
  rw [←integral_re hfi]
  apply integral_congr_ae
  filter_upwards with u
  change (Complex.exp _ * (w u : ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  rw [show -2 * π * u * -v = 2 * π * u * v by ring]

private theorem integrable_cos_weight (w : ℝ → ℝ) (hi : Integrable w) (v : ℝ) :
    Integrable (fun u => Real.cos (2*π*u*v) * w u) :=
  hi.bdd_mul (c:=1) (by fun_prop) (Filter.Eventually.of_forall fun u =>
    by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2*π*u*v))

private theorem sum_diff (l : List ℝ) (c u : ℝ) :
    (∑ i : Fin l.length, ∑ j : Fin l.length,
      Real.cos (2 * π * u * (c*l[i.val] - c*l[j.val]))) = spectralWeight l c u := by
  simp_rw [mul_sub,Real.cos_sub,Finset.sum_add_distrib]
  simp only [spectralWeight, sq, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

/-- Fourier inversion on the actual finite row; repeated entries retain their indices. -/
theorem row_identity (w : ℝ → ℝ) (hw : Continuous w) (hi : Integrable w) (l : List ℝ) (c : ℝ) :
    W4Row.pairCost l (invR w) c = ∫ u, spectralWeight l c u * w u := by
  unfold W4Row.pairCost
  simp_rw [inv_cos w hw hi]
  have inn (i : Fin l.length) :
      (∑ j : Fin l.length, ∫ u, Real.cos (2*π*u*(c*l[i.val]-c*l[j.val])) * w u)
      = ∫ u, ∑ j : Fin l.length, Real.cos (2*π*u*(c*l[i.val]-c*l[j.val])) * w u := by
    rw [integral_finsetSum]; exact fun j _ => integrable_cos_weight w hi _
  simp_rw [inn]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with u
    simp_rw [←Finset.sum_mul]
    rw [sum_diff]
  · intro i _
    exact integrable_finsetSum _ fun j _ => integrable_cos_weight w hi _

theorem weight_integrable (w : ℝ → ℝ) (hi : Integrable w) (l : List ℝ) (c : ℝ) :
    Integrable (fun u => spectralWeight l c u * w u) := by
  simp_rw [←sum_diff, Finset.sum_mul]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_cos_weight w hi _

theorem energy_le {q J : ℕ} [NeZero q] (d : Family q J) (j₀ : Fin J)
    {w g : ℝ → ℝ} (cw : Continuous w) (iw : Integrable w)
    (cg : Continuous g) (ig : Integrable g) (h : ∀ u, w u ≤ g u) (T R : ℝ) :
    W7Limits.E d j₀ (invR w) T R ≤ W7Limits.E d j₀ (invR g) T R := by
  apply Finset.sum_le_sum
  intro j _
  unfold W4WindowBudgets.componentEnergy
  apply Finset.sum_le_sum
  intro i _
  rw [row_identity w cw iw, row_identity g cg ig]
  apply integral_mono (weight_integrable w iw _ _) (weight_integrable g ig _ _)
  intro u
  exact mul_le_mul_of_nonneg_left (h u) (weight_nonneg _ _ _)

end W8SpectralRows
