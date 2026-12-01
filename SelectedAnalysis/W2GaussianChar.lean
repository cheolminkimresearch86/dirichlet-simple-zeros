module

public import SelectedAnalysis.W2Characteristic
public import SelectedAnalysis.W2SquareLaw

public section

noncomputable section
open MeasureTheory Filter Complex W2Polarization W2GaussianProjection
open scoped Topology NNReal ENNReal
namespace W2Characteristic

/-- Directional convergence for arbitrary finite positive laws with the
actual scalar Gaussian moment profile, including zero limiting mass. -/
theorem gaussian_directions {ι : Type*} {l : Filter ι} {J : ℕ} (μ : ι → FiniteMeasure (Fin J → ℝ))
    (c : ℝ≥0) (u : Fin J → ℝ)
    (hi : ∀ t n, Integrable (fun x => projection u x ^ n) (μ t : Measure _))
    (hm : ∀ n, Tendsto (fun t => ∫ x, projection u x^n ∂(μ t : Measure _)) l
      (𝓝 ((c:ℝ) * ∫ x, x^n ∂ProbabilityTheory.gaussianReal 0 (variance u)))) :
    Tendsto (fun t => characteristic (μ t : Measure _) (projection u)) l
      (𝓝 (characteristic (c • std J) (projection u))) := by
  have heq (n : ℕ) : moment (c • std J) (projection u) n =
      (c:ℝ) * ∫ x, x^n ∂ProbabilityTheory.gaussianReal 0 (variance u) := by
    rw [moment, integral_smul_nnreal_measure, projection_moment]
    rfl
  refine char_of_moments (l:=l) (fun t : ι => (μ t : Measure (Fin J→ℝ))) (c • std J)
    (projection u) (projection u) (projection_cont u).measurable
    (projection_cont u).measurable hi (fun n => (projection_integrable u n).smul_measure ENNReal.coe_ne_top) ?_ ?_
  · intro n
    rw [heq]
    exact hm n
  · simp_rw [heq,mul_div_assoc]
    simpa using (gaussian_tail (variance u)).const_mul (c:ℝ)

theorem square_char {q J : ℕ} [NeZero q] (χ : Fin J→DirichletCharacter ℂ q)
    (hχ : Function.Injective χ) (ψ : DirichletCharacter ℂ q) (K : ℝ→ℝ)
    {a : ℝ} (ha0 : 0<a) (ha : a<1) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (u : Fin J→ℝ) :
    Tendsto (fun T => characteristic (W2Window.squareLaw χ ψ K a T : Measure _) (projection u)) atTop
      (𝓝 (characteristic ((W2Window.energy K a).toNNReal • std J) (projection u))) := by
  have hn : 0≤W2Window.energy K a := ge_of_tendsto (W2Window.square_mass ψ K hk hc ha0 ha)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
  apply gaussian_directions _ _ u (fun T n => W2Window.squareLaw_integrable χ ψ K a T ((projection_cont _).pow _))
  intro n
  rw [Real.coe_toNNReal _ hn]
  exact W2Window.squareLaw_projection χ hχ ψ K ha0 ha hk hc u n

end W2Characteristic
