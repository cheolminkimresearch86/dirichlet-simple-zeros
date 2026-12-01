module

public import SelectedAnalysis.FiniteWindows
public import SelectedAnalysis.W2A2A3
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace W2ComponentCount
open SelectedEnergy.Analytic W2FourierActual W2Polynomial W2Calls W2Window

variable {q J : ℕ} [NeZero q]

def zeros (d : Family q J) (j : Fin J) (T : ℝ) : Set ℂ :=
  {z | 0<z.re ∧ z.re<1 ∧ T<z.im ∧ z.im≤2*T ∧ (d.χ j).LFunction z=0}

private theorem analytic (d : Family q J) (j : Fin J) (z : ℂ) :
    AnalyticAt ℂ (d.χ j).LFunction z :=
  (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z

private theorem nonzero (d : Family q J) (j : Fin J) : (d.χ j).LFunction 2 ≠ 0 :=
  (d.χ j).LFunction_ne_zero_of_one_le_re (Or.inl (d.nonprincipal j)) (by norm_num)

theorem order_finite (d : Family q J) (j : Fin J) (z : ℂ) : ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z).order ≠ ⊤ := by
  change (analytic d j z).order ≠ ⊤
  intro h
  have ha : AnalyticOnNhd ℂ (d.χ j).LFunction univ := fun w _ => analytic d j w
  have hz := (analytic d j z).order_eq_top_iff.mp h
  apply nonzero d j
  exact (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z)
    (hz.filter_mono nhdsWithin_le_nhds).frequently) (mem_univ _)

theorem zeros_finite (d : Family q J) (j : Fin J) (T : ℝ) : (zeros d j T).Finite := by
  by_contra h
  have hi : (zeros d j T).Infinite := h
  let R := 1+2*|T|
  have sub : zeros d j T ⊆ Metric.closedBall (0:ℂ) R := by
    rintro z ⟨h1,h2,h3,h4,_⟩
    have hT : 0<T := by linarith
    change dist z 0 ≤ R
    rw [dist_zero_right]
    have hh := z.norm_le_abs_re_add_abs_im
    rw [abs_of_pos h1,abs_of_pos (hT.trans h3)] at hh
    dsimp [R]
    linarith [le_abs_self T]
  obtain ⟨x,_,hx⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall (0:ℂ) R) sub
  have hf : ∃ᶠ y in 𝓝[≠] x,(d.χ j).LFunction y = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hx).mono fun y hy => ⟨hy.2.2.2.2.2,hy.1⟩
  have ha : AnalyticOnNhd ℂ (d.χ j).LFunction univ := fun w _ => analytic d j w
  exact nonzero d j ((ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hf)
    (mem_univ _))

/-- Every root of the primitive component in the open critical strip is
included with its true analytic multiplicity, on T < Im z ≤ 2 T. -/
def actualD (d : Family q J) (j : Fin J) (K : ℝ→ℝ) (T v : ℝ) : ℝ :=
  ∑ z ∈ (zeros_finite d j T).toFinset, (((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z).order.toNat:ℝ)*K (v-W2Coeff.cT T*z.im)

theorem on_line (d : Family q J) (h : ComponentGRH d) {j : Fin J} {T : ℝ} {z : ℂ}
    (hz : z∈zeros d j T) : z.re = 1/2 := h j z hz.1 hz.2.1 hz.2.2.2.2

theorem actual_cont (d : Family q J) (j : Fin J) {K : ℝ→ℝ} (hk : Continuous K) (T : ℝ) :
    Continuous (actualD d j K T) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (hk.comp (continuous_id.sub continuous_const)))

theorem actual_nonneg (d : Family q J) (j : Fin J) {K : ℝ→ℝ} (hk : ∀x,0≤K x) (T v : ℝ) :
    0 ≤ actualD d j K T v := Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hk _))

theorem fourier_mass_one (H : SchwartzMap ℝ ℝ) (hm : (∫ x:ℝ,H x)=1) : (transform H 0).re=1 := by
  unfold transform
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,integral_complex_ofReal,
    Complex.ofReal_re,hm]

/-- Family specialization of A2 and A3; the original structural conditions on
characters are carried by d, without any stronger GRH premise. -/
theorem family_moments (d : Family q J) (j : Fin J) (K : SchwartzMap ℝ ℝ)
    (he : Function.Even (K : ℝ→ℝ)) {a : ℝ} (h0 : 0<a) (h1 : a<1)
    (hs : tsupport (transform K) ⊆ Ioo (-a) a) (P : MvPolynomial (Fin J) ℝ) :
    let f := fun T v => MvPolynomial.eval (heightU d.χ T v) P
    let b := D (d.χ j) (fourierWeight K) a
    let C := (transform K 0).re^2+2*∫ u in (0:ℝ)..a,u*‖transform K u‖^2
    let G := ∫ x : Fin J→ℝ,MvPolynomial.eval x P ∂W2GaussianProjection.std J
    Tendsto (fun T => ∫v, f T v*(b T v)^2 ∂mu T) atTop (𝓝 (C*G)) ∧
    Tendsto (fun T => ∫v, f T v*b T v ∂mu T) atTop (𝓝 ((transform K 0).re*G)) :=
  W2A2A3.A2_A3 d.χ d.distinct j K he h0 h1 hs P

end W2ComponentCount
