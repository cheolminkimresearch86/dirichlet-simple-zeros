module

public import SelectedAnalysis.W4CosTransform
public import SelectedAnalysis.W4Cost
public import SelectedAnalysis.W4FourSmooth
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter FourierTransform W4Four
open scoped Topology Convolution
namespace W4Cos

def pair (a v : ℝ) := (invR (density a) v)^2

theorem K0_eq (a : ℝ) : K0 a = invR (g a) := rfl

theorem pair_eq_fourier (a v : ℝ) :
    ((pair a v : ℝ) : ℂ) = W2FourierActual.transform (density a) v ^ 2 := by
  rw [pair, Complex.ofReal_pow]
  exact congrArg (fun z : ℂ => z^2) (congrFun ((lift_inv _ (density_even a)).trans
      (even_inv_eq _ (density_even a))) v)

theorem pair_nonneg (a v : ℝ) : 0 ≤ pair a v := sq_nonneg _

theorem pair_cont (a : ℝ) : Continuous (pair a) := (continuous_inv _ (density_int a)).pow 2

theorem pair_zero {a : ℝ} (ha : 0<a) : pair a 0 = 1 := by
  rw [pair,invR,Real.fourierInv_eq_fourier_neg,neg_zero,Real.fourier_real_eq_integral_exp_smul]
  simp [liftR,integral_complex_ofReal,density_mass ha]

theorem inverse_Q (a v : ℝ) : invR (Q a) v = pair a v := by
  change invR (convR (density a) (density a)) v = _
  rw [inv_conv _ _ (density_int a) (density_int a) (density_even a) (density_even a),pair,pow_two]

theorem transform_K0_of_integrable {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) :
    W2FourierActual.transform (K0 a) = liftR (g a) := by
  have lift := lift_inv (g a) (g_even a)
  change 𝓕 (liftR (invR (g a))) = _
  rw [lift]
  apply Continuous.fourier_fourierInv_eq (Complex.continuous_ofReal.comp (g_cont ha)) (g_int ha).ofReal
  change Integrable (𝓕 (liftR (g a)))
  rw [←even_inv_eq _ (g_even a), ←lift]
  exact hK.ofReal

private theorem transform_convolution {F : ℝ → ℝ} (hF : Integrable F) (t : ℝ) :
    W2FourierActual.transform (convR F F) t = (W2FourierActual.transform F t)^2 := by
  change 𝓕 (liftR (convR F F)) t = _
  rw [lift_conv, Real.fourier_mul_convolution_eq (f₁:=liftR F) (f₂:=liftR F) hF.ofReal hF.ofReal,pow_two]
  rfl

private theorem inv_of_transform {F G : ℝ → ℝ} (cf : Continuous F) (fi : Integrable F)
    (gi : Integrable G) (fg : W2FourierActual.transform F = liftR G) : F = invR G := by
  have h1 : Integrable (liftR F) := fi.ofReal
  have h2 : Integrable (𝓕 (liftR F)) := by change Integrable (W2FourierActual.transform F); rw [fg]; exact gi.ofReal
  have hc : Continuous (liftR F) := Complex.continuous_ofReal.comp cf
  have he := hc.fourierInv_fourier_eq h1 h2
  change 𝓕⁻ (W2FourierActual.transform F) = liftR F at he
  rw [fg] at he
  exact funext fun v => (congrArg Complex.re (congrFun he v)).symm

private theorem K0_bdd (a : ℝ) : BddAbove (Set.range (fun x => ‖K0 a x‖)) := by
  refine ⟨∫ u, |g a u|, ?_⟩
  intro t ht
  rcases ht with ⟨v, hv⟩
  change |K0 a v| = t at hv
  rw [←hv]
  exact K0_abs_le a v

private theorem K0_conv_cont {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) :
    Continuous (convR (K0 a) (K0 a)) :=
  (K0_bdd a).continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hK (K0_continuous ha)

private theorem K0_conv_int {a : ℝ} (hK : Integrable (K0 a)) :
    Integrable (convR (K0 a) (K0 a)) :=
  hK.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK

private theorem Q_int (a : ℝ) : Integrable (Q a) := by
  change Integrable (convR (density a) (density a))
  exact (density_int a).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (density_int a)

private theorem K0_conv_hat {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) :
    W2FourierActual.transform (convR (K0 a) (K0 a)) = liftR (Q a) := by
  funext x
  exact (transform_convolution hK x).trans ((congrArg (fun z : ℂ => z^2)
    (congrFun (transform_K0_of_integrable ha hK) x)).trans (by
      change (↑(g a x) : ℂ)^2 = ↑(Q a x)
      rw [←Complex.ofReal_pow,g,Real.sq_sqrt (Q_nonneg ha x)]))

theorem K0_convolution_of_integrable {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) :
    convR (K0 a) (K0 a) = pair a :=
  (inv_of_transform (F:=convR (K0 a) (K0 a)) (G:=Q a)
     (K0_conv_cont ha hK) (K0_conv_int hK) (Q_int a) (K0_conv_hat ha hK)).trans
       (funext (inverse_Q a))

theorem pair_gram_of_integrable {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) (x y : ℝ) :
    (∫ v, K0 a (v-x)*K0 a (v-y)) = pair a (x-y) := by
  rw [←K0_convolution_of_integrable ha hK]
  change (∫ v, K0 a (v-x)*K0 a (v-y)) = ∫ t, K0 a t * K0 a (x-y-t)
  rw [←integral_sub_left_eq_self (fun t => K0 a t * K0 a (x-y-t)) volume x]
  apply integral_congr_ae
  filter_upwards with v
  rw [show x-y-(x-v) = v-y by ring,show x-v = -(v-x) by ring,K0_even]

theorem array_gram_of_integrable {M : ℕ} (s : Finset (Fin M)) (x : Fin M → ℝ)
    {a : ℝ} (ha : 0<a) (hK : Integrable (K0 a)) (h2 : MemLp (K0 a) 2 volume) :
    (∫ v, (∑ i ∈ s, K0 a (v-x i))^2) = ∑ i ∈ s, ∑ j ∈ s, pair a (x i-x j) := by
  rw [W2Boundary.finite_gram s x _ h2]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change (∫v, K0 a v*K0 a (v+(x i-x j))) = _
  have hx := pair_gram_of_integrable ha hK 0 (x j-x i)
  rw [zero_sub,neg_sub] at hx
  simpa only [sub_zero,sub_sub_eq_add_sub,add_sub_assoc] using hx

end W4Cos
