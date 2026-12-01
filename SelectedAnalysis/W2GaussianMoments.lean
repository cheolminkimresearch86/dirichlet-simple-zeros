module

public import SelectedAnalysis.GaussianDeterminate
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public section
set_option backward.isDefEq.respectTransparency false


open MeasureTheory ProbabilityTheory Set
namespace SelectedEnergy.W2GaussianMoments

private noncomputable def gf (v t : ℝ) := Real.exp (v*t^2/2)
private theorem smooth (v : ℝ) : ContDiff ℝ ⊤ (gf v) := by
  exact Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)
private theorem deriv_gf (v : ℝ) : deriv (gf v) = fun t => v*(t*gf v t) := by
  funext t
  have h := ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).exp
  simpa only [gf, Pi.pow_apply, id_eq] using! (show deriv (fun x : ℝ => Real.exp (v*x^2/2)) t = v*(t*Real.exp (v*t^2/2)) from h.deriv.trans (by simp; ring))

private theorem id_mul_jet (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => t*f t) = fun t =>
      t*iteratedDeriv (n+1) f t + (n+1:ℕ)*iteratedDeriv n f t := by
  induction n with
  | zero =>
    funext t
    simp only [zero_add, iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one, one_mul]
    have h := (hasDerivAt_id t).mul (hf.differentiable (by simp) t).hasDerivAt
    simpa [add_comm, Pi.mul_apply] using! h.deriv
  | succ n ih =>
    rw [iteratedDeriv_succ (n := n+1), ih]
    funext t
    have h1 := (hf.differentiable_iteratedDeriv (n+1) (by simp) t).hasDerivAt
    have h0 := (hf.differentiable_iteratedDeriv n (by simp) t).hasDerivAt
    have hd := ((hasDerivAt_id t).mul h1).add (h0.const_mul (↑(n+1:ℕ):ℝ))
    simp only [id_eq] at hd
    try simp only [Pi.add_apply, Pi.mul_apply, id_eq] at hd
    erw [hd.deriv]
    simp [iteratedDeriv_succ]
    ring

theorem mgf_jet (v : NNReal) (n : ℕ) :
    (∫ x : ℝ, x^n ∂(gaussianReal 0 v)) = iteratedDeriv n (fun t : ℝ => Real.exp ((v : ℝ)*t^2/2)) 0 := by
  change (∫ x : ℝ, x^n ∂(gaussianReal 0 v)) = iteratedDeriv n (gf v) 0
  let μ := gaussianReal 0 v
  have heq : mgf id μ = gf v := by
    funext t
    rw [mgf_gaussianReal (μ := 0) (v := v) ProbabilityTheory.HasLaw.id]
    simp [gf]
  have he (t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) μ := by
    have hh : 0 < mgf id μ t := by rw [heq]; exact Real.exp_pos _
    exact mgf_pos_iff.mp hh
  have hg : integrableExpSet id μ = univ := Set.eq_univ_of_forall he
  have h0 : 0 ∈ interior (integrableExpSet id μ) := by simp [hg]
  rw [← heq]
  exact (iteratedDeriv_mgf_zero h0 n).symm

private theorem recur (v : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (gf v) 0 = v * (n+1) * iteratedDeriv n (gf v) 0 := by
  rw [iteratedDeriv_succ' (n := n+1), deriv_gf,
    iteratedDeriv_const_mul_field v (fun t => t*gf v t),
    id_mul_jet _ (smooth v)]
  simp [mul_assoc]

theorem odd_moment (v : NNReal) (k : ℕ) :
    (∫ x : ℝ, x^(2*k+1) ∂(gaussianReal 0 v)) = 0 := by
  rw [mgf_jet]
  change iteratedDeriv (2*k+1) (gf v) 0 = 0
  induction k with
  | zero => simp [iteratedDeriv_one, deriv_gf]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, recur, ih, mul_zero]

private theorem even_factorial (v : ℝ) (k : ℕ) :
    iteratedDeriv (2*k) (gf v) 0 =
      ((2*k).factorial : ℝ) * v^k / (2^k * k.factorial) := by
  induction k with
  | zero => simp [gf]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, recur, ih, Nat.factorial_succ (2*k+1),
      Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ, pow_succ]
    push_cast
    field_simp
    <;> ring

theorem even_moment (v : NNReal) (k : ℕ) :
    (∫ x : ℝ, x^(2*k) ∂(gaussianReal 0 v)) =
      ((2*k).choose k : ℝ) / (2:ℝ)^(2*k) * k.factorial * (2*(v:ℝ))^k := by
  rw [mgf_jet]
  change iteratedDeriv (2*k) (gf v) 0 = _
  rw [even_factorial]
  have hn := Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)
  rw [show 2*k-k=k by omega] at hn
  have h : ((2*k).choose k:ℝ) * k.factorial * k.factorial = (2*k).factorial := by exact_mod_cast hn
  rw [← h, show 2*k=k+k by omega, pow_add, mul_pow]
  field_simp
  <;> ring

end SelectedEnergy.W2GaussianMoments
