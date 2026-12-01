module

public import W10CGLWave
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

public section

noncomputable section
open Filter Polynomial Real MeasureTheory
open scoped SchwartzMap Topology Polynomial ZeroAtInfty ContDiff
namespace W10CGLSchwartz
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem monomial_bound {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |x|^n * exp (-b*x^2) ≤ M := by
  let f : C₀(ℝ,ℝ) :=
    ⟨⟨fun x => |x|^n * exp (-b*x^2), by fun_prop⟩,
      by simpa only [Real.rpow_natCast] using
        tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb (n : ℝ)⟩
  exact ⟨‖f.toBCF‖, f.toBCF.apply_le_norm⟩

private theorem polynomial_bound {b : ℝ} (hb : 0 < b) (p : ℝ[X]) (k : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |x|^k * |p.eval x| * exp (-b*x^2) ≤ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M,hM⟩ := hp
    obtain ⟨N,hN⟩ := hq
    refine ⟨M+N, fun x => ?_⟩
    rw [Polynomial.eval_add]
    calc
      _ ≤ |x|^k * (|p.eval x| + |q.eval x|) * exp (-b*x^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)) (exp_pos _).le
      _ = _ := by rw [mul_add, add_mul]
      _ ≤ _ := add_le_add (hM x) (hN x)
  | monomial n c =>
    obtain ⟨M,hM⟩ := monomial_bound hb (k+n)
    refine ⟨|c| * M, fun x => ?_⟩
    simpa [Polynomial.eval_monomial,abs_mul,abs_pow,pow_add,mul_comm,mul_assoc,mul_left_comm] using
      mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)

def wave (b : ℝ) (p : ℝ[X]) (x : ℝ) := p.eval x * exp (-b*x^2)

private theorem deriv_wave (b : ℝ) (p : ℝ[X]) :
    deriv (wave b p) = wave b (p.derivative - C (2*b)*X*p) := by
  funext x
  have hx : HasDerivAt (fun y : ℝ => -b*y^2) (-b*(2*x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_mul (-b)
  have h := ((p.hasDerivAt x).mul hx.exp).deriv
  change deriv (fun x : ℝ => p.eval x * exp (-b*x^2)) x = _
  calc
    _ = _ := h
    _ = _ := by simp [wave]; ring


private theorem iterated_wave (b : ℝ) (p : ℝ[X]) (n : ℕ) :
    ∃ q : ℝ[X], iteratedDeriv n (wave b p) = wave b q := by
  induction n with
  | zero => exact ⟨p,iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,by rw [iteratedDeriv_succ,h,deriv_wave]⟩

def polyGaussian (b : ℝ) (hb : 0 < b) (p : ℝ[X]) : 𝓢(ℝ,ℝ) where
  toFun := wave b p
  smooth' := by
    apply ContDiff.mul _ (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => exp (-b*x^2)))
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using (p.contDiff_aeval (𝕜 := ℝ) ∞)
  decay' k n := by
    obtain ⟨q,hq⟩ := iterated_wave b p n
    obtain ⟨M,hM⟩ := polynomial_bound hb q k
    refine ⟨M,fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hq]
    simpa only [wave,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_assoc] using hM x

private def realPoly : List ℤ → ℝ[X]
  | [] => 0
  | a::as => C (a:ℝ) + X * realPoly as

private theorem eval_realPoly (l : List ℤ) (z : ℝ) :
    (realPoly l).eval z = W8Bernstein.eval l z := by
  induction l with
  | nil => simp [realPoly,W8Bernstein.eval]
  | cons a l ih => simp [realPoly,W8Bernstein.eval,ih]

open W10CGL

/-- The exact spectrum as a real Schwartz function. -/
def spectrumSchwartz : 𝓢(ℝ,ℝ) :=
  let z : ℝ[X] := C cutoff * X^2
  let scalar := Real.sqrt ((2*cutoff)/(2*π)) / (Q 0) / (PDen:ℝ)
  polyGaussian cutoff cutoff_pos (C scalar * (C cutoff-z) * (realPoly PCoeffs).comp z)

theorem spectrumSchwartz_eq : (spectrumSchwartz : ℝ → ℝ) = W10CGL.spectrum := by
  funext u
  change wave _ _ u = _
  simp only [wave,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,eval_realPoly,
    W10CGL.spectrum, certifiedSpectrum, W8Cost.profile,costPoly,P]
  rw [show 2 * cutoff * u^2 / 2 = cutoff*u^2 by ring,
    show -(2 * cutoff * u^2)/2 = -cutoff*u^2 by ring]
  ring

/-- The physical CGL witness is an even Schwartz test. -/
def physical : 𝓢(ℝ,ℝ) := W10EPFour.inverse spectrumSchwartz

theorem physical_eq : (physical : ℝ → ℝ) = W10EPFour.invR W10CGL.spectrum := by
  rw [physical,W10EPFour.inverse_eq,spectrumSchwartz_eq]

theorem physical_even : Function.Even (physical : ℝ → ℝ) :=
  W10EPFour.inverse_even _ (by rw [spectrumSchwartz_eq]; exact spectrum_even)

theorem physical_transform : W10EPFour.transform physical = W10EPFour.liftR W10CGL.spectrum := by
  rw [physical,W10EPFour.transform_inverse _ (by rw [spectrumSchwartz_eq]; exact spectrum_even),
    spectrumSchwartz_eq]

end W10CGLSchwartz
