module

public import SelectedAnalysis.OriginalStatement
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.LSeries.Injectivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Set SelectedEnergy.Analytic
open scoped Topology
namespace W3Log

theorem component_ne_zero_right {q J : ℕ} [NeZero q] (d : Family q J)
    (hGRH : ComponentGRH d) (j : Fin J) {s : ℂ} (hs : 1/2 < s.re) :
    (d.χ j).LFunction s ≠ 0 := by
  by_cases h : 1 ≤ s.re
  · exact (d.χ j).LFunction_ne_zero_of_one_le_re (.inl (d.nonprincipal j)) h
  · intro hz
    exact hs.ne' (hGRH j s (by linarith) (lt_of_not_ge h) hz)

/-- Differentiating the log modulus via the positive norm squared avoids any branch of
the complex logarithm, including on the negative real axis. -/
private theorem deriv_log_modulus {f : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hf : HasDerivAt f w x) (hn : f x ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (w/f x).re x := by
  have h := (hf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2
  have eqn : (fun u => Real.log ‖f u‖) = (fun u => Real.log (‖f u‖^2)/2) := by
    funext u
    rw [Real.log_pow]
    ring
  rw [eqn]
  convert h using 1
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp
  ring

def horizontal (σ t : ℝ) : ℂ := (σ:ℂ)+(t:ℂ)*Complex.I

theorem horizontal_fundamental {q J : ℕ} [NeZero q] (d : Family q J)
    (hGRH : ComponentGRH d) (j : Fin J) {a b : ℝ} (ha : 1/2<a) (hab : a≤b) (t : ℝ) :
    (∫ σ in a..b, (deriv (d.χ j).LFunction (horizontal σ t) /
                      (d.χ j).LFunction (horizontal σ t)).re) =
      Real.log ‖(d.χ j).LFunction (horizontal b t)‖ -
      Real.log ‖(d.χ j).LFunction (horizontal a t)‖ := by
  let χ := d.χ j
  have hd := χ.differentiable_LFunction (d.nonprincipal j)
  have hz (s : ℝ) (hs : s∈uIcc a b) : χ.LFunction (horizontal s t) ≠ 0 := by
    rw [uIcc_of_le hab] at hs
    apply component_ne_zero_right d hGRH j
    simpa [horizontal] using ha.trans_le hs.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => Real.log ‖χ.LFunction (horizontal s t)‖)
  · intro s hs
    apply deriv_log_modulus (f:=fun y : ℝ => χ.LFunction (horizontal y t))
      (w:=deriv χ.LFunction (horizontal s t)) _ (hz s hs)
    exact ((hd (horizontal s t)).hasDerivAt.comp_add_const (s:ℂ) ((t:ℂ)*Complex.I)).comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    apply Complex.continuous_re.comp_continuousOn
    have hc : Continuous (fun s : ℝ => horizontal s t) := by unfold horizontal; fun_prop
    exact (((hd.deriv.continuous).comp hc).continuousOn.div
      ((hd.continuous.comp hc).continuousOn) hz)

/-- The boundary at the right end of the horizontal integration path has log modulus
zero in the limit.  The fixed imaginary twist is absorbed into the coefficients. -/
theorem horizontal_limit_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Tendsto (fun σ : ℝ => χ.LFunction (horizontal σ t)) atTop (𝓝 1) := by
  let g := fun n : ℕ => χ n / (n:ℂ)^((t:ℂ)*Complex.I)
  have terms (σ : ℝ) (n : ℕ) : LSeries.term g (σ:ℂ) n =
      LSeries.term (fun n : ℕ => χ n) (horizontal σ t) n := by
    by_cases hn : n=0
    · simp [hn,LSeries.term]
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    rw [horizontal,Complex.cpow_add _ _ (by exact_mod_cast hn)]
    dsimp [g]
    ring
  have hab : LSeries.abscissaOfAbsConv g < ⊤ := by
    have hconv := χ.LSeriesSummable_of_one_lt_re (s:=horizontal 2 t) (by simp [horizontal])
    have : LSeriesSummable g (2:ℂ) := by
      simpa only [LSeriesSummable,Complex.ofReal_ofNat] using hconv.congr (fun n => (terms 2 n).symm)
    exact this.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h := LSeries.tendsto_atTop hab
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with σ hσ
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa [horizontal] using hσ)]
  exact tsum_congr (terms σ)

/-- The sign at the endpoint is fixed: integrating minus L'/L from a>1/2
towards positive infinity recovers the positive log modulus at a. This is
convergence of the finite truncations, independent of a Bochner integrability claim. -/
theorem horizontal_recovery {q J : ℕ} [NeZero q] (d : Family q J)
    (hGRH : ComponentGRH d) (j : Fin J) {a : ℝ} (ha : 1/2<a) (t : ℝ) :
    Tendsto (fun b : ℝ => ∫ σ in a..b,
      -(deriv (d.χ j).LFunction (horizontal σ t) / (d.χ j).LFunction (horizontal σ t)).re)
      atTop (𝓝 (Real.log ‖(d.χ j).LFunction (horizontal a t)‖)) := by
  have hl := ((Real.continuousAt_log (show ‖(1:ℂ)‖ ≠ 0 by simp)).tendsto.comp
    (horizontal_limit_one (d.χ j) t).norm)
  have h := (tendsto_const_nhds (x:=Real.log ‖(d.χ j).LFunction (horizontal a t)‖)).sub hl
  simp only [norm_one,Real.log_one,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  rw [intervalIntegral.integral_neg, horizontal_fundamental d hGRH j ha hab t]
  simp only [Function.comp_apply,neg_sub]

end W3Log
