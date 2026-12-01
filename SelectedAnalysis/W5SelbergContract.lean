module

public import SelectedAnalysis.W5SelbergTrivial
public import SelectedAnalysis.W3LogRemainder
public import SelectedAnalysis.W3ClassicalBridge

@[expose] public section

noncomputable section
open Filter Set MeasureTheory W3Log W3ZeroShell W2Coeff W2Window SelectedEnergy.Analytic
open scoped Topology
namespace W5Selberg

/-- Literal actual nontrivial-zero and parity-dependent trivial-zero terms of
CHS equation (2.1) with x=y=X(T); sigma and t are physical coordinates. -/
def nontrivTerm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    (T σ t : ℝ) (z : ℂ) : ℂ :=
  (mass d j z : ℂ) * smoothingKernel (X T) (z-horizontal σ t)
def trivTerm {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    (T σ t : ℝ) (n : ℕ) : ℂ :=
  smoothingKernel (X T) (horizontal (-(σ + (2*(n:ℝ) + (W3Gamma.parity (d.χ j) : ℝ)))) (-t))

/-- An OPEN production target, not an axiom and not the Selberg input.
This requests the source identity on exactly the ray and physical window needed.
No count of roots of the combination F or separate zero-density asymptotic appears. -/
def ChsIdentity {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ t ∈ Ioc T (2*T), ∀ σ ≥ 1/2+1/Real.log (X T),
    Summable (nontrivTerm d j T σ t) ∧
    (deriv (d.χ j).LFunction (horizontal σ t) / (d.χ j).LFunction (horizontal σ t)).re +
      derivativePolynomial (d.χ j) T t σ =
        (∑' z : ℂ, nontrivTerm d j T σ t z).re + (∑' n : ℕ, trivTerm d j T σ t n).re

theorem actual_triv_summable {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    {T σ t : ℝ} (hx : 2≤X T) (hσ : 0<σ) (ht : 0<t) :
    Summable (trivTerm d j T σ t) :=
  (trivial_series hx hσ (Nat.cast_nonneg (W3Gamma.parity (d.χ j))) ht).1

/-- Transfer from the literal CHS derivative identity to a signed integral over
the two zero collections, in the original normalization. The unbounded mean
estimate and an independent source of ChsIdentity remain separate obligations. -/
theorem horizontal_integral_of_chs {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) (hs : ChsIdentity d j) : ∀ᶠ T : ℝ in atTop,
    ∀ v : ℝ, v/cT T ∈ Ioc T (2*T) →
      Tendsto (fun b : ℝ =>
        ∫ σ in (1/2+1/Real.log (X T))..b,
          -((∑' z : ℂ, nontrivTerm d j T σ (v/cT T) z).re +
            (∑' n : ℕ, trivTerm d j T σ (v/cT T) n).re)) atTop
        (𝓝 (lineLog (d.χ j) (1/2+1/Real.log (X T)) T v - selbergPoly (d.χ j) T v)) := by
  filter_upwards [hs,W2Scales.X_atTop.eventually_gt_atTop 1] with T hident hx
  intro v hv
  let a := 1/2+1/Real.log (X T)
  let t := v/cT T
  let Z := fun σ => (deriv (d.χ j).LFunction (horizontal σ t) / (d.χ j).LFunction (horizontal σ t)).re
  let P := derivativePolynomial (d.χ j) T t
  have recov := shifted_remainder_limit d grh j hx v
  apply recov.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  have ha : 1/2<a := lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx))
  have ml : ContinuousOn Z (uIcc a b) := by
    have hu : Continuous (fun u : ℝ => horizontal u t) := by unfold horizontal; fun_prop
    have diff := (d.χ j).differentiable_LFunction (d.nonprincipal j)
    apply Complex.continuous_re.comp_continuousOn
    apply ((diff.deriv.continuous.comp hu).continuousOn).div ((diff.continuous.comp hu).continuousOn)
    intro u hu'
    rw [uIcc_of_le hb] at hu'
    apply component_ne_zero_right d grh j
    simpa [horizontal] using ha.trans_le hu'.1
  have mp : Continuous P := by
    unfold P derivativePolynomial
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have mz : IntervalIntegrable (fun σ => -Z σ) volume a b :=
    ml.neg.intervalIntegrable
  change (∫ σ in a..b, -Z σ) - (∫ σ in a..b, P σ) = _
  rw [←intervalIntegral.integral_sub mz (mp.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hb] at hσ
  have hid := (hident t hv σ hσ.1).2
  change Z σ + P σ = _ at hid
  change -Z σ - P σ = _
  linarith only [hid]
end W5Selberg
