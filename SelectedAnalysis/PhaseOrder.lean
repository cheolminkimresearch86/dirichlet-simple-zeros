module

public import SelectedAnalysis.Order436
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.Ring
public import SelectedAnalysis.OddBracket

@[expose] public section

namespace SelectedAnalysis
open Filter Topology Set

noncomputable def crit (t : ℝ) : ℂ := (1/2 : ℂ) + (t : ℂ) * Complex.I

theorem analytic_crit (x : ℝ) : AnalyticAt ℝ crit x := by
  exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt x).mul analyticAt_const)

/-- A nonzero complex number survives a real projection that fixes the real line. -/
private theorem real_projection {z : ℂ} (h : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, (∀ r : ℝ, L r = r) ∧ L z ≠ 0 := by
  by_cases hr : z.re = 0
  · refine ⟨Complex.reCLM + Complex.imCLM, ?_, ?_⟩
    · intro r; simp
    · intro hz
      apply h
      apply Complex.ext
      · simpa using hr
      · simpa [hr] using hz
  · exact ⟨Complex.reCLM, fun _ => rfl, hr⟩

/-- Along the vertical line, the real analytic representative has the exact
complex order of F, after multiplication by a nonvanishing analytic factor.
No equality of orders or zero counts is assumed. -/
theorem critical_order {F : ℂ → ℂ} {r : ℝ → ℝ} {A : ℝ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (crit x)) (hr : AnalyticAt ℝ r x)
    (hA : AnalyticAt ℝ A x) (hn : A x ≠ 0)
    (hrep : ∀ᶠ t in 𝓝 x, (r t : ℂ) = A t * F (crit t))
    (hfin : hF.order ≠ ⊤) : hr.order = hF.order := by
  let n := hF.order.toNat
  obtain ⟨g,hg,hg0,heq⟩ := hF.order_ne_top_iff.mp hfin
  let u := fun t : ℝ => A t * Complex.I ^ n * g (crit t)
  have hu : AnalyticAt ℝ u x :=
    (hA.mul analyticAt_const).mul (hg.restrictScalars.comp (analytic_crit x))
  have hux : u x ≠ 0 := mul_ne_zero (mul_ne_zero hn (pow_ne_zero n Complex.I_ne_zero)) hg0
  obtain ⟨L,hfix,hL⟩ := real_projection hux
  have hind : hr.order = (n : ENat) := by
    apply hr.order_eq_nat_iff.mpr
    refine ⟨fun t => L (u t), (L.analyticAt _).comp hu, hL, ?_⟩
    filter_upwards [hrep,(analytic_crit x).continuousAt heq] with t hrt hgt
    have c : crit t - crit x = ((t-x : ℝ) : ℂ) * Complex.I := by
      unfold crit; rw [Complex.ofReal_sub]; ring
    have hc : (r t : ℂ) = (t-x)^n • u t := by
      rw [hrt,hgt,smul_eq_mul,c,mul_pow,Complex.real_smul,Complex.ofReal_pow]
      unfold u n
      ring
    simpa only [hfix, map_smul] using congrArg L hc
  exact hind.trans (ENat.coe_toNat hfin)

/-- Existence of a genuine complex odd-order critical-line zero in an open
bracket, given an opposite-sign real completion and its local analytic data. -/
theorem complex_odd_zero_in_bracket
    {F : ℂ → ℂ} {r : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hr : AnalyticOnNhd ℝ r (Icc a b)) (hs : r a * r b < 0)
    (hF : ∀ t ∈ Icc a b, AnalyticAt ℂ F (crit t))
    (hA : AnalyticOnNhd ℝ A (Icc a b)) (hn : ∀ t ∈ Icc a b, A t ≠ 0)
    (hrep : ∀ x ∈ Icc a b, ∀ᶠ t in 𝓝 x, (r t : ℂ) = A t * F (crit t))
    (hfin : ∀ t, ∀ ht : t ∈ Icc a b, (hF t ht).order ≠ ⊤) :
    ∃ x, ∃ hx : x ∈ Ioo a b, F (crit x) = 0 ∧
      Odd ((hF x ⟨hx.1.le,hx.2.le⟩).order.toNat) := by
  obtain ⟨x,hx,hz,ho⟩ := odd_zero_in_bracket hab hr hs
  have hc : x ∈ Icc a b := ⟨hx.1.le,hx.2.le⟩
  have eqm := critical_order (hF x hc) (hr x hc) (hA x hc) (hn x hc) (hrep x hc) (hfin x hc)
  have prod := (hrep x hc).self_of_nhds
  rw [hz,Complex.ofReal_zero] at prod
  exact ⟨x,hx,(mul_eq_zero.mp prod.symm).resolve_left (hn x hc),eqm ▸ ho⟩

/-- The representation and opposite endpoint signs already imply real analyticity
and rule out infinite order throughout the bracket. -/
theorem complex_odd_zero_of_completion
    {F : ℂ → ℂ} {r : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hs : r a * r b < 0) (hF : ∀ t ∈ Icc a b, AnalyticAt ℂ F (crit t))
    (hA : AnalyticOnNhd ℝ A (Icc a b)) (hn : ∀ t ∈ Icc a b, A t ≠ 0)
    (hrep : ∀ x ∈ Icc a b, ∀ᶠ t in 𝓝 x, (r t : ℂ) = A t * F (crit t)) :
    ∃ x, ∃ hx : x ∈ Ioo a b, F (crit x) = 0 ∧
      Odd ((hF x ⟨hx.1.le,hx.2.le⟩).order.toNat) := by
  have hr : AnalyticOnNhd ℝ r (Icc a b) := by
    intro x hx
    have hu := (hA x hx).mul ((hF x hx).restrictScalars.comp (analytic_crit x))
    apply ((Complex.reCLM.analyticAt _).comp hu).congr
    filter_upwards [hrep x hx] with t ht
    exact (congrArg Complex.re ht).symm
  apply complex_odd_zero_in_bracket hab hr hs hF hA hn hrep
  intro x hx htop
  have hz := (analytic_crit x).continuousAt ((hF x hx).order_eq_top_iff.mp htop)
  have hzero : r =ᶠ[𝓝 x] 0 := by
    filter_upwards [hrep x hx,hz] with t he hzt
    change F (crit t) = 0 at hzt
    simpa [hzt] using he
  have ha := hr.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Icc hx hzero (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
  change r a = 0 at ha
  simp [ha] at hs

end SelectedAnalysis
