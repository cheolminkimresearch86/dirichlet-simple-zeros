module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Analytic.Uniqueness

public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

namespace SelectedEnergy.MomentIdentification

/-- Finite real measures with a two-sided exponential neighborhood and equal real
moments are equal. The exponential-integrability premise on a subsequential
weak limit is an independent obligation when using this criterion in A4 or A5. -/
theorem measure_eq_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ∈ interior (integrableExpSet id μ)) (hν : 0 ∈ interior (integrableExpSet id ν))
    (hmom : ∀ n : ℕ, (∫ x : ℝ, x ^ n ∂μ) = ∫ x : ℝ, x ^ n ∂ν) : μ = ν := by
  have hder (n : ℕ) : iteratedDeriv n (complexMGF id μ) 0 = iteratedDeriv n (complexMGF id ν) 0 := by
    rw [iteratedDeriv_complexMGF (z := 0) (by simpa using hμ),
        iteratedDeriv_complexMGF (z := 0) (by simpa using hν)]
    simpa only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal] using congrArg Complex.ofReal (hmom n)
  have hloc : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    have ha := (analyticAt_complexMGF (z := 0) (by simpa using hμ)).hasFPowerSeriesAt
    have hb := (analyticAt_complexMGF (z := 0) (by simpa using hν)).hasFPowerSeriesAt
    simp_rw [hder] at ha
    filter_upwards [ha.eventually_hasSum_sub, hb.eventually_hasSum_sub] with z hz hz' using hz.unique hz'
  let U := (Complex.reLm ⁻¹' (interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν)))
  have hconn : IsPreconnected U :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
       Complex.reLm).isPreconnected
  have hstrip : EqOn (complexMGF id μ) (complexMGF id ν) U :=
    (analyticOnNhd_complexMGF.mono (fun (z : ℂ) (h : z ∈ U) => h.1)).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_complexMGF.mono (fun (z : ℂ) (h : z ∈ U) => h.2)) hconn ⟨hμ, hν⟩ hloc
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply hstrip
  change ((t : ℂ) * I).re ∈ interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν)
  simpa using (show 0 ∈ interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν) from ⟨hμ,hν⟩)

end SelectedEnergy.MomentIdentification

#print axioms SelectedEnergy.MomentIdentification.measure_eq_of_moments
