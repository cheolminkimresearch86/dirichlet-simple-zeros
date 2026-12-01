module

public import SelectedAnalysis.W5DenAnchor
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

noncomputable section
open Filter Set Topology Metric MeasureTheory MeromorphicOn SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- The centre is to the right of every high zero. Its distance from zero ordinates
in this fixed strip is positive. The horizontal displacement is bounded by D. -/
theorem minorant {a D R y : ℝ} (ha : 0<a) (haD : a≤D) (hy : |y|≤R-D) :
    0 ≤ Real.log (R / (D+|y|)) ∧
    Real.log (R / (D+|y|)) ≤ Real.log (R / ‖(a:ℂ)+y*Complex.I‖) := by
  have hD : 0<D := ha.trans_le haD
  have hyD : 0<D+|y| := add_pos_of_pos_of_nonneg hD (abs_nonneg _)
  have hR : 0<R := by linarith [abs_nonneg y]
  have hz : (a:ℂ)+y*Complex.I ≠ 0 := by
    intro he
    have e := congrArg Complex.re he
    simp at e
    linarith
  have hn : ‖(a:ℂ)+y*Complex.I‖ ≤ D+|y| := by
    calc _ ≤ ‖(a:ℂ)‖+‖(y:ℂ)*Complex.I‖ := norm_add_le _ _
         _ = a+|y| := by simp [norm_mul,Real.norm_eq_abs,abs_of_pos ha]
         _ ≤ _ := by linarith
  exact ⟨Real.log_nonneg ((one_le_div hyD).mpr (by linarith)),
    Real.log_le_log (div_pos hR hyD) (div_le_div_of_nonneg_left hR.le (norm_pos_iff.mpr hz) hn)⟩

/-- Half of the integrated lower weight on |t-γ| ≤ R-D. -/
theorem half_mass {D R : ℝ} (hD : 0<D) (hR : D≤R) :
    (∫ x in (0:ℝ)..(R-D), Real.log (R/(D+x))) =
      R-D-D*Real.log (R/D) := by
  have hp := hD.trans_le hR
  have hx {x : ℝ} (h : x ∈ uIcc 0 (R-D)) : 0<D+x := by
    rw [uIcc_of_le (sub_nonneg.mpr hR)] at h
    linarith [h.1]
  let F := fun x : ℝ => (D+x)*(Real.log R - Real.log (D+x)+1)
  have hd (x : ℝ) (h : x∈uIcc 0 (R-D)) :
      HasDerivAt F (Real.log (R/(D+x))) x := by
    have hu : HasDerivAt (fun x : ℝ => D+x) 1 x := (hasDerivAt_id x).const_add D
    have hlog := (Real.hasDerivAt_log (hx h).ne').comp x hu
    have he := hu.mul ((hlog.const_sub (Real.log R)).add_const 1)
    convert he using 1
    · rfl
    · simp only [Function.comp_apply]
      rw [Real.log_div hp.ne' (hx h).ne']
      field_simp [(hx h).ne']
      <;> ring
  have hc : ContinuousOn (fun x : ℝ => Real.log (R/(D+x))) (uIcc 0 (R-D)) := by
    apply ContinuousOn.log
    · exact continuousOn_const.div (continuous_const.add continuous_id).continuousOn (fun x h => (hx h).ne')
    · exact fun x h => (div_pos hp (hx h)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [F,Real.log_div hp.ne' hD.ne']
  <;> ring

theorem full_mass {D R : ℝ} (hD : 0<D) (hR : D≤R) :
    (∫ x in (-(R-D))..(R-D), Real.log (R/(D+|x|))) =
      2*(R-D-D*Real.log (R/D)) := by
  let B := R-D
  let f := fun x : ℝ => Real.log (R/(D+|x|))
  have hb : 0≤B := sub_nonneg.mpr hR
  have hc : Continuous f := by
    apply Continuous.log
    · exact continuous_const.div (continuous_const.add continuous_abs) (fun x => (add_pos_of_pos_of_nonneg hD (abs_nonneg x)).ne')
    · intro x
      exact (div_pos (hD.trans_le hR) (by positivity)).ne'
  have pos : (∫ x in (0:ℝ)..B,f x) = R-D-D*Real.log (R/D) := by
    rw [←half_mass hD hR]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    simp [f,abs_of_nonneg hx.1]
  have neg : (∫ x in (-B)..0,f x) = ∫ x in (0:ℝ)..B,f x := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a:=0) (b:=B) f).symm
  change (∫ x in (-B)..B, f x) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-B) 0)
    (hc.intervalIntegrable 0 B),neg,pos]
  ring

theorem mass_ratio {D : ℝ} (hd : 0<D) :
    Tendsto (fun R : ℝ => (R-D-D*Real.log (R/D))/R) atTop (𝓝 1) := by
  have hl : Tendsto (fun R : ℝ => Real.log R/R) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h : Tendsto (fun R : ℝ => 1 - D/R - D*(Real.log R/R) + (D*Real.log D)/R)
      atTop (𝓝 (1-0-D*0+0)) :=
    (((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_id.const_div_atTop D)).sub
      (hl.const_mul D)).add (tendsto_id.const_div_atTop (D*Real.log D))
  apply (by simpa using h : Tendsto (fun R : ℝ => 1-D/R-D*(Real.log R/R)+(D*Real.log D)/R) atTop (𝓝 1)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  rw [Real.log_div hr.ne' hd.ne']
  field_simp [hr.ne']
  <;> ring

/-- Exact Jensen equality for the *original familySum*. The anchor also provides an
explicit, height-independent lower bound for its centre in the same coordinates. -/
theorem family_jensen (d : Family q J) : ∃ A₀ : ℝ, 1<A₀ ∧ ∀ A : ℝ, A₀≤A → ∃ m : ℝ, 0<m ∧ ∀ T R : ℝ,
    m ≤ ‖familySum d ((A:ℂ)+T*Complex.I)‖ ∧
    Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((A:ℂ)+T*Complex.I) R =
      (∑ᶠ u, (divisor (familySum d) (closedBall ((A:ℂ)+T*Complex.I) |R|) u : ℝ) *
        Real.log (R * ‖((A:ℂ)+T*Complex.I)-u‖⁻¹)) + Real.log ‖familySum d ((A:ℂ)+T*Complex.I)‖ := by
  obtain ⟨k,hk,hc,A₀,hA₀,han⟩ := W5Den.right_anchor d
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  let m := (3/4:ℝ) * ‖W2FixedStrip.coeff d k‖ / (k:ℝ)^A
  have hp : 0<(k:ℝ)^A := Real.rpow_pos_of_pos (by exact_mod_cast hk) A
  have hm : 0<m := div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hc)) hp
  refine ⟨m,hm,?_⟩
  intro T R
  let z : ℂ := A+T*Complex.I
  have hz : z.re=A := by simp [z]
  have hzA : A₀ ≤ z.re := by rw [hz]; exact hA
  have h := W5Den.disk_positive (han z hzA)
  have hb := h.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos hk,hz] at hb
  have hlow : m ≤ ‖familySum d z‖ := by
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using (le_div_iff₀ (norm_pos_iff.mpr hc)).mp hb
  refine ⟨hlow,?_⟩
  exact (show AnalyticOnNhd ℂ (familySum d) (closedBall z |R|) from
    fun s _ => analytic_familySum d s).circleAverage_log_norm
    (norm_pos_iff.mp (hm.trans_le hlow))

end W5CountDisk
