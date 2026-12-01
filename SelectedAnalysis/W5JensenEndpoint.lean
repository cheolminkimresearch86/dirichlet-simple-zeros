module

public import SelectedAnalysis.W5CountDisk
public import SelectedAnalysis.W4EndpointInputs
public import SelectedAnalysis.W2Denominator

@[expose] public section

noncomputable section
open Filter SelectedEnergy.Analytic W2Denominator
open scoped Topology
namespace W5JensenEndpoint

/-- Error coefficient and height threshold may depend on the fixed disk radius.
The containing strip and its distance from the vertical line are independent of it. -/
def radiusBudgetWith (K : ℝ) {q J : ℕ} [NeZero q] (d : Family q J) (l r D : ℝ) : Prop :=
  ∀ R : ℝ, max 1 D < R → ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    (wholeCount d l r H : ℝ) * (2*(R-D-D*Real.log (R/D))) ≤
      (K+R/Real.pi)*(H*Real.log H)+C*H

abbrev radiusBudget {q J : ℕ} [NeZero q] (d : Family q J) := radiusBudgetWith 1 d
abbrev radiusBudget4 {q J : ℕ} [NeZero q] (d : Family q J) := radiusBudgetWith 4 d

theorem upper_of_radiusBudgetWith {K : ℝ} {q J : ℕ} [NeZero q] (d : Family q J) {l r D : ℝ}
    (hD : 0<D) (h : radiusBudgetWith K d l r D) :
    ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H : ℝ)/scale H < z := by
  intro z hz
  let m := fun R : ℝ => R-D-D*Real.log (R/D)
  have left : Tendsto (fun R : ℝ => 1+(K*Real.pi)/R) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_id.const_div_atTop (K*Real.pi)))
  have right : Tendsto (fun R : ℝ => z*(m R/R)) atTop (𝓝 z) := by
    simpa [m] using (W5CountDisk.mass_ratio hD).const_mul z
  obtain ⟨R, hR, hgap⟩ := ((eventually_gt_atTop (max 1 D)).and
    (left.eventually_lt right hz)).exists
  have hRpos : 0<R := lt_trans hD ((le_max_right _ _).trans_lt hR)
  have hp := Real.pi_pos
  have hmul : K*Real.pi+R < z*m R := by
    have hh := (mul_lt_mul_iff_of_pos_right hRpos).mpr hgap
    field_simp [hRpos.ne'] at hh
    linarith
  let gap := z*m R/Real.pi-(K+R/Real.pi)
  have hpos : 0<gap := by
    dsimp [gap]
    field_simp
    linarith
  obtain ⟨C, hc⟩ := h R hR
  have hlim := Real.tendsto_log_atTop.const_div_atTop C
  filter_upwards [hc, hlim.eventually_lt_const hpos, scale_eventually_pos,
      eventually_gt_atTop (1:ℝ)] with H hbound hsmall hs hH
  have hlog := Real.log_pos hH
  have hHpos : 0<H := by linarith
  have he := mul_lt_mul_of_pos_right ((div_lt_iff₀ hlog).mp hsmall) hHpos
  have hm : 0<m R := by
    have hr := (le_max_right 1 D).trans_lt hR
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hRpos hD) (by
      rw [ne_eq,div_eq_one_iff_eq hD.ne']; exact hr.ne')
    dsimp [m]
    nlinarith [mul_lt_mul_of_pos_left hlog hD, div_mul_cancel₀ R hD.ne']
  apply (div_lt_iff₀ hs).mpr
  apply (mul_lt_mul_iff_of_pos_right (show 0<2*m R by positivity)).mp
  change (wholeCount d l r H:ℝ)*(2*m R) ≤ _ at hbound
  apply hbound.trans_lt
  calc (K+R/Real.pi)*(H*Real.log H)+C*H <
      (K+R/Real.pi)*(H*Real.log H)+(gap*Real.log H)*H := by linarith only [he]
    _ = (z*scale H)*(2*m R) := by dsimp [gap,scale]; field_simp; ring

/-- For these same real heights this leaves the genuine integrated Jensen
estimate as the only supplier, and constructs the strip once per family. -/
theorem denominator_of_budgets
    (h : ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
      ∃ l r D : ℝ, FixedStrip d l r ∧ 0<D ∧ radiusBudget d l r D) :
    W4End.DenominatorInput := by
  intro q J inst d grh
  obtain ⟨l,r,D,strip,hD,budget⟩ := h q J d grh
  exact ⟨l,r,strip,upper_of_radiusBudgetWith d hD budget⟩

end W5JensenEndpoint
