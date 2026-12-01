module

public import SelectedAnalysis.W5SelbergNormal
public import SelectedAnalysis.W5SelbergCompact
public import SelectedAnalysis.W5FormulaGammaVertical

public section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Real Complex Set Filter W3Log W3Actual W3ZeroShell W5Formula MeasureTheory SelectedEnergy.Analytic
open scoped Topology FourierTransform

namespace W5Selberg

/-- At real Fourier ordinates the Selberg ramp has a translated inverse-square
majorant whose coefficient is independent of the ordinate. -/
theorem dual_paperFT_decay {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    ∃ A : ℝ, 0≤A ∧ ∀ r : ℝ, ‖paperFT (dual x (1/2-s)) r‖ ≤ A/(1+r^2) := by
  let M := ‖s‖+1
  let A := (2/Real.log x)*((1+M)/((1:ℝ)-1/2)+1)^2
  have hxlog := Real.log_pos hx
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,fun r => ?_⟩
  let ρ : ℂ := 1/2 + I*r
  have hr : ρ.re = 1/2 := by simp [ρ]
  have hi : ρ.im = r := by simp [ρ]
  have iden : 1/2-s + I*(r:ℂ) = ρ-s := by dsimp [ρ]; ring
  rw [paperFT_dual hx _ _ (by rw [iden,sub_re,hr]; linarith),iden]
  have hb := normal_bound (b:=1) (M:=M) hx (by norm_num) hr.le hs (by dsimp [M]; linarith)
  have him : |r| ≤ ‖ρ‖ := hi ▸ ρ.abs_im_le_norm
  have hsq := pow_le_pow_left₀ (abs_nonneg r) him 2
  rw [sq_abs] at hsq
  exact hb.trans (div_le_div_of_nonneg_left hA (by positivity) (by linarith))

private theorem dual_paperFT_cont {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    Continuous (fun r : ℝ => paperFT (dual x (1/2-s)) r) := by
  have ha : ((1/2:ℂ)-s).re<0 := by simp [Complex.sub_re]; linarith
  simp_rw [paperFT_ofReal_eq_fourier]
  exact (continuous_fourier_of_integrable (dual_integrable hx ha)).comp
    (continuous_id.neg.div_const _)

theorem dual_paperFT_integrable {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    Integrable (fun r : ℝ => paperFT (dual x (1/2-s)) r) := by
  obtain ⟨A,hA,h⟩ := dual_paperFT_decay hx hs
  exact (integrable_inv_one_add_sq.const_mul A).mono'
    (dual_paperFT_cont hx hs).aestronglyMeasurable
    (.of_forall fun r => by simpa [div_eq_mul_inv] using h r)

/-- Both the conductor constant and the logarithmic growth of the actual
digamma bracket are integrable against the dual ramp transform. -/
theorem dual_arch_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    Integrable (fun r : ℝ => ‖paperFT (dual x (1/2-s)) r‖ * |W3Gamma.bracket χ r|) := by
  obtain ⟨A,hA,h⟩ := dual_paperFT_decay hx hs
  obtain ⟨C,hC⟩ := W3Gamma.bracket_global_two χ
  have hpow := (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2)
    (by rw [Module.finrank_self]; norm_num)).const_mul (A*6)
  have hint := ((integrable_inv_one_add_sq.const_mul (A*|C|)).add hpow)
  refine hint.mono' ((dual_paperFT_cont hx hs).norm.mul (W3Gamma.bracket_continuous χ).abs).aestronglyMeasurable
    (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  have hlog : 0 ≤ Real.log (2+|r|) := Real.log_nonneg (by linarith [abs_nonneg r])
  have hbr : |W3Gamma.bracket χ r| ≤ |C| + Real.log (2+|r|) := by
    have ht := abs_add_le (W3Gamma.bracket χ r - Real.log (2+|r|)) (Real.log (2+|r|))
    rw [sub_add_cancel,abs_of_nonneg hlog] at ht
    linarith [hC r, le_abs_self C]
  have hp := log_two_add_div_le (abs_nonneg r)
  rw [sq_abs] at hp
  calc ‖paperFT (dual x (1/2-s)) r‖ * |W3Gamma.bracket χ r|
      ≤ (A/(1+r^2))*(|C|+Real.log (2+|r|)) := mul_le_mul (h r) hbr (abs_nonneg _) (by positivity)
    _ = A*|C| *(1+r^2)⁻¹ + A*(Real.log (2+|r|)/(1+r^2)) := by ring
    _ ≤ A*|C| *(1+r^2)⁻¹ + A*(6*(1+|r|)^(-(3/2:ℝ))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hA)
    _ = _ := by simp [Real.norm_eq_abs,mul_assoc]

/-- The same majorant is summable over all actual component zeros with their
analytic orders. GRH changes their Fourier ordinates to real heights. -/
theorem dual_zero_summable {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {C : ℝ} (hC : 0≤C) (cnt : UnitCount (mass d j) C)
    {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1<s.re) :
    Summable (fun z : carrier d j => (ord d j z : ℝ)*‖paperFT (dual x (1/2-s)) (gammaOf z)‖) := by
  obtain ⟨A,hA,h⟩ := dual_paperFT_decay hx hs
  have sm := zero_sum_inv_sq d j (le_max_left 1 C) (carrier_integer_count d j hC cnt)
  apply Summable.of_nonneg_of_le (fun z => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) _ (sm.mul_left A)
  intro z
  change (ord d j z:ℝ)*‖paperFT (dual x (1/2-s)) (gammaOf z)‖ ≤
    A*((ord d j z:ℝ)/(1+Complex.normSq (gammaOf z)))
  have crit := grh j z z.property.2.1 z.property.2.2 z.property.1
  have e : gammaOf z = (z.val.im:ℂ) := by
    apply Complex.ext
    · simp [gammaOf_re]
    · simp [gammaOf_im,crit]
  rw [e]
  calc (ord d j z:ℝ)*‖paperFT (dual x (1/2-s)) (z.val.im:ℂ)‖
      ≤ (ord d j z:ℝ)*(A/(1+z.val.im^2)) := mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)
    _ = _ := by simp [Complex.normSq_apply,pow_two]; ring

end W5Selberg
