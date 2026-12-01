module

public import SelectedAnalysis.W5CountDivisor

@[expose] public section

noncomputable section
open Set Metric Filter MeasureTheory Topology SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- A height-translate of the positive continuous lower weight. -/
def pulse (D R γ t : ℝ) : ℝ := max 0 (Real.log (R/(D+|t-γ|)))

theorem pulse_continuous {D R : ℝ} (hD : 0<D) (hR : 0<R) (γ : ℝ) :
    Continuous (pulse D R γ) := by
  unfold pulse
  refine continuous_const.max (Continuous.log ?_ ?_)
  · exact continuous_const.div
      (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      (fun t => (add_pos_of_pos_of_nonneg hD (abs_nonneg (t-γ))).ne')
  · exact fun t => (div_pos hR (by positivity)).ne'

theorem pulse_mass {D R γ l h : ℝ} (hD : 0<D) (hR : D≤R)
    (hl : l≤γ-(R-D)) (hh : γ+(R-D)≤h) :
    2*(R-D-D*Real.log (R/D)) ≤ ∫ t in l..h, pulse D R γ t := by
  let B := R-D
  have hb : 0≤B := sub_nonneg.mpr hR
  have c := pulse_continuous hD (hD.trans_le hR) γ
  have inside : ∫ t in (γ-B)..(γ+B), pulse D R γ t = 2*(R-D-D*Real.log (R/D)) := by
    rw [←full_mass hD hR]
    calc _ = ∫ x in (γ-B)..(γ+B), Real.log (R/(D+|x-γ|)) := by
              apply intervalIntegral.integral_congr
              intro x hx
              rw [uIcc_of_le (by linarith : γ-B≤γ+B)] at hx
              have hxB : |x-γ| ≤ B := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
              exact max_eq_right (Real.log_nonneg ((one_le_div (by positivity : 0<D+|x-γ|)).mpr
                (by dsimp [B] at hxB; linarith)))
         _ = _ := by
              rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => Real.log (R/(D+|x|))) γ]
              congr 1 <;> dsimp [B] <;> ring
  rw [←inside]
  exact intervalIntegral.integral_mono_interval hl (by linarith) hh
    (ae_of_all _ (fun _ => le_max_left ..)) (c.intervalIntegrable _ _)

theorem pulse_le_weight {c T D R : ℝ} {z : ℂ} (hD : 0<D) (hR : D≤R)
    (hz : z.re<c) (hzD : c-z.re≤D) :
    pulse D R z.im T ≤ weight ((c:ℂ)+T*Complex.I) R z := by
  by_cases hy : |T-z.im| ≤ R-D
  · obtain ⟨_,hx⟩ := minorant (a:=c-z.re) (y:=T-z.im) (sub_pos.mpr hz) hzD hy
    have eqn : ((c:ℂ)+T*Complex.I)-z = ((c-z.re:ℝ):ℂ)+(T-z.im)*Complex.I := by
      apply Complex.ext <;> simp <;> ring
    unfold pulse weight
    rw [eqn,←div_eq_mul_inv]
    exact max_le_max le_rfl (by simpa only [Complex.ofReal_sub] using hx)
  · have hp : 0<D+|T-z.im| := by positivity
    have hlog : Real.log (R/(D+|T-z.im|)) ≤ 0 := Real.log_nonpos
      (div_nonneg (hD.trans_le hR).le hp.le) ((div_le_one hp).mpr (by linarith [lt_of_not_ge hy]))
    exact (max_eq_left hlog).le.trans (le_max_left ..)

/-- A single integrated Jensen bound controls all selected locations in the horizontal
strip, each with its original analytic multiplicity. No zero-free horizontal edge is
required, including when the top counting height is itself a zero ordinate. -/
theorem averaged_locations (d : Family q J) (s : Finset ℂ) {c D R l h : ℝ}
    (hD : 0<D) (hR : D≤R) (hlh : l≤h)
    (inside : ∀ z∈s, z.re<c ∧ c-z.re≤D ∧ l≤z.im-(R-D) ∧ z.im+(R-D)≤h)
    (centre : ∀ t ∈ Icc l h, familySum d ((c:ℂ)+t*Complex.I)≠0)
    (g : ℝ→ℝ) (hg : IntervalIntegrable g volume l h)
    (bound : ∀ t∈Icc l h, Real.circleAverage (fun z => Real.log ‖familySum d z‖)
      ((c:ℂ)+t*Complex.I) R - Real.log ‖familySum d ((c:ℂ)+t*Complex.I)‖ ≤ g t) :
    (∑ z ∈ s, (multiplicity d z:ℝ)) * (2*(R-D-D*Real.log (R/D))) ≤ ∫ t in l..h, g t := by
  classical
  let P := fun (z : ℂ) (t : ℝ) => (multiplicity d z : ℝ)*pulse D R z.im t
  have pc (z : ℂ) : Continuous (P z) :=
    continuous_const.mul (pulse_continuous hD (hD.trans_le hR) z.im)
  calc _ = ∑ z∈s, (multiplicity d z:ℝ)*(2*(R-D-D*Real.log (R/D))) := Finset.sum_mul ..
       _ ≤ ∑ z∈s, ∫ t in l..h, P z t := by
         apply Finset.sum_le_sum
         intro z hz
         rw [show (∫ t in l..h, P z t) = (multiplicity d z : ℝ) * ∫ t in l..h, pulse D R z.im t
           from intervalIntegral.integral_const_mul ..]
         exact mul_le_mul_of_nonneg_left
           (pulse_mass hD hR (inside z hz).2.2.1 (inside z hz).2.2.2) (Nat.cast_nonneg _)
       _ = ∫ t in l..h, ∑ z∈s, P z t := (intervalIntegral.integral_finsetSum
         (fun z (_ : z∈s) => (pc z).intervalIntegrable l h)).symm
       _ ≤ _ := by
         apply intervalIntegral.integral_mono_on hlh ((continuous_finsetSum _ (fun z _ => pc z)).intervalIntegrable l h) hg
         intro t ht
         apply le_trans _ ((finite_jensen d s (hD.trans_le hR) (centre t ht)).trans (bound t ht))
         apply Finset.sum_le_sum
         intro z hz
         exact mul_le_mul_of_nonneg_left
           (pulse_le_weight hD hR (inside z hz).1 (inside z hz).2.1) (Nat.cast_nonneg _)

end W5CountDisk
