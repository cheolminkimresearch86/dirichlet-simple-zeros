module

public import SelectedAnalysis.W5ShiftStrip
public import SelectedAnalysis.W5ShiftMellin

public section

noncomputable section
open Real Complex Set Filter MeasureTheory
namespace W5Shift

theorem ordinary_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 2 ≤ z.re → ‖χ.LFunction z‖ ≤ M := by
  let f : ℕ → ℂ := fun n => χ n
  let M := ∑' n : ℕ, ‖LSeries.term f 2 n‖
  have hs : LSeriesSummable f 2 := χ.LSeriesSummable_of_one_lt_re (by norm_num)
  refine ⟨M,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  intro z hz
  have h1 : 1 < z.re := by linarith
  rw [χ.LFunction_eq_LSeries h1]
  exact (norm_tsum_le_tsum_norm (χ.LSeriesSummable_of_one_lt_re h1).norm).trans
    (((χ.LSeriesSummable_of_one_lt_re h1).norm).tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re f (s:=(2:ℂ)) (s':=z) (by simpa using hz)) hs.norm)

theorem gamma_int_right {w : ℂ} (hw : 1<w.re) :
    ‖Complex.Gamma w‖ ≤ 2*Real.exp ((w.re-1)*Real.log (2*(w.re-1))) := by
  let A := w.re-1
  have hA : 0<A := by dsimp [A]; linarith
  let D := Real.exp (A*Real.log (2*A))
  have hg := integrableOn_exp_mul_Ioi (a:=(-1/2:ℝ)) (by norm_num) (0:ℝ)
  rw [Complex.Gamma_eq_integral (by linarith : 0<w.re),Complex.GammaIntegral]
  calc _ ≤ ∫ x in Ioi (0:ℝ), ‖((Real.exp (-x):ℝ):ℂ) * (x:ℂ)^(w-1)‖ := norm_integral_le_integral_norm _
       _ ≤ ∫ x in Ioi (0:ℝ), D*Real.exp ((-1/2)*x) := by
         apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hg.const_mul D)
         filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
         rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
           Complex.norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re,mul_comm]
         simpa [D,A,mul_comm,mul_div_assoc,div_eq_mul_inv] using
           mellin_peak (A:=A) (c:=1) (x:=t) hA one_pos ht
       _ = _ := by
         rw [integral_const_mul,integral_exp_mul_Ioi (a:=(-1/2:ℝ)) (by norm_num)]
         dsimp [D,A]
         norm_num
         ring

theorem gammaReal_right {w : ℂ} (hw : 4≤w.re) {R : ℝ} (hr : 1≤R)
    (hwR : w.re/2-1≤R) : ‖Complex.Gammaℝ w‖ ≤ 2*Real.exp (R*Real.log (2*R)) := by
  have e : (w/2).re = w.re/2 := by simp
  have ph : 1 < (w/2).re := by rw [e]; linarith
  have g := gamma_int_right ph
  rw [e] at g
  have p0 : 0<w.re/2-1 := by linarith
  have pl : 0≤ Real.log (2*(w.re/2-1)) := Real.log_nonneg (by linarith)
  have lg := Real.log_le_log (by positivity : 0<2*(w.re/2-1)) ((mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).2 hwR)
  have l2 := mul_le_mul hwR lg pl (by linarith : 0≤R)
  have ee := Real.exp_le_exp.mpr l2
  rw [Complex.Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have p : Real.pi^(-w/2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]); simp; linarith
  exact ((mul_le_of_le_one_left (norm_nonneg _) p).trans g).trans (by linarith)

theorem component_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : q≠1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 4≤z.re →
       ‖χ.completedLFunction z‖ ≤ M*Real.exp ((1+‖z‖)*Real.log (2*(1+‖z‖))) := by
  obtain ⟨M,hM,h⟩ := ordinary_right χ
  refine ⟨2*M,by positivity,?_⟩
  intro z hz
  let R := 1+‖z‖
  have r1 : 1≤R := by dsimp [R]; linarith [norm_nonneg z]
  have g : ‖χ.gammaFactor z‖ ≤ 2*Real.exp (R*Real.log (2*R)) := by
    unfold DirichletCharacter.gammaFactor
    split
    · exact gammaReal_right hz r1 (by dsimp [R]; linarith [z.re_le_norm])
    · exact gammaReal_right (w:=z+1) (by simp; linarith) r1 (by dsimp [R]; simp; linarith [z.re_le_norm])
  have gn : χ.gammaFactor z ≠ 0 := by
    unfold DirichletCharacter.gammaFactor
    split
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have equ := χ.LFunction_eq_completed_div_gammaFactor z (Or.inr hq)
  have cv := (div_eq_iff gn).mp equ.symm
  rw [cv,norm_mul]
  have m := mul_le_mul (h z (by linarith)) g (norm_nonneg _) hM
  calc _ ≤ _ := m
       _ = _ := by dsimp [R]; ring

end W5Shift
