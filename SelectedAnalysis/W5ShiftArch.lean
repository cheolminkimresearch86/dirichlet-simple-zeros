module

public import SelectedAnalysis.W5ShiftTrueLog
public import SelectedAnalysis.W5FormulaGamma

public section

noncomputable section
open Real Complex Set MeasureTheory Filter SelectedEnergy.Analytic W5Formula
open scoped Topology
namespace W5Shift
variable {q J : ℕ} [NeZero q]

private theorem lognorm_derivative {f : ℝ → ℂ} {w : ℂ} {x : ℝ}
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

theorem arch_horizontal (χ : DirichletCharacter ℂ q) :
    ∃ G : ℝ, 0<G ∧ ∀ {T h t : ℝ}, 3≤T → 0<h → h≤1 → t∈Icc T (2*T) →
    let A := archChi q (W3Gamma.parity χ)
    |Real.log ‖A (atHeight (1/2+h) t)‖-Real.log ‖A (atHeight (1/2) t)‖| ≤ G*h*Real.log T := by
  let κ := W3Gamma.parity χ
  let A := archChi q κ
  obtain ⟨C,hC,bc⟩ := norm_logDeriv_archChi_le q κ (W3Gamma.parity_le_one χ)
  refine ⟨2*C,by positivity,?_⟩
  intro T h t hT hh h1 ht
  have d (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (1/2+h)) :
      HasDerivWithinAt (fun u => Real.log ‖A (atHeight u t)‖)
        (logDeriv A (atHeight x t)).re (Icc (1/2:ℝ) (1/2+h)) x := by
    have pos : 0<(atHeight x t).re := by simp [atHeight]; linarith [hx.1]
    have hd : DifferentiableAt ℂ A (atHeight x t) :=
      (archChi_differentiableOn q κ _ pos).differentiableAt (isOpen_rightHalfPlane.mem_nhds pos)
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt _ ((deriv A (atHeight x t))/A (atHeight x t)).re x
    have hd2 : HasDerivAt (fun y : ℝ => A (atHeight y t)) (deriv A (atHeight x t)) x :=
      (hd.hasDerivAt.comp_add_const (x:ℂ) ((t:ℂ)*Complex.I)).comp_ofReal
    exact lognorm_derivative (f:=fun y : ℝ => A (atHeight y t)) hd2 (archChi_ne_zero q κ pos)
  have upper : Real.log (2+|t|) ≤ 2*Real.log T := by
    have tpos : 0≤t := by linarith [ht.1]
    rw [abs_of_nonneg tpos]
    calc _ ≤ Real.log (T^2) := Real.log_le_log (by positivity) (by
           nlinarith [ht.2,sq_nonneg (T-3),mul_nonneg (by linarith : 0≤T-3) (by linarith : 0≤T+1)])
         _ = _ := by rw [Real.log_pow]; norm_num
  have bound (x : ℝ) (hx : x∈Ico (1/2:ℝ) (1/2+h)) :
      ‖(logDeriv A (atHeight x t)).re‖ ≤ C*(2*Real.log T) := by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((bc x t hx.1 (by linarith [hx.2])).trans (mul_le_mul_of_nonneg_left upper hC.le))
  have e := norm_image_sub_le_of_norm_deriv_le_segment' d bound (1/2+h) (right_mem_Icc.mpr (by linarith))
  change |Real.log ‖A (atHeight (1/2+h) t)‖-Real.log ‖A (atHeight (1/2) t)‖| ≤ _
  rw [Real.norm_eq_abs] at e
  linarith only [show C*(2*Real.log T)*(1/2+h-1/2)=(2*C)*h*Real.log T by ring,e]

theorem completed_log_split (d : Family q J) (j : Fin J) {σ t : ℝ} (hs : 0<σ)
    (nz : (d.χ j).completedLFunction (atHeight σ t) ≠ 0) :
    Real.log ‖(d.χ j).completedLFunction (atHeight σ t)‖ + (σ/2)*Real.log (q:ℝ) =
      Real.log ‖archChi q (W3Gamma.parity (d.χ j)) (atHeight σ t)‖ +
      Real.log ‖(d.χ j).LFunction (atHeight σ t)‖ := by
  let χ := d.χ j
  let z := atHeight σ t
  have re : z.re=σ := by simp [z,atHeight]
  have hp : 0<z.re := by rwa [re]
  have eqn := completed_right d j hp
  change χ.completedLFunction z=χ.gammaFactor z*χ.LFunction z at eqn
  change χ.completedLFunction z≠0 at nz
  rw [eqn] at nz
  have nG := left_ne_zero_of_mul nz
  have nL := right_ne_zero_of_mul nz
  have qp : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  change Real.log ‖χ.completedLFunction z‖+_ = Real.log ‖archChi q (W3Gamma.parity χ) z‖ + Real.log ‖χ.LFunction z‖
  rw [eqn,archChi,←gammaFactor_parity,norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr nG) (norm_ne_zero_iff.mpr nL),
    Real.log_mul (norm_ne_zero_iff.mpr (q_cpow_ne_zero q _)) (norm_ne_zero_iff.mpr nG),
    Complex.norm_natCast_cpow_of_pos qp,Real.log_rpow (Nat.cast_pos.mpr qp)]
  simp [re]
  ring

end W5Shift
