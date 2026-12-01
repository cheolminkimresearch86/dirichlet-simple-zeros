module

public import SelectedAnalysis.W5ShiftRight
public import SelectedAnalysis.W5ShiftCanonical

public section

noncomputable section
open Real Complex SelectedEnergy.Analytic
open scoped ComplexConjugate
namespace W5Shift

private theorem logMajor {R H ε : ℝ} (hR : 1≤R) (hH : 1≤H) (hHR : H≤2*R) (hε : 0<ε) :
    H*Real.log (2*H) ≤ (2*Real.log 4 + 2/ε)*R^(1+ε) := by
  have pos : 0<R := by linarith
  have pow1 : R≤R^(1+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x:=R) hR (show (1:ℝ)≤1+ε by linarith)
  have logpos : 0≤Real.log (2*H) := Real.log_nonneg (by linarith)
  have lg := Real.log_le_log (by positivity : 0<2*H) (show 2*H≤4*R by linarith)
  rw [Real.log_mul (by norm_num) pos.ne'] at lg
  have prod := mul_le_mul hHR lg logpos (by positivity : 0≤2*R)
  have log4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have term := mul_le_mul_of_nonneg_right pow1 log4
  have theta := order_envelope pos hε
  simp only [div_eq_mul_inv,one_mul] at theta ⊢
  nlinarith only [prod,term,theta]

/-- Global growth conjunct for the actual PNT+ order-one Hadamard theorem.
The right half-plane uses the absolutely convergent Dirichlet series and
Euler's gamma integral; a bounded strip uses the two regularized Mellin
functions; the left half-plane uses the actual primitive functional equation. -/
theorem completedGrowth {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    {ε : ℝ} (hε : 0<ε) : ∃ C : ℝ, 0<C ∧ ∀ z : ℂ,
      ‖(d.χ j).completedLFunction z‖ ≤ Real.exp (C*(1+‖z‖)^(1+ε)) := by
  let χ := d.χ j
  have hq := ne_of_gt d.conductor_gt_one
  obtain ⟨M,hM,hr⟩ := component_right χ hq
  obtain ⟨S,hS,hs⟩ := component_strip χ (d.nonprincipal j) hq (-3) 4
  let K := 2*Real.log 4 + 2/ε
  have k0 : 0≤K := by dsimp [K]; positivity
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast d.conductor_gt_one.le
  have lq := Real.log_nonneg q1
  let C := S+M+K+2*Real.log q+1
  have c0 : 0<C := by dsimp [C]; linarith
  refine ⟨C,c0,?_⟩
  intro z
  let R := 1+‖z‖
  let P := R^(1+ε)
  have r1 : 1≤R := by dsimp [R]; linarith [norm_nonneg z]
  have rp : 0<R := by linarith
  have rP : R≤P := by
    change R≤R^(1+ε)
    simpa using Real.rpow_le_rpow_of_exponent_le (x:=R) r1 (show (1:ℝ)≤1+ε by linarith)
  have p1 : 1≤P := r1.trans rP
  have p0 : 0≤P := by linarith
  have co : M+K+2*Real.log q≤C := by dsimp [C]; linarith
  have cr : M+K≤C := by linarith
  have cs : S≤C := by dsimp [C]; linarith
  have large (w : ℂ) (hw : 4≤w.re) (hwR : 1+‖w‖≤2*R) :
      ‖χ.completedLFunction w‖≤ Real.exp ((M+K)*P) := by
    have e := logMajor r1 (show 1≤1+‖w‖ by linarith [norm_nonneg w]) hwR hε
    have mp := mul_le_mul_of_nonneg_left p1 hM
    have mexp : M ≤ Real.exp (M*P) := by linarith only [mp,Real.add_one_le_exp (M*P)]
    calc _ ≤ _ := hr w hw
         _ ≤ Real.exp (M*P)*Real.exp (K*P) :=
           mul_le_mul mexp (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (Real.exp_pos _).le
         _ = _ := by rw [←Real.exp_add]; congr 1; ring
  change ‖χ.completedLFunction z‖ ≤ Real.exp (C*P)
  by_cases hz : 4≤z.re
  · exact (large z hz (by dsimp [R]; linarith [norm_nonneg z])).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right cr p0))
  by_cases hm : -3≤z.re
  · have mp := mul_le_mul_of_nonneg_left p1 hS
    have sp := mul_le_mul_of_nonneg_right cs p0
    exact (hs z hm (le_of_lt (lt_of_not_ge hz))).trans (by linarith only [mp,sp,Real.add_one_le_exp (C*P)])
  let w := 1-conj z
  have wr : w.re = 1-z.re := by simp [w]
  have wr4 : 4≤w.re := by rw [wr]; linarith
  have wn : ‖w‖≤R := by
    simpa [w,R] using norm_sub_le (1:ℂ) (conj z)
  have hpair := large w wr4 (by linarith)
  have refl := completed_norm_reflect d j (z:=w) (by linarith : 0<w.re)
  have eq : 1-conj w=z := by simp [w]
  rw [eq] at refl
  change ‖χ.completedLFunction z‖ = (q:ℝ)^(w.re-1/2)*‖χ.completedLFunction w‖ at refl
  rw [refl,Real.rpow_def_of_pos (by linarith : 0<(q:ℝ))]
  have wh : w.re-1/2 ≤ 2*P := by linarith [w.re_le_norm]
  have fac := mul_le_mul_of_nonneg_left wh lq
  calc _ ≤ Real.exp (2*Real.log q*P)*Real.exp ((M+K)*P) :=
         mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hpair (norm_nonneg _) (Real.exp_pos _).le
       _ ≤ _ := by
         rw [←Real.exp_add,Real.exp_le_exp]
         nlinarith only [mul_le_mul_of_nonneg_right co p0]

end W5Shift
