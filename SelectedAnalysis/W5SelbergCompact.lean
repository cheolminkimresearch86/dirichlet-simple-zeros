module

public import SelectedAnalysis.W5SelbergEuler

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter W3Log W3Actual W2Coeff SelectedEnergy.Analytic
open scoped Topology
namespace W5Selberg

theorem ramp_eq_clamp {l : ℝ} (hl : 0<l) (v : ℝ) :
    ramp l v = max 0 (min 1 ((v-l)/l)) := by
  by_cases hv : v≤l
  · have h : (v-l)/l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hl.le
    simp [ramp,hv,min_eq_right (h.trans zero_le_one),max_eq_left h]
  · have h : 0≤(v-l)/l := div_nonneg (sub_nonneg.mpr (lt_of_not_ge hv).le) hl.le
    by_cases hb : v≤2*l
    · have hh : (v-l)/l≤1 := (div_le_iff₀ hl).mpr (by linarith)
      simp [ramp,hv,hb,min_eq_right hh,max_eq_right h]
    · have hh : 1≤(v-l)/l := (le_div_iff₀ hl).mpr (by linarith)
      simp [ramp,hv,hb,min_eq_left hh]

theorem dual_cont {x : ℝ} (hx : 1<x) (a : ℂ) : Continuous (dual x a) := by
  have hr : Continuous (ramp (Real.log x)) := by
    simp_rw [show ramp (Real.log x) = fun v => max 0 (min 1 ((v-Real.log x)/Real.log x)) from
      funext (ramp_eq_clamp (Real.log_pos hx))]
    fun_prop
  exact (Complex.continuous_ofReal.comp hr).mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))

theorem ramp_mem {l : ℝ} (hl : 0<l) (v : ℝ) : ramp l v∈Icc 0 1 := by
  rw [ramp_eq_clamp hl]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem dual_integrable {x : ℝ} (hx : 1<x) {a : ℂ} (ha : a.re<0) : Integrable (dual x a) := by
  let l := Real.log x
  have h := (integrableOn_exp_mul_Ioi ha l).integrable_indicator measurableSet_Ioi
  apply h.mono' (dual_cont hx a).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  change ‖(ramp l v : ℂ)*Complex.exp (a*v)‖ ≤ (Ioi l).indicator (fun v => Real.exp (a.re*v)) v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ramp_mem (Real.log_pos hx) v).1,
    Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  by_cases h : l<v
  · rw [indicator_of_mem (show v∈Ioi l from h)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (ramp_mem (Real.log_pos hx) v).2
  · simp [ramp,show v≤Real.log x from le_of_not_gt h,indicator_of_notMem (show v∉Ioi l from h)]

/-- Subtracting a single translated copy makes the actual test compact while
preserving an exactly computable transform multiplier. -/
def finiteDual (x : ℝ) (a : ℂ) (L v : ℝ) : ℂ :=
  dual x a v - Complex.exp (a*L)*dual x a (v-L)

theorem finiteDual_compact {x : ℝ} (hx : 1<x) (a : ℂ) {L : ℝ} (hL : 0≤L) :
    HasCompactSupport (finiteDual x a L) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s:=Icc (Real.log x) (L+2*Real.log x))
  apply closure_minimal _ isClosed_Icc
  intro v hv
  by_contra hh
  change finiteDual x a L v≠0 at hv
  apply hv
  rcases not_and_or.mp hh with lt | gt
  · have h1 : v≤Real.log x := by linarith
    have h2 : v-L≤Real.log x := by linarith
    simp [finiteDual,dual,ramp,h1,h2]
  · have l := Real.log_pos hx
    have h1 : ¬v≤Real.log x := by linarith
    have h2 : ¬v≤2*Real.log x := by linarith
    have h3 : ¬v-L≤Real.log x := by linarith
    have h4 : ¬v-L≤2*Real.log x := by linarith
    simp only [finiteDual,dual,ramp,if_neg h1,if_neg h2,if_neg h3,if_neg h4,
      Complex.ofReal_one,one_mul,←Complex.exp_add]
    rw [sub_eq_zero]
    congr 1; push_cast; ring

theorem paperFT_finiteDual {x : ℝ} (hx : 1<x) (a z : ℂ) (L : ℝ)
    (hw : (a+Complex.I*z).re<0) :
    paperFT (finiteDual x a L) z =
      (1-Complex.exp ((a+Complex.I*z)*L))*smoothingKernel x (a+Complex.I*z) := by
  let w := a+Complex.I*z
  let H := dual x w
  have hi : Integrable H := dual_integrable hx hw
  let B := Complex.exp (w*L)
  have en (v : ℝ) : finiteDual x a L v * Complex.exp (Complex.I*z*v) = H v-B*H (v-L) := by
    dsimp [finiteDual,dual,H,B,w]
    rw [sub_mul]
    congr 1
    · rw [mul_assoc,←Complex.exp_add,add_mul]
    · calc _ = (ramp (Real.log x) (v-L):ℂ) *
            Complex.exp (a*L + a*((v-L:ℝ):ℂ) + Complex.I*z*v) := by
              simp only [Complex.exp_add]; ring
           _ = _ := by
            rw [show a*L + a*((v-L:ℝ):ℂ) + Complex.I*z*v =
              (a+Complex.I*z)*L+(a+Complex.I*z)*((v-L:ℝ):ℂ) by push_cast; ring,Complex.exp_add]
            ring
  unfold paperFT
  simp_rw [en]
  rw [integral_sub hi ((hi.comp_sub_right L).const_mul B),integral_const_mul,integral_sub_right_eq_self]
  have main : (∫ v, H v) = smoothingKernel x w := by
    exact ramp_integral (Real.log_pos hx) hw
  rw [main]
  dsimp [B,w]
  ring

end W5Selberg
