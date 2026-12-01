module

public import SelectedAnalysis.W5SelbergContract
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open W3Log W2Coeff W3Actual MeasureTheory Set
open scoped BigOperators
namespace W5Selberg

/-- The exact one-sided complementary logarithmic taper in frequency. -/
def ramp (l v : ℝ) : ℝ :=
  if v≤l then 0 else if v≤2*l then (v-l)/l else 1

theorem ramp_log_nat {x : ℝ} (hx : 1<x) (n : ℕ) (hn : 1≤n) :
    ramp (Real.log x) (Real.log n) = 1 - taper x n := by
  have sx : 0<x := by linarith
  have sn : (0:ℝ)<n := by exact_mod_cast hn
  have log1 : Real.log n≤Real.log x ↔ (n:ℝ)≤x := Real.log_le_log_iff sn sx
  have log2 : Real.log n≤2*Real.log x ↔ (n:ℝ)≤x^2 := by
    have e := Real.log_le_log_iff sn (sq_pos_of_pos sx)
    simpa only [Real.log_pow,Nat.cast_ofNat] using e
  unfold ramp taper
  by_cases h : (n:ℝ)≤x
  · simp [h,log1.mpr h]
  · simp only [if_neg h,if_neg (mt log1.mp h)]
    by_cases k : (n:ℝ)≤x^2
    · rw [if_pos k,if_pos (log2.mpr k),Real.log_div (pow_ne_zero 2 sx.ne') sn.ne',Real.log_pow]
      field_simp [(Real.log_pos hx).ne']; ring
    · simp [k,mt log2.mp k]

/-- The one-sided test is not compactly supported. Its smoothing-kernel
Fourier identity is an ordinary Lebesgue integral in the actual W3 convention. -/
def dual (x : ℝ) (a : ℂ) (v : ℝ) : ℂ :=
  (ramp (Real.log x) v : ℂ)*Complex.exp (a*v)

theorem ramp_nonpos {l v : ℝ} (hl : 0≤l) (hv : v≤0) : ramp l v=0 := by
  simp [ramp,hv.trans hl]

theorem prime_at_ramp {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x)
    (a : ℂ) {n : ℕ} (hn : 1≤n) :
    W3WeilPrime.term χ (dual x a) n =
      (((ArithmeticFunction.vonMangoldt n/Real.sqrt n : ℝ) : ℂ) *
        (χ n * ((1 - taper x n : ℝ) : ℂ))) * Complex.exp (a * (Real.log n : ℝ)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [W3WeilPrime.term,dual,ramp_log_nat hx n hn,ramp_nonpos (Real.log_pos hx).le
    (neg_nonpos.mpr (Real.log_nonneg hn')),Complex.ofReal_zero,zero_mul,mul_zero,add_zero]
  ring

theorem ramp_integral {l : ℝ} (hl : 0<l) {w : ℂ} (hw : w.re<0) :
    (∫ v : ℝ, (ramp l v : ℂ)*Complex.exp (w*v)) =
      (Complex.exp (w*l)-Complex.exp (w*(2*l)))/(w^2*(l:ℂ)) := by
  have wn : w≠0 := by intro e; simp [e] at hw
  have ln : (l:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hl.ne'
  let b := 2*l
  let f := fun v : ℝ => (((v:ℂ)-(l:ℂ))/(l:ℂ))*Complex.exp (w*v)
  let g := fun v : ℝ => Complex.exp (w*v)
  have cf : Continuous f := by unfold f; fun_prop
  have eqn (v : ℝ) : (ramp l v : ℂ)*Complex.exp (w*v) =
      (Ioc l b).indicator f v + (Ioi b).indicator g v := by
    by_cases h : v≤l
    · have nb : ¬b<v := by dsimp [b]; linarith
      simp [ramp,h,indicator_of_notMem (show v∉Ioc l b from fun k => h.not_gt k.1),
        indicator_of_notMem (show v∉Ioi b from nb)]
    · by_cases h' : v≤b
      · simp [ramp,h,show v≤2*l from h',indicator_of_mem (show v∈Ioc l b from ⟨lt_of_not_ge h,h'⟩),
          indicator_of_notMem (show v∉Ioi b from not_lt.mpr h'),f]
      · simp [ramp,h,show ¬v≤2*l from h',indicator_of_notMem (show v∉Ioc l b from fun k => h' k.2),
          indicator_of_mem (show v∈Ioi b from lt_of_not_ge h'),g]
  have fact : (∫ v in l..b, f v) =
      (((b:ℂ)-l)/l/w-1/(l*w^2))*Complex.exp (w*b) -
        (((l:ℂ)-l)/l/w-1/(l*w^2))*Complex.exp (w*l) := by
    let P := fun z : ℂ => ((z-l)/l/w-1/(l*w^2))*Complex.exp (w*z)
    have dP (z : ℂ) : HasDerivAt P (((z-l)/l)*Complex.exp (w*z)) z := by
      have e := (((((hasDerivAt_id z).sub_const (l:ℂ)).div_const (l:ℂ)).div_const w).sub_const
        (1/((l:ℂ)*w^2))).mul (((hasDerivAt_id z).const_mul w).cexp)
      convert e using 1
      · rfl
      · simp only [id_eq,mul_one]
        field_simp [wn,ln]
        ring
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t : ℝ => P t)
    · exact fun t _ => (dP t).comp_ofReal
    · exact cf.intervalIntegrable _ _
  simp_rw [eqn]
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr cf.integrableOn_Ioc)
    ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi hw b)),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    ←intervalIntegral.integral_of_le (show l≤b by dsimp [b]; linarith),fact]
  rw [integral_exp_mul_complex_Ioi hw b]
  dsimp [b]
  push_cast
  field_simp [wn,ln]
  ring

theorem paperFT_dual {x : ℝ} (hx : 1<x) (a z : ℂ) (hw : (a+Complex.I*z).re<0) :
    paperFT (dual x a) z = smoothingKernel x (a+Complex.I*z) := by
  unfold paperFT
  have e (v : ℝ) : dual x a v * Complex.exp (Complex.I*z*v) =
      (ramp (Real.log x) v:ℂ)*Complex.exp ((a+Complex.I*z)*v) := by
    rw [dual,mul_assoc,←Complex.exp_add,add_mul]
  simp_rw [e]
  exact ramp_integral (Real.log_pos hx) hw

end W5Selberg
