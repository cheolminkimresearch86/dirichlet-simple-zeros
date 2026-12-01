module

public import SelectedAnalysis.W5SelbergRamp
public import SelectedAnalysis.W5FormulaPrime

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open W2Coeff W3Log W3Actual W2Mean SelectedEnergy.Analytic
open scoped BigOperators
namespace W5Selberg

def vM {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun m => (χ m : ℂ)*(ArithmeticFunction.vonMangoldt m : ℂ)) s n

theorem vM_exp {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) {n : ℕ} (hn : 0<n) :
    vM χ s n =
      (χ n : ℂ)*(ArithmeticFunction.vonMangoldt n : ℂ)*Complex.exp (-s*(Real.log n:ℝ)) := by
  have zn : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have lr : Complex.log (n:ℂ) = (Real.log n:ℝ) := by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; rfl, ←Complex.ofReal_log (show 0≤(n:ℝ) by positivity)]
  rw [vM,LSeries.term_of_ne_zero hn.ne',Complex.cpow_def_of_ne_zero zn,lr,div_eq_mul_inv,←Complex.exp_neg]
  congr 2 <;> ring

def truncated {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) : ℂ :=
  ∑ i : Fin (W2A6.N T), (taper (X T) (i.val+1):ℂ)*vM χ s (i.val+1)

theorem truncated_re {q : ℕ} (χ : DirichletCharacter ℂ q) (T σ t : ℝ) :
    (truncated χ T (horizontal σ t)).re = derivativePolynomial χ T t σ := by
  unfold truncated derivativePolynomial
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let n := i.val+1
  let l := Real.log n
  change ((taper (X T) n:ℂ)*vM χ (horizontal σ t) n).re =
    (taper (X T) n*ArithmeticFunction.vonMangoldt n*(χ n*osc (-freq i) t).re)*Real.exp (-l*σ)
  rw [vM_exp χ _ (by dsimp [n]; omega)]
  have fe : freq i = l := by simp [freq,l,n]
  have ee : Complex.exp (-(horizontal σ t)*(l:ℂ)) =
      (Real.exp (-l*σ):ℝ)*osc (-freq i) t := by
    rw [fe,osc,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    simp only [horizontal,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  change ((taper (X T) n:ℂ)*((χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*
    Complex.exp (-(horizontal σ t)*(l:ℂ)))).re = _
  rw [ee]
  have shift : (taper (X T) n:ℂ)*((χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*
      ((Real.exp (-l*σ):ℝ)*osc (-freq i) t)) =
      ((taper (X T) n * ArithmeticFunction.vonMangoldt n * Real.exp (-l*σ):ℝ):ℂ) *
        (χ n * osc (-freq i) t) := by push_cast; ring
  rw [shift,Complex.re_ofReal_mul]
  ring

theorem euler_term {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1<x) (s : ℂ) (n : ℕ) :
    W3WeilPrime.term χ (dual x (1/2-s)) n = vM χ s n - (taper x n : ℂ)*vM χ s n := by
  by_cases hn : n=0
  · simp [hn,W3WeilPrime.term,vM,LSeries.term]
  have hn' : 0<n := Nat.pos_of_ne_zero hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn'
  have sq : (Real.sqrt n : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne'
  let l := Real.log n
  have ex : Complex.exp (((1/2:ℂ)-s)*(l:ℂ)) =
      (Real.sqrt n:ℂ)*Complex.exp (-s*(l:ℂ)) := by
    have e : Real.exp (l/2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos pos]
      congr 1; dsimp [l]; ring
    rw [←e,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; push_cast; ring
  rw [prime_at_ramp χ hx _ hn',vM_exp χ _ hn']
  change _ * Complex.exp (((1/2:ℂ)-s)*(l:ℂ)) = _
  rw [ex,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  dsimp [l]
  field_simp [sq] <;> ring

private theorem taper_support {T : ℝ} (hx : 1<X T) {n : ℕ} (hn : n∉Finset.range (W2A6.N T+1)) :
    taper (X T) n = 0 := by
  have hn' : W2A6.N T < n := by simpa [Finset.mem_range] using hn
  have z : (X T)^2 < n := by
    exact (Nat.lt_floor_add_one ((X T)^2)).trans_le (by
      change (W2A6.N T:ℝ)+1≤n
      exact_mod_cast Nat.succ_le_of_lt hn')
  have g : X T ≤ (X T)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (by linarith : 0≤X T)]
  simp [taper,not_le.mpr (g.trans_lt z),not_le.mpr z]

theorem euler_complement {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ≠1)
    {T : ℝ} (hx : 1<X T) {s : ℂ} (hs : 1<s.re) :
    Summable (W3WeilPrime.term χ (dual (X T) (1/2-s))) ∧
    -(∑' n, W3WeilPrime.term χ (dual (X T) (1/2-s)) n) =
      deriv χ.LFunction s / χ.LFunction s + truncated χ T s := by
  let g := fun n => (taper (X T) n : ℂ)*vM χ s n
  have hzero (n : ℕ) (hz : n∉Finset.range (W2A6.N T+1)) : g n=0 := by
    simp [g,taper_support hx hz]
  have sg : Summable g := summable_of_ne_finset_zero hzero
  have val : ∑' n, g n = truncated χ T s := by
    rw [tsum_eq_sum hzero,Finset.sum_range_succ']
    have z : g 0=0 := by simp [g,vM,LSeries.term]
    rw [z,add_zero]
    exact (Fin.sum_univ_eq_sum_range (fun m => g (m+1)) (W2A6.N T)).symm
  have sf : Summable (vM χ s) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have term : W3WeilPrime.term χ (dual (X T) (1/2-s)) = fun n => vM χ s n-g n :=
    funext (euler_term χ hx s)
  rw [term]
  refine ⟨sf.sub sg,?_⟩
  rw [sf.tsum_sub sg,val]
  have r := W5Formula.neg_logDeriv_LFunction_eq hn hs
  change -(deriv χ.LFunction s / χ.LFunction s) = ∑' n, vM χ s n at r
  rw [←r]; ring

/-- Substitution of the actual GRH zero on the left side of E, in the exact
positive angular Fourier convention. -/
theorem dual_at_zero {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {x : ℝ} (hx : 1<x) {s : ℂ} (hs : 1/2<s.re) (z : carrier d j) :
    paperFT (dual x (1/2-s)) ((z.val-1/2)/Complex.I) =
      smoothingKernel x (z.val-s) := by
  have e : 1/2-s + Complex.I*((z.val-1/2)/Complex.I) = z.val-s := by
    field_simp [Complex.I_ne_zero] <;> ring
  rw [paperFT_dual hx _ _ (by rw [e,Complex.sub_re,grh j z z.property.2.1 z.property.2.2 z.property.1]; linarith),e]

end W5Selberg
