module

public import SelectedAnalysis.W5Final

@[expose] public section

noncomputable section
open W2Mean W2Calls W2Coeff W5Selberg W3Log W2Window W2Moments
open Filter Set MeasureTheory SelectedEnergy.Mertens
open scoped Topology BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
namespace W7Prime
variable {q : ℕ}

def coeffAt (χ : DirichletCharacter ℂ q) (T : ℝ) (i : Fin (W2A6.N T)) : ℂ :=
  let n := i.val+1
  ((taper (X T) n * ArithmeticFunction.vonMangoldt n *
    (n:ℝ)^(-(1/2+1/Real.log (X T)):ℝ)) : ℝ) * (χ n : ℂ)

theorem truncated_dp (χ : DirichletCharacter ℂ q) (T t : ℝ) :
    truncated χ T (horizontal (1/2+1/Real.log (X T)) t) = dp (coeffAt χ T) t := by
  unfold truncated dp
  apply Finset.sum_congr rfl
  intro i _
  let n := i.val+1
  let l := Real.log n
  let σ := 1/2+1/Real.log (X T)
  have hn : (0:ℝ)<n := by dsimp [n];positivity
  have fe : freq i = l := by simp [freq,l,n]
  have ee : Complex.exp (-(horizontal σ t)*(l:ℂ)) =
      (Real.exp (-l*σ):ℝ)*osc (-freq i) t := by
    rw [fe,osc,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    simp only [horizontal,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  rw [vM_exp χ _ (Nat.succ_pos _)]
  change (taper (X T) n:ℂ)*((χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ)*
    Complex.exp (-(horizontal σ t)*(l:ℂ))) = _
  rw [ee]
  change _ = ((taper (X T) n * ArithmeticFunction.vonMangoldt n * (n:ℝ)^(-σ):ℝ):ℂ)*χ n*_
  rw [Real.rpow_def_of_pos hn, show Real.log (n:ℝ)*(-σ) = -l*σ by dsimp [l];ring]
  push_cast;ring

theorem coeff_le (χ : DirichletCharacter ℂ q) {T : ℝ} (hx : 1<X T) (i : Fin (W2A6.N T)) :
    ‖coeffAt χ T i‖^2 ≤ Real.log (W2A6.N T) * (coeff (i.val+1)+extra (i.val+1)) := by
  let n := i.val+1
  let N := W2A6.N T
  let R := (n:ℝ)^(-(1/2+1/Real.log (X T)):ℝ)
  have hp : (0:ℝ)<n := by dsimp [n];positivity
  have hone : (1:ℝ)≤n := by exact_mod_cast Nat.succ_pos _
  have Rn : 0≤R := Real.rpow_nonneg hp.le _
  have R2 : R^2 ≤ (n:ℝ)⁻¹ := by
    unfold R
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hone
    push_cast
    linarith [one_div_pos.mpr (Real.log_pos hx)]
  let L := ArithmeticFunction.vonMangoldt n
  have Ln : 0≤L := ArithmeticFunction.vonMangoldt_nonneg
  have LL : L≤Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log hp (by exact_mod_cast i.isLt))
  have Lmass : L/(n:ℝ) = coeff n+extra n := by
    by_cases hp : n.Prime <;> simp [coeff,extra,primeLog,L,hp,ArithmeticFunction.vonMangoldt_apply_prime]
  have ht := taper_bounds hx n
  have nn : 0 ≤ taper (X T) n*L*R := mul_nonneg (mul_nonneg ht.1 Ln) Rn
  have cb : ‖χ (n:ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have bound : ‖coeffAt χ T i‖ ≤ L*R := by
    change ‖((taper (X T) n*L*R : ℝ):ℂ)*(χ n:ℂ)‖ ≤ L*R
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
    exact (mul_le_of_le_one_right nn cb).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left Ln ht.2) Rn)
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  rw [mul_pow]
  calc _ ≤ (Real.log N*L)*(n:ℝ)⁻¹ :=
           mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right LL Ln]) R2 (sq_nonneg _) (mul_nonneg (Ln.trans LL) Ln)
       _ = _ := by rw [←Lmass];ring

theorem diagonal (χ : DirichletCharacter ℂ q) {T : ℝ} (hx : 1<X T) :
    ∑ i, ‖coeffAt χ T i‖^2 ≤ Real.log (W2A6.N T)*(primeSum (W2A6.N T)+∑' n, extra n) := by
  let N := W2A6.N T
  have hN : 0<N := Nat.floor_pos.mpr (one_le_pow₀ hx.le)
  have hl : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  apply (Finset.sum_le_sum (fun i _ => coeff_le χ hx i)).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hl
  apply add_le_add _ (W2PowerCosts.extra_sum_fin _)
  change ∑ i : Fin N, coeff (i.val+1) ≤ primeSum N
  rw [Fin.sum_univ_eq_sum_range (fun i => coeff (i+1)), primeSum, Finset.sum_range_succ']
  simp [coeff,primeLog]

theorem square_mean (χ : DirichletCharacter ℂ q) :
    ∃ A : ℝ, ∀ᶠ T : ℝ in atTop, meanSquare (coeffAt χ T) T T ≤ A*(Real.log (X T))^2 := by
  obtain ⟨C,hC,hc⟩ := prime_mertens
  let E := ∑' n, extra n
  have Ep : 0≤E := tsum_nonneg extra_nonneg
  refine ⟨4*(2+C+E),?_⟩
  have hlen := W2Scales.length_loss (a:=0) (by norm_num) 1 (fun T:ℝ => ⌊(X T)^2⌋₊) (by
    filter_upwards with T
    simpa [X,W,W2Scales.X,W2Scales.W] using Nat.floor_le (sq_nonneg (X T)))
  have herr : Tendsto (fun T : ℝ => loss (W2A6.N T) T) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(4:ℝ))).mul hlen using 1
    · ext T; unfold loss W2A6.N; ring
    · ring
  filter_upwards [eventually_gt_atTop (0:ℝ), W2Scales.X_atTop.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp W2Scales.X_atTop).eventually_ge_atTop 1,
    herr.eventually_lt_const (by norm_num : (0:ℝ)<1)] with T ht hx hxlog he
  let N := W2A6.N T
  have hN : 0<N := Nat.floor_pos.mpr (one_le_pow₀ hx.le)
  have lN : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have d := diagonal χ hx
  have h := (le_abs_self _).trans (relative_square (coeffAt χ T) T T hN ht)
  have a0 : 0 ≤ ∑ i, ‖coeffAt χ T i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have z := mul_le_of_le_one_left a0 he.le
  have m := (le_abs_self _).trans (hc N hN)
  have hl : Real.log N ≤ 2*Real.log (X T) := by
    simpa [Real.log_pow] using (Real.log_le_log (show (0:ℝ)<N by exact_mod_cast hN) (Nat.floor_le (sq_nonneg (X T))))
  change 1≤Real.log (X T) at hxlog
  have l2 : primeSum N+E ≤ (2+C+E)*Real.log (X T) := by
    nlinarith [mul_le_mul_of_nonneg_left hxlog (add_nonneg hC Ep)]
  have := mul_le_mul hl l2 (show 0 ≤ primeSum N+E by
    unfold primeSum; exact add_nonneg (Finset.sum_nonneg fun n _ => div_nonneg (primeLog_nonneg n) n.cast_nonneg) Ep)
      (show 0 ≤ 2*Real.log (X T) by linarith)
  change ∑ i, ‖coeffAt χ T i‖^2 ≤ Real.log N*(primeSum N+E) at d
  linarith only [h,z,d,this,show (2*Real.log (X T))*((2+C+E)*Real.log (X T)) =
    2*(2+C+E)*(Real.log (X T))^2 by ring]

end W7Prime
