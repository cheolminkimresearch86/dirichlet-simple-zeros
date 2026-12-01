module

public import SelectedAnalysis.W2MomentOpposite

@[expose] public section

noncomputable section
namespace W2Moments
open W2Mean Filter Finset
open scoped BigOperators Topology

def factor {n : ℕ} (p : Fin n × Bool) (flag : Bool) : ℕ :=
  if p.2=flag then p.1.val+1 else 1
def number {r n : ℕ} (w : Fin r → Fin n × Bool) (flag : Bool) := ∏ i, factor (w i) flag

theorem positive_factor {n : ℕ} (p : Fin n × Bool) (f : Bool) : 0 < factor p f := by
  unfold factor; split <;> omega

theorem number_mem {r n : ℕ} (hn : 1 ≤ n) (w : Fin r → Fin n × Bool) (f : Bool) :
    number w f ∈ Icc 1 (n^r) := by
  refine mem_Icc.mpr ⟨prod_pos (fun i _ => positive_factor (w i) f),?_⟩
  calc _ ≤ ∏ _i : Fin r, n := prod_le_prod' (fun i _ => by unfold factor; split; exact (w i).1.isLt; exact hn)
       _ = _ := by simp

def wordWave {r n : ℕ} (w : Fin r → Fin n × Bool) (t : ℝ) :=
  osc (-Real.log (number w true)) t * star (osc (-Real.log (number w false)) t)

theorem word_expansion {r n : ℕ} (w : Fin r → Fin n × Bool) (t : ℝ) :
    osc (∑ i, sf (w i)) t = wordWave w t := by
  have lg (f : Bool) : Real.log (number w f) = ∑ i, Real.log (factor (w i) f) := by
    simp only [number,Nat.cast_prod]
    exact Real.log_prod (fun i _ => by exact_mod_cast (positive_factor (w i) f).ne')
  rw [wordWave,osc_star,neg_neg,osc_mul,lg,lg,← sum_neg_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases hh : w i with ⟨j,b⟩
  cases b <;> simp [sf,factor,freq]

theorem word_cont {r n : ℕ} (w : Fin r → Fin n × Bool) : Continuous (wordWave w) :=
  (osc_continuous _).mul (osc_continuous _).star

theorem avg_sum {ι : Type*} [Fintype ι] (S H : ℝ) (c : ι → ℂ) (z : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (z i)) :
    avg S H (fun t => ∑ i, c i * z i t) = ∑ i, c i * avg S H (z i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (f:=fun i t => c i*z i t) (fun i _ => ((continuous_const (y:=c i)).mul (hc i)).intervalIntegrable _ _)]
  simp only [Finset.mul_sum,intervalIntegral.integral_const_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem opposite_finite {q r m n : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (c : Fin r → Fin m → ℂ) {T z : ℝ} (ht : 0<T) (hm : 0<m) (hn : 0<n) (hDz : ((m^r:ℕ):ℝ) ≤ z) :
    let b := W2Coeff.longVec χ K T z n
    let V := ∑ i, ‖b i‖ ^ 2
    let U := fun t : ℝ => ∏ i, ((dp (c i) t).re:ℂ)
    ‖avg T T (fun t => U t * (dp b t * star (dp b t))) - avg T T U * (V:ℂ)‖ ≤
      (∏ i, ∑ j, ‖c i j‖) * ((W2Calls.loss (m^r*n) T + W2Calls.loss (m^r) T)*V) := by
  classical
  let b := W2Coeff.longVec χ K T z n
  let V := ∑ i, ‖b i‖^2
  let U := fun t : ℝ => ∏ i, ((dp (c i) t).re:ℂ)
  let A := fun w : Fin r → Fin m × Bool => ∏ i, sc (c i) (w i)
  let C := (W2Calls.loss (m^r*n) T + W2Calls.loss (m^r) T)*V
  let E := fun t : ℝ => dp b t * star (dp b t)
  have hu (t : ℝ) : U t = ∑ w, A w * wordWave w t := by
    unfold U
    simp_rw [real_wave]
    rw [wave_prod]
    unfold wave; simp only [word_expansion]; rfl
  have hweight (t : ℝ) : U t * E t = ∑ w, A w * (wordWave w t * E t) := by
    rw [hu,Finset.sum_mul]; simp only [mul_assoc]
  have he : ∀ w : Fin r → Fin m × Bool,
      ‖avg T T (fun t => wordWave w t * E t) - avg T T (wordWave w) * (V:ℂ)‖ ≤ C :=
    fun w => word_opposite χ K ht hn (pow_pos hm _) hDz (number_mem hm w true) (number_mem hm w false)
  have cc : Continuous E := (dp_cont b).mul (dp_cont b).star
  change ‖avg T T (fun t => U t * E t) - avg T T U * (V:ℂ)‖ ≤ _
  simp_rw [hweight]
  rw [show U = _ from funext hu,avg_sum T T A wordWave word_cont,
    avg_sum T T A (fun w t => wordWave w t * E t) (fun w => (word_cont w).mul cc),Finset.sum_mul,←sum_sub_distrib]
  have mass : (∑ w, ‖A w‖) = ∏ i, ∑ j, ‖c i j‖ := by
    dsimp [A]; rw [prod_mass]; simp_rw [sc_mass]
  change _ ≤ _*C
  rw [←mass,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  rw [mul_assoc,←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (he w) (norm_nonneg _)

private theorem cost_sum_le {D n : ℕ} {T : ℝ} (hD : 0<D) (hn : 0<n) (hT : 1<T)
    (htop : ((D*n:ℕ):ℝ) ≤ T) :
    W2Calls.loss (D*n) T + W2Calls.loss D T ≤ 8*((D*n:ℕ):ℝ)/T*(1+Real.log T) := by
  have hlow : D ≤ D*n := Nat.le_mul_of_pos_right D hn
  have hp : (0:ℝ) < (D*n:ℕ) := by exact_mod_cast Nat.mul_pos hD hn
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hDtop : (D:ℝ) ≤ T := (show (D:ℝ) ≤ (D*n:ℕ) by exact_mod_cast hlow).trans htop
  have hln := Real.log_le_log hd hDtop
  have hlm := Real.log_le_log hp htop
  have ht : 0<T := by linarith
  have lD := Real.log_nonneg (show (1:ℝ)≤D by exact_mod_cast hD)
  have lDn := Real.log_nonneg (show (1:ℝ)≤(D*n:ℕ) by exact_mod_cast Nat.mul_pos hD hn)
  have lm : (D:ℝ) ≤ (D*n:ℕ) := by exact_mod_cast hlow
  unfold W2Calls.loss
  calc _ ≤ 4*((D*n:ℕ):ℝ)/T*(1+Real.log T) + 4*((D*n:ℕ):ℝ)/T*(1+Real.log T) := by
           gcongr
       _ = _ := by ring

/-- Decorrelation for the opposite-sign quadratic term and arbitrarily many
fixed real short factors, computed from the same V3 coefficients on [T,2T].
The only prime separation used here is eventual Z > X^(2r). -/
theorem opposite_monomial_remainder {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ} (ha0 : 0≤a) (ha : a<1)
    (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (fun t => Umon χs T t * (B χ K a T t * star (B χ K a T t))) -
        avg T T (Umon χs T) * (longVariance χ K a T:ℂ)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hK⟩ := kernel_bound hc
  let a' := (a+1)/2
  have haa : a<a' := by dsimp [a']; linarith
  have hb : a'<1 := by dsimp [a']; linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun T : ℝ => 8*M^2*(T^a'*(1+Real.log T)^2/T)) atTop (𝓝 0) by
      simpa using (length_loss_sq hb).const_mul (8*M^2))
  filter_upwards [eventually_gt_atTop (1:ℝ),W2Scales.W_atTop.eventually_ge_atTop 2,
    W2Scales.X_atTop.eventually_gt_atTop 1,(W2Scales.separated r).eventually_ge_atTop 1,
    W2Scales.fixed_length haa (2*r)] with T hT hw hx hsep hbig
  let x := W2Scales.X T
  let m := ⌊x^2⌋₊
  let D := m^r
  let n := length a T
  have ht : 0<T := by linarith
  have xp : 1<x := hx
  have hm : 0<m := Nat.floor_pos.mpr (one_le_pow₀ xp.le)
  have hn : 0<n := Nat.floor_pos.mpr (Real.one_le_rpow hT.le ha0)
  have hD : 0<D := pow_pos hm _
  have xm : 0<x^(2*r) := pow_pos (by linarith) _
  have hX : (D:ℝ) ≤ x^(2*r) := by
    dsimp [D]; push_cast; rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (sq_nonneg x)) _
  have hz : (D:ℝ) ≤ W2Scales.Z T := hX.trans ((one_le_div xm).mp hsep)
  have en := opposite_finite χ K (fun i => shortC (χs i) T) ht hm hn hz
  have big : (x^(2*r))*((D*n:ℕ):ℝ) ≤ T^a' := by
    have hl : (n:ℝ) ≤ T^a := Nat.floor_le (Real.rpow_nonneg ht.le a)
    push_cast
    calc _ ≤ (x^(2*r))*(x^(2*r)*T^a) := mul_le_mul_of_nonneg_left
              (mul_le_mul hX hl (Nat.cast_nonneg _) xm.le) xm.le
         _ = T^a * x^(2*(2*r)) := by rw [show 2*(2*r)=2*r+2*r by omega, pow_add]; ring
         _ ≤ _ := hbig
  have hnT : ((D*n:ℕ):ℝ) ≤ T := by
    have hxx : 1 ≤ x^(2*r) := one_le_pow₀ xp.le
    have hDnz : (0:ℝ) ≤ (D*n:ℕ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_left hDnz hxx).trans
      (big.trans ((Real.rpow_le_rpow_of_exponent_le hT.le hb.le).trans (Real.rpow_one T).le))
  have he1 := cost_sum_le hD hn hT hnT
  have hL := short_l1_monomial χs hw hx
  have v1 : longVariance χ K a T ≤ M^2*(1+Real.log T) :=
    (variance_le χ K ha hT hM hK).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.log_le_log (by exact_mod_cast hn : 0<(n:ℝ)) (length_le ha.le hT.le)) 1) (sq_nonneg _))
  have vs : 0 ≤ longVariance χ K a T := sum_nonneg fun _ _ => sq_nonneg _
  have lp := add_nonneg (costNonneg (Nat.mul_pos hD hn) ht) (costNonneg hD ht)
  have lp' := lp.trans he1
  refine en.trans ?_
  change _ * ((W2Calls.loss (D*n) T + W2Calls.loss D T)*longVariance χ K a T) ≤ _
  calc _ ≤ x^(2*r) * ((8*((D*n:ℕ):ℝ)/T*(1+Real.log T))*(M^2*(1+Real.log T))) :=
            mul_le_mul hL (mul_le_mul he1 v1 vs lp') (mul_nonneg lp vs) xm.le
       _ = (8*M^2)*((x^(2*r)*((D*n:ℕ):ℝ))*(1+Real.log T)^2/T) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right big (sq_nonneg _)) ht.le) (by positivity)

end W2Moments
