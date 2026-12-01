module

public import SelectedAnalysis.W3Wide
public import SelectedAnalysis.W3ZeroShell

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open W2ComponentCount W2Coeff SelectedEnergy.Analytic W3EndMajorant

namespace W3Wide
variable {q J : ℕ} [NeZero q]

def binWeight (n : ℤ) : ℝ := 1 / (1+|(n:ℝ)|)^2
theorem binWeight_nonneg (n : ℤ) : 0 ≤ binWeight n := by unfold binWeight; positivity

theorem binWeight_summable : Summable binWeight := by
  have hh : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff (f:=fun k : ℕ => 1/(k:ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  apply Summable.of_nat_of_neg <;> simpa [binWeight,add_comm] using hh

private theorem weighted_square {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*f i)^2 ≤ (∑ i ∈ s,w i) * ∑ i ∈ s,w i * (f i)^2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => by rw [mul_pow]; ring_nf; rfl)

private theorem weighted_fourth {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i*f i)^4 ≤ (∑ i ∈ s,w i)^3 * ∑ i ∈ s,w i * (f i)^4 := by
  have h1 := weighted_square s w f hw
  have h2 := weighted_square s w (fun i => (f i)^2) hw
  calc _ = ((∑ i ∈ s,w i*f i)^2)^2 := by ring
       _ ≤ ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
       _ = (∑ i ∈ s, w i)^2 * (∑ i ∈ s, w i * (f i)^2)^2 := mul_pow ..
       _ ≤ _ := by
         apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq
         simp only [←pow_mul]
         ring

theorem bin_decay (K : SchwartzMap ℝ ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ x : ℝ, |K x| ≤ M * binWeight (round x) := by
  obtain ⟨C,hC,hh⟩ := W3ZeroShell.decay5 K
  refine ⟨4*C, by positivity, fun x => ?_⟩
  have hr := abs_sub_round x
  have hn : 1+|(round x:ℝ)| ≤ 2*(1+|x|) := by
    have h := abs_abs_sub_abs_le_abs_sub (round x:ℝ) x
    rw [abs_sub_comm (round x:ℝ) x] at h
    linarith [le_abs_self (|(round x:ℝ)| - |x|),abs_nonneg x]
  have hp : (1+|(round x:ℝ)|)^2 ≤ 4*(1+|x|)^5 := by
    calc _ ≤ (2*(1+|x|))^2 := pow_le_pow_left₀ (by positivity) hn _
         _ = 4*(1+|x|)^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg x] : 1 ≤ 1+|x|) (by decide : 2 ≤ 5)) (by norm_num)
  unfold binWeight
  rw [←mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  calc |K x| * _ ≤ |K x| * (4*(1+|x|)^5) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
       _ = 4*((1+|x|)^5*|K x|) := by ring
       _ ≤ 4*C := by linarith only [hh x]

private theorem kernel_bin (K : ℝ → ℝ) (M : ℝ) (hn : 0 ≤ M)
    (hk : ∀ x, |K x| ≤ M * binWeight (round x))
    (S : Finset ℤ) (x : ℝ) (hi : round x ∈ S) :
    |K x| ≤ M * ∑ n ∈ S, binWeight n * cell (x - n) := by
  apply (hk x).trans
  apply mul_le_mul_of_nonneg_left _ hn
  have hh : cell (x - (round x:ℝ)) = 1 := if_pos (abs_sub_round x)
  calc _ = binWeight (round x) * cell (x - (round x:ℝ)) := by rw [hh,mul_one]
       _ ≤ _ := Finset.single_le_sum (f := fun n : ℤ => binWeight n * cell (x - (n:ℝ))) (fun n _ => mul_nonneg (binWeight_nonneg _) (cell_nonneg _)) hi

private theorem pointwise_bins (d : Family q J) (j : Fin J) (K : ℝ→ℝ) (T v : ℝ)
    (S : Finset ℤ) (M : ℝ) (hn : 0 ≤ M) (hk : ∀ x, |K x| ≤ M*binWeight (round x))
    (hs : ∀ z ∈ zeros d j T, round (v - cT T*z.im) ∈ S) :
    |actualD d j K T v| ≤ M*∑ n ∈ S, binWeight n*actualD d j cell T (v-n) := by
  classical
  let Z := (zeros_finite d j T).toFinset
  let m (z : ℂ) := ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ)
  change |∑ z ∈ Z,m z*K (v-cT T*z.im)| ≤ _
  calc _ ≤ ∑ z ∈ Z, |m z*K (v-cT T*z.im)| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ z ∈ Z, m z * (M * ∑ n ∈ S, binWeight n * cell ((v-cT T*z.im)-n)) := by
          apply Finset.sum_le_sum
          intro z hz
          have hm : 0 ≤ m z := Nat.cast_nonneg _
          rw [abs_mul,abs_of_nonneg hm]
          exact mul_le_mul_of_nonneg_left (kernel_bin K M hn hk _ _ (hs z ((zeros_finite d j T).mem_toFinset.mp hz))) hm
       _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          change (∑ z ∈ Z,m z*(M*(binWeight n * cell ((v-cT T*z.im)-n)))) =
            M*(binWeight n * ∑ z ∈ Z,m z*cell ((v-n)-cT T*z.im))
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          rw [show (v-cT T*z.im)-(n:ℝ)=v-n-cT T*z.im by ring]
          ring


/-- A uniform fourth-moment comparison for any Schwartz K. Only the fixed
actual microscopic cell count on the full real line occurs on the right. -/
theorem fourth_to_cell (K : SchwartzMap ℝ ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J) {T : ℝ},
      1 < T → 1 ≤ cT T →
      (∫ v in Ioc (cT T*T) (2*(cT T*T)), actualD d j K T v ^ 4) ≤
        B * ∫ v : ℝ, actualD d j cell T v ^ 4 := by
  classical
  obtain ⟨M,hM,hK⟩ := bin_decay K
  let W := ∑' n, binWeight n
  have hW : 0 ≤ W := tsum_nonneg binWeight_nonneg
  refine ⟨M^4*W^4,by positivity,?_⟩
  intro q J _ d j T hT hc
  let V := cT T*T
  let N : ℤ := ⌈V+1⌉
  let S : Finset ℤ := Finset.Icc (-N) N
  let U := Ioc V (2*V)
  let D := actualD d j cell T
  let A := M^4*W^3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have sw : ∑ n ∈ S, binWeight n ≤ W := binWeight_summable.sum_le_tsum _ (fun n _ => binWeight_nonneg n)
  have nn : ∀ x, 0 ≤ D x := actual_nonneg d j cell_nonneg T
  have posc : 0 ≤ cT T := by linarith
  have bins (v : ℝ) (hv : v∈U) (z : ℂ) (hz : z∈zeros d j T) : round (v-cT T*z.im) ∈ S := by
    have zl : V ≤ cT T*z.im := mul_le_mul_of_nonneg_left hz.2.2.1.le posc
    have zu : cT T*z.im ≤ 2*V := by
      dsimp [V]
      linarith only [mul_le_mul_of_nonneg_left hz.2.2.2.1 posc]
    have hv' : V < v ∧ v ≤ 2*V := hv
    have hround := abs_le.mp (abs_sub_round (v-cT T*z.im))
    have hceil : V+1 ≤ (N:ℝ) := Int.le_ceil _
    apply Finset.mem_Icc.mpr
    constructor
    · have h : -(N:ℝ) ≤ (round (v-cT T*z.im) : ℝ) := by linarith [hround.2]
      exact_mod_cast h
    · have h : (round (v-cT T*z.im) : ℝ) ≤ (N:ℝ) := by linarith [hround.1]
      exact_mod_cast h
  have point (v : ℝ) (hv : v∈U) :
      actualD d j K T v^4 ≤ A * ∑ n ∈ S,binWeight n*D (v-n)^4 := by
    have g := pointwise_bins d j K T v S M hM hK (bins v hv)
    have wp := weighted_fourth S binWeight (fun n => D (v-n)) (fun n _ => binWeight_nonneg n)
    calc _ = |actualD d j K T v|^4 := (Even.pow_abs (by decide : Even 4) _).symm
         _ ≤ (M * ∑ n ∈ S, binWeight n*D (v-n))^4 := pow_le_pow_left₀ (abs_nonneg _) g _
         _ ≤ M^4*((∑ n ∈ S,binWeight n)^3*∑ n ∈ S,binWeight n*D (v-n)^4) := by
           rw [mul_pow]; exact mul_le_mul_of_nonneg_left wp (by positivity)
         _ ≤ _ := by
           dsimp [A]; rw [←mul_assoc]
           apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun n _ => mul_nonneg (binWeight_nonneg _) (by positivity))
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => binWeight_nonneg n)) sw _) (by positivity)
  have intD : Integrable (fun v => D v ^ 4) := cell_fourth_integrable d j hc
  have itr (n : ℤ) : Integrable (fun v : ℝ => D (v-n)^4) := intD.comp_sub_right n
  let F (n : ℤ) (v : ℝ) := binWeight n * D (v-n)^4
  have fi (n : ℤ) : Integrable (F n) := (itr n).const_mul _
  have fiU : IntegrableOn (fun v => ∑ n ∈ S,F n v) U :=
    (integrable_finsetSum S (fun n _ => fi n)).integrableOn
  have hi := setIntegral_mono_on (s:=U) ((actual_cont d j K.continuous T).pow 4).integrableOn_Ioc
    (fiU.const_mul A) measurableSet_Ioc point
  rw [integral_const_mul,integral_finsetSum S (fun n _ => (fi n).integrableOn)] at hi
  have hsum (n : ℤ) : (∫ v in U,F n v) ≤ binWeight n * ∫ v,D v ^ 4 := by
    rw [show (∫ v in U,F n v) = binWeight n*(∫ v in U,D (v-n)^4) from integral_const_mul ..]
    apply mul_le_mul_of_nonneg_left _ (binWeight_nonneg n)
    apply (setIntegral_le_integral (itr n) (.of_forall (fun _ => by positivity))).trans_eq
    exact integral_sub_right_eq_self (fun x => D x ^ 4) _
  refine hi.trans ?_
  calc _ ≤ A * ∑ n ∈ S, binWeight n * ∫ v, D v^4 :=
           mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hsum n)) hA
       _ ≤ A * (W * ∫ v,D v^4) := by
           rw [←Finset.sum_mul]
           gcongr
       _ = M^4*W^4*(∫ v,D v^4) := by dsimp [A]; ring



/-- Transfer the normalized all-line count bound into the exact fourth
moment argument of W2SquareWinner.actual_selected. -/
theorem from_normalized_cell (d : Family q J) (j : Fin J) (K : SchwartzMap ℝ ℝ)
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      (cT T*T)⁻¹ * (∫ v : ℝ, actualD d j cell T v ^ 4) ≤ B) :
    ∃ M : ℝ, ∀ᶠ T : ℝ in atTop, (∫ v : ℝ, actualD d j K T v ^ 4 ∂W2Window.mu T) ≤ M := by
  obtain ⟨B,hB,hd⟩ := h
  obtain ⟨A,hA,ha⟩ := fourth_to_cell K
  refine ⟨A*B,?_⟩
  filter_upwards [hd, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)] with T ht hT hc
  have hcp : 1 ≤ cT T := (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).2 (by simpa using hc)
  have hV : 0 < cT T*T := mul_pos (by linarith) (by linarith)
  rw [W2Window.mu,W2Window.window,if_pos hV,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hV.le,smul_eq_mul,←two_mul]
  apply (mul_le_mul_of_nonneg_left (ha d j hT hcp) (inv_pos.mpr hV).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht hA

end W3Wide
