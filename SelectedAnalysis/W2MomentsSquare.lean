module

public import SelectedAnalysis.W2MomentsConstant

public section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators Topology
open Filter W2Mean
namespace W2Moments

theorem variance_le {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) {a T M : ℝ}
    (ha : a < 1) (hT : 1 < T) (hM : 0 ≤ M)
    (hK : ∀ u ∈ Set.Icc (0:ℝ) 1, |K u| ≤ M) :
    longVariance χ K a T ≤ M^2 * (1 + Real.log (length a T)) := by
  let N := length a T
  have hN := length_le ha.le hT.le
  unfold longVariance longCoeff W2Coeff.longVec
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖W2Coeff.longAt χ K T (W2Scales.Z T) (i+1)‖^2) N]
  calc
    _ ≤ ∑ i ∈ Finset.range N, M^2 * (1 / ((i:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpi : ((i+1 : ℕ):ℝ) ≤ T := (show ((i+1 : ℕ):ℝ) ≤ N by exact_mod_cast Finset.mem_range.mp hi).trans hN
      have hu : Real.log (i+1:ℕ)/Real.log T ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos hT).le,
         (div_le_one (Real.log_pos hT)).2 (Real.log_le_log (by positivity) hpi)⟩
      have h := W2Coeff.longAt_bound χ K hT (Nat.succ_pos i) hpi hM (hK _ hu) (z:=W2Scales.Z T)
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
      rw [div_pow,Real.sq_sqrt (by positivity)]
      push_cast
      ring
    _ = M^2 * (harmonic N : ℝ) := by simp [harmonic,Finset.mul_sum,one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (sq_nonneg _)

/-- The logarithmic square is harmless for all fixed bandwidths a<1.
No prime number theorem or convergence of the prime square sum is used. -/
theorem length_loss_sq {a : ℝ} (ha : a < 1) :
    Tendsto (fun T : ℝ => T^a * (1+Real.log T)^2 / T) atTop (𝓝 0) := by
  have hv := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr ha)).tendsto_div_nhds_zero
  have hv' : Tendsto (fun T : ℝ => 4 * ((Real.log T)^2/T^(1-a))) atTop (𝓝 0) := by
    simpa only [Real.rpow_two,mul_zero] using hv.const_mul (4:ℝ)
  apply squeeze_zero' _ _ hv'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with T ht hl
    have hq : (1+Real.log T)^2 ≤ 4*(Real.log T)^2 := by nlinarith [sq_nonneg (Real.log T-1)]
    rw [Real.rpow_sub ht,Real.rpow_one]
    calc
      _ ≤ T^a * (4*(Real.log T)^2) / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg ht.le a)) ht.le
      _ = _ := by field_simp [ht.ne',(Real.rpow_pos_of_pos ht a).ne'] <;> ring

theorem diagonal_eq_variance {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T : ℝ) :
    diag (longCoeff χ K a T) (longCoeff χ K a T) = (longVariance χ K a T : ℂ) := by
  unfold diag longVariance
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Complex.star_def,Complex.ofReal_pow] using (Complex.mul_conj' (longCoeff χ K a T i))

theorem cross_minus_variance {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => crossMean (longCoeff χ K a T) (longCoeff χ K a T) T T -
      (longVariance χ K a T:ℂ)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hK⟩ := kernel_bound hc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun T : ℝ => (4*M^2)*(T^a*(1+Real.log T)^2/T)) atTop (𝓝 0) by
       simpa using (length_loss_sq ha).const_mul (4*M^2))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  let c := longCoeff χ K a T
  let N := length a T
  have hTp : 0 < T := by linarith
  have hN : 0 < N := (Nat.floor_pos).mpr (Real.one_le_rpow hT.le ha0)
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog : 1+Real.log (N:ℝ) ≤ 1+Real.log T :=
    add_le_add_right (Real.log_le_log (by positivity) (length_le ha.le hT.le)) 1
  have hlogn : 0 ≤ 1+Real.log (N:ℝ) := by linarith [Real.log_nonneg hNr]
  have hlogt : 0 ≤ 1+Real.log T := by linarith [Real.log_nonneg hT.le]
  have h := elementary_log c c T T hN hTp
  rw [← diagonal_eq_variance]
  refine h.trans ?_
  change _ * Real.sqrt (longVariance χ K a T) * Real.sqrt (longVariance χ K a T) ≤ _
  have hv : 0 ≤ longVariance χ K a T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_assoc _ (Real.sqrt _), Real.mul_self_sqrt hv]
  have hle : (N:ℝ) ≤ T^a := Nat.floor_le (Real.rpow_nonneg hTp.le a)
  calc
    _ ≤ (4*(T^a)/T)*(1+Real.log T)*(M^2*(1+Real.log T)) := by
      apply mul_le_mul
      · exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hTp.le) hlog hlogn (by positivity)
      · exact (variance_le χ K ha hT hM hK).trans (mul_le_mul_of_nonneg_left hlog (sq_nonneg _))
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity
    _ = _ := by ring

theorem avg_add (S H : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg S H (fun t => f t + g t) = avg S H f + avg S H g := by
  simp [avg,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),mul_add]

theorem avg_mul_const (S H : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    avg S H (fun t => c * f t) = c * avg S H f := by simp [avg]; ring

theorem second_identity {N : ℕ} (b : Fin N → ℂ) (d S H : ℝ) (hH : 0 < H) :
    avg S H (fun t => Dpoly d b t ^ 2) =
      (d:ℂ)^2 - 2*d*avg S H (dp b) - 2*d*star (avg S H (dp b)) +
        avg S H (fun t => dp b t ^ 2) + star (avg S H (fun t => dp b t ^ 2)) +
        2*crossMean b b S H := by
  have h (t : ℝ) : Dpoly d b t^2 =
      (d:ℂ)^2 - (2*d)*dp b t - (2*d)*star (dp b t) + (dp b t)^2 +
        star ((dp b t)^2) + 2*(dp b t*star (dp b t)) := by
    simp only [Dpoly,star_pow]; ring
  simp_rw [h]
  have hb := dp_cont b
  have hb' : Continuous (fun t => star (dp b t)) := hb.star
  have hbb := hb.mul hb'
  have hb2 := hb.pow 2
  have hb2' := hb2.star
  have hbd := (show Continuous (fun _ : ℝ => 2*(d:ℂ)) from continuous_const).mul hb
  have hbd' := (show Continuous (fun _ : ℝ => 2*(d:ℂ)) from continuous_const).mul hb'
  let c0 : ℝ → ℂ := fun _ => (d:ℂ)^2
  let u : ℝ → ℂ := fun t => (2*(d:ℂ))*dp b t
  let v : ℝ → ℂ := fun t => (2*(d:ℂ))*star (dp b t)
  let w : ℝ → ℂ := fun t => dp b t^2
  let z : ℝ → ℂ := fun t => star (w t)
  let k : ℝ → ℂ := fun t => 2*(dp b t * star (dp b t))
  have h₁ := avg_sub S H (f:=c0) (g:=u) continuous_const hbd
  have h₂ := avg_sub S H (f:=c0-u) (g:=v) (continuous_const.sub hbd) hbd'
  have h₃ := avg_add S H (f:=c0-u-v) (g:=w) ((continuous_const.sub hbd).sub hbd') hb2
  have h₄ := avg_add S H (f:=c0-u-v+w) (g:=z) (((continuous_const.sub hbd).sub hbd').add hb2) hb2'
  have h₅ := avg_add S H (f:=c0-u-v+w+z) (g:=k) ((((continuous_const.sub hbd).sub hbd').add hb2).add hb2') (continuous_const.mul hbb)
  change avg S H (c0-u-v+w+z+k) = _
  calc
    _ = _ := h₅
    _ = _ := congrArg (fun x => x + avg S H k) h₄
    _ = _ := congrArg (fun x => x + avg S H z + avg S H k) h₃
    _ = _ := congrArg (fun x => x + avg S H w + avg S H z + avg S H k) h₂
    _ = _ := congrArg (fun x => x - avg S H v + avg S H w + avg S H z + avg S H k) h₁
    _ = _ := by
      dsimp only [c0,u,v,w,z,k]
      simp only [avg_const S hH.ne', avg_mul_const, avg_star]
      rfl

/-- P=1 in A2 with its exact finite prime variance as moving main term.
All analytic errors in the time mean tend to zero for every fixed 0≤a<1. -/
theorem A2_one_remainder {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (fun t => Dpoly (K 0) (longCoeff χ K a T) t ^ 2) -
       ((K 0 : ℂ)^2 + 2*(longVariance χ K a T:ℂ))) atTop (𝓝 0) := by
  have ⟨h1,h2⟩ := means_vanish χ ha hc
  have h3 := cross_minus_variance χ ha0 ha hc
  let d : ℂ := K 0
  have he : ∀ᶠ T : ℝ in atTop, avg T T (fun t => Dpoly (K 0) (longCoeff χ K a T) t ^ 2) -
       ((K 0 : ℂ)^2 + 2*(longVariance χ K a T:ℂ)) =
       -(2*d)*avg T T (B χ K a T) - (2*d)*star (avg T T (B χ K a T)) +
       avg T T (fun t => B χ K a T t^2) + star (avg T T (fun t => B χ K a T t^2)) +
       2*(crossMean (longCoeff χ K a T) (longCoeff χ K a T) T T - (longVariance χ K a T:ℂ)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [second_identity _ _ _ _ ht]
    unfold B
    dsimp [d]; ring
  apply Filter.Tendsto.congr' (he.mono fun _ e => e.symm)
  simpa using (((((h1.const_mul (-(2*d))).sub (h1.star.const_mul (2*d))).add h2).add h2.star).add
    (h3.const_mul 2))

end W2Moments
