module

public import SelectedAnalysis.W4DecayProfile
public import SelectedAnalysis.W4CosIBP

public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace W4Decay

private theorem H_cont (a : ℝ) : Continuous (H a) :=
  (continuous_sqrt.comp (continuous_const.sub continuous_id)).mul
    (continuous_sqrt.comp (W4Cos.profile_smooth a).continuous)

private theorem H₂_contOn {a b : ℝ} (ha : 0<a) (hb : 0≤b) (hba : b<a) :
    ContinuousOn (H₂ a) (uIcc 0 b) := by
  intro x hx
  rw [uIcc_of_le hb] at hx
  have hp := smooth_P ha ⟨hx.1,hx.2.trans hba.le⟩
  have hP := hp.continuousAt
  have hP' := (hp.derivWithin (m:=2) (by simp)).continuousAt
  have hP'' := ((hp.derivWithin (m:=2) (by simp)).derivWithin (m:=1) (by norm_num)).continuousAt
  have hs : ContinuousAt (fun t : ℝ => √(a-t)) x := by fun_prop
  have hpos : 0 < √(a-x) := sqrt_pos.mpr (by linarith [hx.2])
  exact (((hs.mul hP'').sub (hP'.div hs hpos.ne')).sub (hP.div
    (continuousAt_const.mul (hs.pow 3)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hpos.ne')))).continuousWithinAt

/-- The root singularity is integrated across the interior; taking its supremum
on the entire interval would lose a power of the frequency. -/
theorem osc_bound {a δ w C : ℝ} (ha : 0<a) (ha1 : a<1) (hδ : 0<δ) (hδa : δ≤a)
    (hw : 0<w) (hprod : w*δ=1) (hC : 0<C)
    (hk : ∀ x ∈ Icc 0 a, |H a x| ≤ C*√(a-x))
    (hd : ∀ x ∈ Ico 0 a, |H₁ a x| ≤ C/√(a-x) ∧ |H₂ a x| ≤ C/(√(a-x))^3) :
    |∫ x in (0:ℝ)..a, H a x*cos (w*x)| ≤ 6*C*δ*√δ := by
  let b := a-δ
  have hb : 0≤b := sub_nonneg.mpr hδa
  have hba : b<a := sub_lt_self _ hδ
  have eqd : a-b=δ := by dsimp [b]; ring
  have ns := sqrt_pos.mpr hδ
  have sa := sqrt_pos.mpr ha
  have sd := sqrt_le_sqrt hδa
  have cc (x : ℝ) : |cos (w*x)| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  have ss (x : ℝ) : |sin (w*x)| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  let F := fun x => H a x * cos (w*x)
  let G := fun x => H₂ a x*cos (w*x)
  have hF : Continuous F := (H_cont a).mul (by fun_prop)
  have hd1 (x : ℝ) (hx : x ∈ uIcc 0 b) := first_deriv ha (x:=x)
    (show x ∈ Ico 0 a from ⟨(uIcc_of_le hb ▸ hx).1,lt_of_le_of_lt (uIcc_of_le hb ▸ hx).2 hba⟩)
  have hd2 (x : ℝ) (hx : x ∈ uIcc 0 b) := second_deriv ha (x:=x)
    (show x ∈ Ico 0 a from ⟨(uIcc_of_le hb ▸ hx).1,lt_of_le_of_lt (uIcc_of_le hb ▸ hx).2 hba⟩)
  have h1i : IntervalIntegrable (H₁ a) volume 0 b :=
    ContinuousOn.intervalIntegrable (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
  have ibp := twice_cos (H a) (H₁ a) (H₂ a) w b hd1 hd2 h1i (H₂_contOn ha hb hba).intervalIntegrable
  have hc : ContinuousOn (fun x : ℝ => C*(1/(√(a-x))^3)) (uIcc 0 b) := by
    apply continuousOn_const.mul
    apply continuousOn_const.div ((continuous_sqrt.comp (continuous_const.sub continuous_id)).pow 3).continuousOn
    intro x hx
    rw [uIcc_of_le hb] at hx
    change (√(a-x))^3 ≠ 0
    exact pow_ne_zero _ (sqrt_pos.mpr (by linarith [hx.2])).ne'
  have interior : |∫ x in (0:ℝ)..b, G x| ≤ 2*C/√δ := by
    have major : ∀ᵐ x : ℝ, x ∈ Ioc 0 b → ‖G x‖ ≤ C*(1/(√(a-x))^3) := by
      filter_upwards with x hx
      rw [Real.norm_eq_abs,show G x = _ from rfl,abs_mul]
      calc _ ≤ |H₂ a x| * 1 := mul_le_mul_of_nonneg_left (cc x) (abs_nonneg _)
           _ ≤ _ := by simpa [div_eq_mul_inv] using (hd x ⟨hx.1.le,hx.2.trans_lt hba⟩).2
    have hh := intervalIntegral.norm_integral_le_of_norm_le hb major hc.intervalIntegrable
    rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,inv_sqrt_integral hb hba,eqd] at hh
    apply hh.trans
    calc C*(2/√δ-2/√a) ≤ C*(2/√δ) := by
           apply mul_le_mul_of_nonneg_left _ hC.le
           linarith [div_pos (by norm_num : (0:ℝ)<2) sa]
         _ = 2*C/√δ := by ring
  have he := hk b ⟨hb,hba.le⟩
  have hb' := (hd b ⟨hb,hba⟩).1
  rw [eqd] at he hb'
  have hz := (hd 0 ⟨le_rfl,ha⟩).1
  rw [sub_zero] at hz
  have hz' : |H₁ a 0| ≤ C/√δ := hz.trans (div_le_div_of_nonneg_left hC.le ns sd)
  have tb : |w*H a b*sin (w*b)| ≤ w*(C*√δ) := by
    rw [abs_mul,abs_mul,abs_of_pos hw]
    calc _ ≤ w*(C*√δ)*1 := by gcongr; exact ss b
         _ = _ := mul_one _
  have db : |H₁ a b*cos (w*b)| ≤ C/√δ := by
    rw [abs_mul]
    exact (mul_le_mul hb' (cc b) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have tri := (abs_sub (w*H a b*sin (w*b) + H₁ a b*cos (w*b) - H₁ a 0) (∫ x in (0:ℝ)..b,G x)).trans
    (add_le_add (abs_sub _ _) le_rfl)
  have ti := (abs_add_le (w*H a b*sin (w*b)) (H₁ a b*cos (w*b)))
  have inte : w^2*|∫ x in (0:ℝ)..b,F x| ≤ w*(C*√δ)+4*(C/√δ) := by
    rw [←abs_of_nonneg (sq_nonneg w),←abs_mul,show w^2*(∫ x in (0:ℝ)..b,F x) = _ from ibp]
    change |w*H a b*sin (w*b)+H₁ a b*cos (w*b)-H₁ a 0-(∫ x in (0:ℝ)..b,G x)| ≤ _
    exact (tri.trans (add_le_add (add_le_add (ti.trans (add_le_add tb db)) hz') interior)).trans_eq (by ring)
  have tail : |∫ x in b..a,F x| ≤ C*√δ*δ := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=a) (f:=F)
      (C:=C*√δ) (fun x hx => by
        rw [uIoc_of_le hba.le] at hx
        rw [Real.norm_eq_abs,show F x = _ from rfl,abs_mul]
        have hh := hk x ⟨hb.trans hx.1.le,hx.2⟩
        have ht : √(a-x) ≤ √δ := sqrt_le_sqrt (by dsimp [b] at hx; linarith [hx.1])
        exact (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left ht hC.le)) (cc x)
          (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
    simpa [Real.norm_eq_abs,eqd,abs_of_pos hδ] using hh
  have scale : w*(C*√δ) + 4*(C/√δ) = w^2 * (5*C*δ*√δ) := by
    have hd2 := Real.sq_sqrt hδ.le
    have hw' : w=1/δ := (eq_div_iff hδ.ne').mpr hprod
    rw [hw']
    field_simp [hδ.ne',ns.ne']
    nlinarith [hd2]
  have hsmall : |∫ x in (0:ℝ)..b,F x| ≤ 5*C*δ*√δ :=
    le_of_mul_le_mul_left (inte.trans_eq scale) (sq_pos_of_pos hw)
  change |∫ x in (0:ℝ)..a,F x| ≤ _
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=b) (hF.intervalIntegrable 0 b) (hF.intervalIntegrable b a)]
  exact (abs_add_le _ _).trans (by linarith [hsmall,tail,show C*√δ*δ=C*δ*√δ by ring])

end W4Decay
