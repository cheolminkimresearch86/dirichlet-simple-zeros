module

public import W7Limits

@[expose] public section

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology ContDiff

namespace W8SquareMajorant

/-- A smooth approximation from above to the positive part, with global one-sided error η/2. -/
def regularize (η y : ℝ) := (y + Real.sqrt (y^2 + η^2))/2

private theorem root_gt_abs {η : ℝ} (hη : 0 < η) (y : ℝ) :
    |y| < Real.sqrt (y^2+η^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ y^2+η^2 by positivity)
  nlinarith [Real.sqrt_nonneg (y^2+η^2), abs_nonneg y, sq_abs y, sq_pos_of_pos hη]

theorem regularize_pos {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 < regularize η y := by
  unfold regularize
  linarith [root_gt_abs hη y, neg_le_abs y]

theorem regularize_lo {η : ℝ} (hη : 0 < η) (y : ℝ) : y ≤ regularize η y := by
  unfold regularize
  linarith [root_gt_abs hη y, le_abs_self y]

theorem regularize_hi {η : ℝ} (hη : 0 < η) (y : ℝ) :
    regularize η y ≤ max y 0 + η/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ y^2+η^2 by positivity)
  have h : Real.sqrt (y^2+η^2) ≤ |y|+η := by
    nlinarith [abs_nonneg y, sq_abs y, mul_nonneg (abs_nonneg y) hη.le,
      Real.sqrt_nonneg (y^2+η^2)]
  unfold regularize
  rcases le_total 0 y with hy | hy
  · simp only [abs_of_nonneg hy] at h
    rw [max_eq_left hy]; linarith
  · simp only [abs_of_nonpos hy] at h
    rw [max_eq_right hy]; linarith

/-- The cutoff equals one throughout the positive band. Its outer radius is chosen
strictly inside the indicated test band. -/
theorem majorant (w : ℝ → ℝ) (cw : ContDiff ℝ ∞ w) (he : Function.Even w)
    {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hη : 0 < η)
    (hout : ∀ x, a ≤ |x| → w x ≤ 0) :
    ∃ g : SchwartzMap ℝ ℝ, Function.Even (g : ℝ → ℝ) ∧
      tsupport (g : ℝ → ℝ) ⊆ Ioo (-b) b ∧
      (∀ x, w x ≤ g x ^ 2) ∧ (∀ x, g x ^ 2 ≤ max (w x) 0 + η/2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨a,(a+b)/2,ha,by linarith⟩
  let v := fun x : ℝ => regularize η (w x)
  have hv (x : ℝ) : 0 < v x := regularize_pos hη _
  have cinner : ContDiff ℝ ∞ (fun x => w x ^ 2 + η ^ 2) := (cw.pow 2).add contDiff_const
  have cv : ContDiff ℝ ∞ v := by
    exact (cw.add (cinner.sqrt fun x => ne_of_gt (by positivity))).div_const 2
  let f := fun x : ℝ => β x * Real.sqrt (v x)
  have cf : ContDiff ℝ ∞ f := β.contDiff.mul (cv.sqrt fun x => (hv x).ne')
  have cs : HasCompactSupport f := β.hasCompactSupport.mul_right
  let g := cs.toSchwartzMap cf
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    change β (-x) * Real.sqrt (regularize η (w (-x))) = _
    rw [β.neg,he]; rfl
  · change tsupport f ⊆ _
    apply (tsupport_mul_subset_left (f := (β : ℝ → ℝ)) (g := fun x => Real.sqrt (v x))).trans
    rw [β.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    change |x| ≤ (a+b)/2 at hx
    exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  · intro x
    by_cases hx : |x| ≤ a
    · have hb : β x = 1 := β.one_of_mem_closedBall (by simpa [Real.dist_eq,β] using hx)
      change w x ≤ (β x * Real.sqrt (v x))^2
      rw [hb,one_mul,Real.sq_sqrt (hv x).le]
      exact regularize_lo hη _
    · exact (hout x (le_of_not_ge hx)).trans (sq_nonneg _)
  · intro x
    change (β x * Real.sqrt (v x))^2 ≤ _
    rw [mul_pow, Real.sq_sqrt (hv x).le]
    exact (mul_le_of_le_one_left (hv x).le
      (pow_le_one₀ (β.nonneg' x) β.le_one)).trans (regularize_hi hη _)

/-- The one-sided uniform error controls the zero-frequency mass and the full
band cost simultaneously, including the outer cutoff interval. -/
theorem cost_le (w : ℝ → ℝ) (cw : Continuous w) (g : SchwartzMap ℝ ℝ)
    {a b η : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hη : 0 < η)
    (hin : ∀ x, |x| ≤ a → 0 ≤ w x) (hout : ∀ x, a ≤ |x| → w x ≤ 0)
    (h : ∀ x, g x ^ 2 ≤ max (w x) 0 + η/2) :
    g 0 ^ 2 + 2 * (∫ u in (0:ℝ)..b, u * g u^2) ≤
    (w 0 + 2 * (∫ u in (0:ℝ)..a, u*w u)) + 2*η := by
  let P := fun u : ℝ => u * max (w u) 0
  have cP : Continuous P := continuous_id.mul (cw.max continuous_const)
  have cG : Continuous (fun u : ℝ => u*g u^2) := continuous_id.mul (g.continuous.pow 2)
  have hb0 : 0 < b := ha.trans hab
  have intle := intervalIntegral.integral_mono_on hb0.le (cG.intervalIntegrable (μ:=volume) 0 b)
    ((cP.add (continuous_const (y:=η/2))).intervalIntegrable (μ:=volume) 0 b) (fun u hu => by
      have h1 := mul_le_mul_of_nonneg_left (h u) hu.1
      have h2 := mul_le_mul_of_nonneg_right (hu.2.trans hb.le) (show 0 ≤ η/2 by positivity)
      change u * g u^2 ≤ u*max (w u) 0 + η/2
      linarith)
  change (∫ u in (0:ℝ)..b, u * g u^2) ≤ ∫ u in (0:ℝ)..b, P u + η/2 at intle
  rw [intervalIntegral.integral_add (cP.intervalIntegrable (μ:=volume) 0 b) (intervalIntegrable_const),
    intervalIntegral.integral_const] at intle
  have intP : (∫ u in (0:ℝ)..b, P u) = ∫ u in (0:ℝ)..a, u*w u := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (cP.intervalIntegrable (a:=0) (b:=a))
      (cP.intervalIntegrable (a:=a) (b:=b))]
    have hzero : (∫ u in a..b, P u) = 0 := by
      rw [←intervalIntegral.integral_zero (a:=a) (b:=b) (μ:=volume) (E:=ℝ)]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hab.le] at hu
      have hwu := hout u (by rw [abs_of_nonneg (ha.le.trans hu.1)]; exact hu.1)
      simp [P,max_eq_right hwu]
    rw [hzero,add_zero]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ha.le] at hu
    have hwu := hin u (by rw [abs_of_nonneg hu.1]; exact hu.2)
    simp [P,max_eq_left hwu]
  rw [intP] at intle
  have hzero := h 0
  rw [max_eq_left (hin 0 (by simpa using ha.le))] at hzero
  simp only [sub_zero, smul_eq_mul] at intle
  nlinarith [mul_nonneg (show 0 ≤ 1-b by linarith) hη.le]

end W8SquareMajorant
