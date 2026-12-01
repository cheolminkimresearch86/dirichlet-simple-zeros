module

public import W7Limits
public import SelectedAnalysis.W4EnergyRows
public import SelectedAnalysis.W4EnergyError
public import SelectedAnalysis.W4EnergyComparator
public import SelectedAnalysis.W4KeptCosine
public import SelectedAnalysis.W4Gram

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Boundary W4Local W2Selection W4Won
open W4Blocks W4Row W4EnergyRows W4Cos W2Window
open SelectedEnergy.Analytic W3ClassicalBridge
open scoped Topology ENNReal Classical Function
namespace W8Energy

/-- A8 on the very same rows whose lengths enter A7. The exact Gram identity
is used before restricting any integration to the original height window. -/
theorem component_sqrt_error {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ j : Fin (n+1)) (ef : ExplicitFormula d j) {A B a : ℝ}
    (hshift : ShiftBound d A) (hsel : SelbergBound d B) (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    (ha : 0<a) (ha1 : a<1) (hs : tsupport (W2FourierActual.transform K) ⊆ Ioo (-a) a)
    {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      |Real.sqrt ((∑ i : Fin (won d j₀ T R j).card, pairCost (row d j T (edges d j₀ T R j i) R)
          (gramKernel K) (cT T)) / V T) - Real.sqrt ((W2SquareWinner.fourierEnergy K a) / ((n+1:ℕ):ℝ))| ≤ δ := by
  let e := (W2SquareWinner.fourierEnergy K a) / ((n+1:ℕ):ℝ)
  have hp : 0<δ/2 := by positivity
  obtain ⟨w,hw,sw,cw⟩ := W4A7.covers_schwartz K
  have ec := W4EnergyBudget.comm_small d grh j₀ j ef (K.continuous).measurable hw sw cw hp
  filter_upwards [ec] with L hL
  filter_upwards [hL,eventually_gt_atTop (0:ℝ)] with R hR hr
  have reg := (Real.continuous_sqrt.continuousAt.tendsto.comp ((W4Region.smooth_limits d grh j₀ j ef hshift hsel hr K W4CountTest.Hcnt he W4CountTest.even
    W4CountTest.nonnegative W4CountTest.unit_mass ha ha1 (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) hs W4CountTest.band).1))
  have hlarge := (Metric.tendsto_nhds.mp reg) _ hp
  filter_upwards [hlarge,hR,W4Blocks.V_infty.eventually_ge_atTop R,eventually_gt_atTop (1:ℝ)]
    with T hreg herr hv ht
  let l := edges d j₀ T R j
  let F := vector d j T l R K
  let Y := fun v => actualD d j K T v • tag l R v
  let D := commutator d j T K (tag l R)
  let m := normVolume (V T)
  let cost := ∑ i, pairCost (row d j T (l i) R) (gramKernel K) (cT T)
  let u := ∫ v in region d j₀ T R j, actualD d j K T v ^ 2 ∂mu T
  have tri : eLpNorm F 2 m ≤ eLpNorm D 2 m + eLpNorm Y 2 m := by
    have expr : F = D+Y := by
      funext v
      exact (sub_add_cancel _ _).symm
    rw [expr]
    exact eLpNorm_add_le (by norm_num)
  have eqF : eLpNorm F 2 m = ENNReal.ofReal (Real.sqrt (cost / V T)) := by
    exact gram_norm d j T l R K K.continuous (K.memLp 2) (hr.trans_le hv)
  have eqY : eLpNorm Y 2 m = ENNReal.ofReal (Real.sqrt u) :=
    W4EnergyComparator.comparison_norm d j₀ j ht hr hv K (K.continuous)
  have rev : eLpNorm Y 2 m ≤ eLpNorm F 2 m + eLpNorm D 2 m := by
    have expr : Y = F-D := by
      funext v
      exact (sub_sub_cancel _ _).symm
    rw [expr]
    exact eLpNorm_sub_le (by norm_num)
  rw [eqF,eqY] at tri rev
  have hi := tri.trans (add_le_add herr le_rfl)
  have lo := rev.trans (add_le_add le_rfl herr)
  rw [←ENNReal.ofReal_add hp.le (Real.sqrt_nonneg u)] at hi
  rw [←ENNReal.ofReal_add (Real.sqrt_nonneg _) hp.le] at lo
  have upper := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp.le (Real.sqrt_nonneg u))).mp hi
  have lower := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) hp.le)).mp lo
  change dist (Real.sqrt u) (Real.sqrt e) < δ/2 at hreg
  rw [Real.dist_eq,abs_lt] at hreg
  change |Real.sqrt (cost/V T) - Real.sqrt e| ≤ δ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem component_upper {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ j : Fin (n+1)) (ef : ExplicitFormula d j) {A B a : ℝ}
    (hshift : ShiftBound d A) (hsel : SelbergBound d B) (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    (ha : 0<a) (ha1 : a<1) (hs : tsupport (W2FourierActual.transform K) ⊆ Ioo (-a) a)
    {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      Real.sqrt ((∑ i : Fin (won d j₀ T R j).card, pairCost (row d j T (edges d j₀ T R j i) R)
          (gramKernel K) (cT T)) / V T) ≤ Real.sqrt ((W2SquareWinner.fourierEnergy K a) / ((n+1:ℕ):ℝ)) + δ := by
  filter_upwards [component_sqrt_error d grh j₀ j ef hshift hsel K he ha ha1 hs hd] with L hL
  filter_upwards [hL] with R hR
  filter_upwards [hR] with T hT
  linarith only [(abs_le.mp hT).2]

theorem fourierEnergy_nonneg (K : SchwartzMap ℝ ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ W2SquareWinner.fourierEnergy K a := by
  unfold W2SquareWinner.fourierEnergy
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg ha
    fun x hx => mul_nonneg hx.1 (sq_nonneg _)))

/-- Three simultaneous bounds on the original retained rows. -/
theorem schwartz_budgets {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (j₀ : Fin J) (K : SchwartzMap ℝ ℝ) (he : Function.Even (K : ℝ → ℝ))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hs : tsupport (W2FourierActual.transform K) ⊆ Ioo (-a) a) :
    W7Limits.Budgets d j₀ (gramKernel K) (W2SquareWinner.fourierEnergy K a) := by
  cases J with
  | zero => exact Fin.elim0 j₀
  | succ n =>
    intro ε hε
    obtain ⟨U,shift⟩ := W5Shift.shift_input q (n+1) d hg
    obtain ⟨S,selberg⟩ := W5End.selberg q (n+1) d hg
    have ef := W5End.formula q (n+1) d hg
    have count := W4A7.total d hg j₀ ef shift selberg hε
    have en := W4LimitAlgebra.sum_of_component_sqrt
      (fun j T R => W4WindowBudgets.componentEnergy d j₀ j (gramKernel K) T R)
      (fourierEnergy_nonneg K ha.le)
      (fun j δ hδ => component_upper d hg j₀ j (ef j) shift selberg K he ha ha1 hs hδ) hε
    obtain ⟨R,hR,heR,tail⟩ := W4LimitAlgebra.fix_scales hε count en
    have hr : 0<R := by linarith
    refine ⟨R,hr,?_⟩
    filter_upwards [tail,W4Blocks.V_infty.eventually_ge_atTop R] with T h hv
    rw [← W4LimitAlgebra.scale_eq T]
    exact ⟨(W4Regroup.layout_count d j₀ T hr).symm ▸ h.1,h.2,
      W4LimitAlgebra.card_budget (hr.le.trans hv) hr hε heR
        (W4Clusters.actual_length_bound d j₀ T R hr hv)⟩

end W8Energy
