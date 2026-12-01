module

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
namespace W4EnergyBudget

/-- A8 on the very same rows whose lengths enter A7. The exact Gram identity
is used before restricting any integration to the original height window. -/
theorem component_upper {q n : ℕ} [NeZero q] (d : Family q (n+1)) (grh : ComponentGRH d)
    (j₀ j : Fin (n+1)) (ef : ExplicitFormula d j) {A B a : ℝ}
    (hshift : ShiftBound d A) (hsel : SelbergBound d B) (ha : 0<a) (ha1 : a<1)
    {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      Real.sqrt ((∑ i : Fin (won d j₀ T R j).card, pairCost (row d j T (edges d j₀ T R j i) R)
          (pair a) (cT T)) / V T) ≤ Real.sqrt ((W2CosineCost.A a+W2CosineCost.B a) / ((n+1:ℕ):ℝ)) + δ := by
  let e := (W2CosineCost.A a+W2CosineCost.B a) / ((n+1:ℕ):ℝ)
  have hp : 0<δ/2 := by positivity
  obtain ⟨w,hw,sw,cw⟩ := W4Decay.K0_cover ha ha1
  have ec := comm_small d grh j₀ j ef (K0_continuous ha).measurable hw sw cw hp
  filter_upwards [ec] with L hL
  filter_upwards [hL,eventually_gt_atTop (0:ℝ)] with R hR hr
  have reg := (Real.continuous_sqrt.continuousAt.tendsto.comp (W4Region.cosine d grh j₀ j ef hshift hsel hr ha ha1))
  have hlarge := reg.eventually_le_const (show Real.sqrt e < Real.sqrt e+δ/2 by linarith)
  filter_upwards [hlarge,hR,W4Blocks.V_infty.eventually_ge_atTop R,eventually_gt_atTop (1:ℝ)]
    with T hreg herr hv ht
  let l := edges d j₀ T R j
  let F := vector d j T l R (K0 a)
  let Y := fun v => actualD d j (K0 a) T v • tag l R v
  let D := commutator d j T (K0 a) (tag l R)
  let m := normVolume (V T)
  let cost := ∑ i, pairCost (row d j T (l i) R) (pair a) (cT T)
  let u := ∫ v in region d j₀ T R j, actualD d j (K0 a) T v ^ 2 ∂mu T
  have tri : eLpNorm F 2 m ≤ eLpNorm D 2 m + eLpNorm Y 2 m := by
    have expr : F = D+Y := by
      funext v
      exact (sub_add_cancel _ _).symm
    rw [expr]
    exact eLpNorm_add_le (by norm_num)
  have eqF : eLpNorm F 2 m = ENNReal.ofReal (Real.sqrt (cost / V T)) := by
    have h := gram_norm d j T l R (K0 a) (K0_continuous ha) (W4Gram.K0_memLp_two ha ha1) (hr.trans_le hv)
    simpa only [W4Gram.gramKernel_eq_pair ha ha1] using h
  have eqY : eLpNorm Y 2 m = ENNReal.ofReal (Real.sqrt u) :=
    W4EnergyComparator.comparison_norm d j₀ j ht hr hv (K0 a) (K0_continuous ha)
  rw [eqF,eqY] at tri
  have h := tri.trans (add_le_add herr le_rfl)
  rw [←ENNReal.ofReal_add hp.le (Real.sqrt_nonneg u)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp.le (Real.sqrt_nonneg u))).mp h
  change Real.sqrt u ≤ Real.sqrt e + δ/2 at hreg
  change Real.sqrt (cost/V T) ≤ Real.sqrt e +δ
  linarith

end W4EnergyBudget
