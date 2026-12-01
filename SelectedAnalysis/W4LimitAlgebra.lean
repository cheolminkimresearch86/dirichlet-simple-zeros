module

public import SelectedAnalysis.W4CosProfile
public import SelectedAnalysis.W4Cost
public import SelectedAnalysis.W4Blocks
public import SelectedAnalysis.W3End

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2Selection
namespace W4LimitAlgebra

theorem scale_eq (T : ℝ) : V T = W2Denominator.scale T := by
  unfold V cT W2Denominator.scale
  ring

theorem cosine_cost_nonneg {a : ℝ} (ha : 0<a) : 0 ≤ W2CosineCost.A a + W2CosineCost.B a := by
  rw [←W4Cos.Q_zero ha,←W4Cost.Q_weighted ha]
  exact add_nonneg (W4Cos.Q_nonneg ha 0) (integral_nonneg fun u => mul_nonneg (abs_nonneg u) (W4Cos.Q_nonneg ha u))

/-- Finite intersection at each of the three levels, followed by exact squaring.
The tolerances are chosen before the two localization parameters and the height. -/
theorem sum_of_component_sqrt {n : ℕ} (E : Fin (n+1) → ℝ → ℝ → ℝ) {C : ℝ} (hC : 0≤C)
    (h : ∀ j δ, 0<δ → ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
        Real.sqrt (E j T R/V T) ≤ Real.sqrt (C/((n+1:ℕ):ℝ)) + δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
      (∑ j, E j T R) ≤ (C+ε)*V T := by
  let J : ℝ := (n+1:ℕ)
  have hJ : 0<J := by dsimp [J]; positivity
  let δ := Real.sqrt ((C+ε)/J) - Real.sqrt (C/J)
  have dpos : 0<δ := sub_pos.mpr (Real.sqrt_lt_sqrt (div_nonneg hC hJ.le)
    (div_lt_div_of_pos_right (by linarith) hJ))
  have all := Filter.eventually_all.mpr (fun j => h j δ dpos)
  filter_upwards [all] with L chosenL
  filter_upwards [Filter.eventually_all.mpr chosenL] with R chosenR
  filter_upwards [Filter.eventually_all.mpr chosenR,W4Blocks.V_infty.eventually_gt_atTop 0] with T ht hV
  have per (j : Fin (n+1)) : E j T R/V T ≤ (C+ε)/J := by
    apply (Real.sqrt_le_sqrt_iff (by positivity)).mp
    have hj := ht j
    change Real.sqrt _ ≤ Real.sqrt (C/J) + (Real.sqrt ((C+ε)/J) - Real.sqrt (C/J)) at hj
    linarith only [hj]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)
  rw [← Finset.sum_div] at hs
  apply (div_le_iff₀ hV).mp
  refine hs.trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change J*((C+ε)/J) = C+ε
  field_simp

/-- Pick a common L, then a common fixed R; both height estimates now hold for every large T. -/
theorem fix_scales {P Q : ℝ → ℝ → Prop} {ε : ℝ} (he : 0<ε)
    (p : ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop, P R T)
    (q : ∀ᶠ _L : ℝ in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ T : ℝ in atTop, Q R T) :
    ∃ R : ℝ, 1<R ∧ 1/ε≤R ∧ ∀ᶠ T : ℝ in atTop, P R T ∧ Q R T := by
  obtain ⟨_,hp,hq⟩ := (p.and q).exists
  obtain ⟨R, hp, hq, hr, heR⟩ :=
    (hp.and (hq.and ((eventually_gt_atTop (1:ℝ)).and (eventually_ge_atTop (1/ε))))).exists
  exact ⟨R,hr,heR,hp.and hq⟩

theorem card_budget {V R ε m : ℝ} (hV : 0≤V) (hr : 0<R) (he : 0<ε)
    (heR : 1/ε≤R) (hm : m≤V/R) : m≤ε*V := by
  apply hm.trans
  apply (div_le_iff₀ hr).mpr
  have hmul := (div_le_iff₀ he).mp heR
  nlinarith [mul_le_mul_of_nonneg_right hmul hV]
end W4LimitAlgebra
