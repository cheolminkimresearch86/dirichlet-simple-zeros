module

public import SelectedAnalysis.W5FamilyGrowth
public import SelectedAnalysis.W5RepresentationAnalytic
public import SelectedAnalysis.W5CountRadius
public import SelectedAnalysis.W4ConditionalEndpoint

public section

noncomputable section
open Filter SelectedEnergy.Analytic W5FamilyGrowth W5JensenEndpoint

namespace W5End
variable {q J : ℕ} [NeZero q]

theorem integer_bounds (d : Family q J) (m : ℕ) (A : ℝ) (hA : 0≤A) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, -s.re≤A → 2<s.re+(m:ℝ) →
      ‖familySum d s‖≤C*(1+‖s‖)^m :=
  integer_bound_of_representation d m A hA (fun _ hs => W5DirichletRepresentation.eq_rhs_continued d m hs)

theorem actual_growth (d : Family q J) : W5JensenObligations.polynomialGrowth4 q J d :=
  W5GrowthSelection.polynomialGrowth4_of_integer_bounds d (integer_bounds d)

theorem family_denominator (d : Family q J) :
    ∃ l r : ℝ, FixedStrip d l r ∧ ∀ z>1, ∀ᶠ H : ℝ in atTop,
      (wholeCount d l r H:ℝ)/W2Denominator.scale H < z := by
  obtain ⟨l,r,hs⟩ := W2FixedStrip.fixed_strip d
  obtain ⟨c,_,hd,hb⟩ := W5CountDisk.radius_of_growth4 d (actual_growth d) (hs.1.trans hs.2.1)
  exact ⟨l,r,hs,upper_of_radiusBudgetWith d hd hb⟩

theorem denominator : W4End.DenominatorInput := fun _ _ _ d _ => family_denominator d

theorem original_of_three (E : W4End.FormulaInput) (Lshift : W4End.ShiftInput)
    (Lselberg : W4End.SelbergInput) : OriginalV3 :=
  W4End.original_of_four E Lshift Lselberg denominator

theorem simple_of_three (E : W4End.FormulaInput) (Lshift : W4End.ShiftInput)
    (Lselberg : W4End.SelbergInput) (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) (hf : FixedStrip d l r) :
    (3*bStar-1)/2 ≤ Filter.liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  W4End.simple_of_four E Lshift Lselberg denominator d hg l r hf

end W5End
