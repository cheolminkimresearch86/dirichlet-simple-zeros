module

public import SelectedAnalysis.W4Blocks
public import SelectedAnalysis.W3End
public import SelectedAnalysis.W3ClassicalBridge

@[expose] public section

open Filter MeasureTheory Set SelectedEnergy.Analytic

namespace W4End

def FormulaInput : Prop := ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
  ∀ j : Fin J, W3ClassicalBridge.ExplicitFormula d j

def ShiftInput : Prop := ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
  ∃ A : ℝ, W4Blocks.ShiftBound d A

def SelbergInput : Prop := ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
  ∃ B : ℝ, W4Blocks.SelbergBound d B

def DenominatorInput : Prop := ∀ (q J : ℕ) [NeZero q] (d : Family q J), ComponentGRH d →
  ∃ s t : ℝ, FixedStrip d s t ∧ ∀ z>1, ∀ᶠ H : ℝ in atTop,
    (wholeCount d s t H:ℝ) / W2Denominator.scale H < z

end W4End
