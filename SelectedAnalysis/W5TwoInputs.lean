module

public import SelectedAnalysis.W5Denominator
public import SelectedAnalysis.W5ShiftEnd

public section

noncomputable section
open Filter SelectedEnergy.Analytic
namespace W5End

theorem original_of_two (E : W4End.FormulaInput) (Lselberg : W4End.SelbergInput) : OriginalV3 :=
  W4End.original_of_four E W5Shift.shift_input Lselberg denominator

theorem simple_of_two (E : W4End.FormulaInput) (Lselberg : W4End.SelbergInput)
    {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) (hf : FixedStrip d l r) :
    (3*bStar-1)/2 ≤ Filter.liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  W4End.simple_of_four E W5Shift.shift_input Lselberg denominator d hg l r hf

end W5End
