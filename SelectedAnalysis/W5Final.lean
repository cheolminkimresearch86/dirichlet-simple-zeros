module

public import SelectedAnalysis.W5OneInput
public import SelectedAnalysis.W5SelbergDualFormula
public import SelectedAnalysis.W5SelbergArch
public import SelectedAnalysis.W5SelbergHalfPlane
public import SelectedAnalysis.W5SelbergTransfer

public section

noncomputable section
open Filter SelectedEnergy.Analytic W5Selberg W5Formula W2Coeff
namespace W5End
variable {q J : ℕ} [NeZero q]

theorem right_chs (d : Family q J) (hg : ComponentGRH d) (j : Fin J)
    {T : ℝ} (hx : 1<X T) {s : ℂ} (hs : 1<s.re) : ComplexChsAt d j T s := by
  obtain ⟨C,hC,hu⟩ := W5ComponentCount.unit_count d j
  have h := right_eq_arch d hg j (formula q J d hg j) hx hs
    (dual_zero_summable d hg j hC hu hx hs) (dual_arch_integrable (d.χ j) hx hs)
  rw [W5SelbergArch.arch_dual (d.χ j) hx hs,sub_neg_eq_add] at h
  exact h

theorem chs (d : Family q J) (hg : ComponentGRH d) (j : Fin J) : ChsIdentity d j := by
  apply chs_of_right d j hg
  filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1] with T hx
  exact fun _ hs => right_chs d hg j hx hs

theorem selberg : W4End.SelbergInput :=
  selbergInput_of_unitCount_chs (fun _ _ _ d _ j => W5ComponentCount.unit_count d j)
    (fun _ _ _ d hg j => chs d hg j)

theorem original : OriginalV3 :=
  W4End.original_of_four formula W5Shift.shift_input selberg denominator

theorem simple (d : Family q J) (hg : ComponentGRH d) (l r : ℝ) (hf : FixedStrip d l r) :
    (3*bStar-1)/2 ≤ Filter.liminf
      (fun H => (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)) atTop :=
  W4End.simple_of_four formula W5Shift.shift_input selberg denominator d hg l r hf

end W5End
