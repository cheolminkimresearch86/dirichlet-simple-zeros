module

public import W10CGLTest
public import W8Transfer

public section
noncomputable section
open W8Bernstein Real MeasureTheory Filter SelectedEnergy.Analytic
open scoped Real
namespace W10CGL
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
theorem density_cost {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) (hs : FixedStrip d l r) :
    2 - (spectrum 0 + ∫ u in (-1:ℝ)..1, |u| * spectrum u) ≤
      liminf (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop := by
  refine W8Transfer.density d hg _ spectrum_smooth spectrum_integrable spectrum_even ?_ ?_ inner outer hs
  · change W10EPFour.invR spectrum 0 = 1
    rw [← W10CGLSchwartz.physical_eq]
    exact physical_origin
  · intro x
    change 0 ≤ W10EPFour.invR spectrum x
    rw [← W10CGLSchwartz.physical_eq]
    exact (physical_positive x).le

theorem simple_CGL_strict {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) (hs : FixedStrip d l r) :
    (6792/10000:ℝ) < liminf (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop := by
  have h := density_cost d hg l r hs
  have c : spectrum 0 + (∫ u in (-1:ℝ)..1, |u| * spectrum u) < 6604/5000 := cost_lt
  linarith only [h,c]

theorem simple_CGL_fixed_finite {q J : ℕ} [NeZero q] (d : Family q J) (hg : ComponentGRH d)
    (l r : ℝ) (hs : FixedStrip d l r) :
    (6792/10000:ℝ) ≤ liminf (fun H : ℝ => (simpleCount d H : ℝ)/wholeCount d l r H) atTop :=
  (simple_CGL_strict d hg l r hs).le

end W10CGL
