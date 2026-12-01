module

public import SelectedAnalysis.W4Blocks

public section

noncomputable section
open Set Filter MeasureTheory W2Coeff W2Window W4Blocks W3Log SelectedEnergy.Analytic

namespace W4ComponentInputs

/-- Finitely many T-independent component constants can be replaced by a
single T-independent family constant on their common eventual tail. -/
theorem finite_constants {J : ℕ} (F : Fin J → ℝ → ℝ)
    (h : ∀ j, ∃ A : ℝ, ∀ᶠ T : ℝ in atTop, F j T ≤ A*(Real.log T / Real.log (X T))) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ T : ℝ in atTop, ∀ j, F j T ≤ A*(Real.log T / Real.log (X T)) := by
  classical
  choose A hh using h
  refine ⟨∑ j, |A j|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  filter_upwards [Filter.eventually_all.mpr hh,eventually_ge_atTop (1:ℝ),
    W2Scales.X_atTop.eventually_ge_atTop 1] with T hT h1 hX j
  have hs : A j ≤ ∑ k, |A k| := (le_abs_self _).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (A k)) (Finset.mem_univ j))
  exact (hT j).trans (mul_le_mul_of_nonneg_right hs
    (div_nonneg (Real.log_nonneg h1) (Real.log_nonneg hX)))

theorem shift_iff {q J : ℕ} [NeZero q] (d : Family q J) :
    (∃ A, ShiftBound d A) ↔
      ∀ j, ∃ A : ℝ, ∀ᶠ T : ℝ in atTop,
        (∫ v, |lineLog (d.χ j) (1/2) T v - lineLog (d.χ j) (1/2+1/Real.log (X T)) T v| ∂mu T)
        ≤ A*(Real.log T / Real.log (X T)) := by
  constructor
  · rintro ⟨A,h⟩ j
    exact ⟨A,h j⟩
  · intro h
    obtain ⟨A,_,hh⟩ := finite_constants _ h
    exact ⟨A,fun j => hh.mono fun _ hT => hT j⟩

theorem selberg_iff {q J : ℕ} [NeZero q] (d : Family q J) :
    (∃ B, SelbergBound d B) ↔
      ∀ j, ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
        (∫ v, |lineLog (d.χ j) (1/2+1/Real.log (X T)) T v - selbergPoly (d.χ j) T v| ∂mu T)
        ≤ B*(Real.log T / Real.log (X T)) := by
  constructor
  · rintro ⟨B,h⟩ j
    exact ⟨B,h j⟩
  · intro h
    obtain ⟨B,_,hh⟩ := finite_constants _ h
    exact ⟨B,fun j => hh.mono fun _ hT => hT j⟩

end W4ComponentInputs
