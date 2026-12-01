module

public import SelectedAnalysis.W3ZeroMass

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open SelectedEnergy.Analytic W3ZeroShell
namespace W3ActualCount
variable {q J : ℕ} [NeZero q]

/-- Operand and endpoints are precisely Zeta23.ThmE.zerosInL. -/
def windowZeros (d : Family q J) (j : Fin J) (s t : ℝ) : Set ℂ :=
  {z | ((d.χ j).LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧ s < z.im ∧ z.im ≤ t}

def count (d : Family q J) (j : Fin J) (s t : ℝ) : ℕ :=
  ∑ᶠ z ∈ windowZeros d j s t, (analyticOrderAt (d.χ j).LFunction z).toNat

theorem signedWindow_finite (d : Family q J) (j : Fin J) (s t : ℝ) :
    (windowZeros d j s t).Finite := by
  by_contra hi
  have hin : (windowZeros d j s t).Infinite := hi
  have sub : windowZeros d j s t ⊆ Metric.closedBall (0:ℂ) (1+|s|+|t|) := by
    rintro z ⟨⟨_,hr,hr'⟩,hl,hu⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    refine z.norm_le_abs_re_add_abs_im.trans ?_
    rw [abs_of_pos hr]
    have him : |z.im| ≤ |s| + |t| := abs_le.mpr ⟨by linarith [neg_abs_le s, abs_nonneg t],
      by linarith [le_abs_self t,abs_nonneg s]⟩
    linarith
  obtain ⟨x,_,hx⟩ := hin.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) sub
  have hf : ∃ᶠ y in 𝓝[≠] x, (d.χ j).LFunction y = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (accPt_iff_frequently.mp hx).mono fun y hy => ⟨hy.2.1.1,hy.1⟩
  have ha : AnalyticOnNhd ℂ (d.χ j).LFunction univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z
  exact (d.χ j).LFunction_ne_zero_of_one_le_re (Or.inl (d.nonprincipal j)) (s:=2) (by norm_num)
    ((ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hf) (mem_univ _))

private theorem finite_mass_le_count (d : Family q J) (j : Fin J) (s t : ℝ) (F : Finset ℂ)
    (hF : ∀ z ∈ F, s < z.im ∧ z.im ≤ t) :
    ∑ z ∈ F, mass d j z ≤ (count d j s t : ℝ) := by
  classical
  let p := fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ (d.χ j).LFunction z = 0
  let m := fun z : ℂ => ((analyticOrderAt (d.χ j).LFunction z).toNat : ℝ)
  have hsum : (∑ z ∈ F, mass d j z) = ∑ z ∈ F.filter p, m z := by
    rw [Finset.sum_filter]
    rfl
  rw [hsum, count, finsum_mem_eq_finite_toFinset_sum _ (signedWindow_finite d j s t),
    Nat.cast_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨hzF,hp⟩ := Finset.mem_filter.mp hz
    exact (signedWindow_finite d j s t).mem_toFinset.mpr ⟨⟨hp.2.2,hp.1,hp.2.1⟩,hF z hzF⟩
  · intro z _ _
    exact Nat.cast_nonneg _

/-- The left endpoint of a closed unit window is paid by the previous
half-open window. All complex positions and their true multiplicities are retained. -/
theorem closedUnit_of_halfOpen (d : Family q J) (j : Fin J) {A : ℝ} (hA : 0 ≤ A)
    (hloc : ∀ t : ℝ, (count d j t (t+1) : ℝ) ≤ A * Real.log (|t|+3)) :
    UnitCount (mass d j) (4*A) := by
  classical
  intro u F hf
  let p := fun z : ℂ => u < z.im
  have h1 := finite_mass_le_count d j u (u+1) (F.filter p) (fun z hz => by
    obtain ⟨hzF,hw⟩ := Finset.mem_filter.mp hz
    exact ⟨hw,(hf z hzF).2⟩)
  have h2 := finite_mass_le_count d j (u-1) ((u-1)+1) (F.filter (fun z => ¬p z)) (fun z hz => by
    obtain ⟨hzF,hw⟩ := Finset.mem_filter.mp hz
    have hge := (hf z hzF).1
    change ¬ u < z.im at hw
    constructor <;> linarith)
  have hb (x : ℝ) (hx : |x| ≤ |u|+1) : Real.log (|x|+3) ≤ 2*Real.log (2+|u|) := by
    have h := Real.log_le_log (show 0 < |x|+3 by positivity)
      (show |x|+3 ≤ (2+|u|)^2 by nlinarith [abs_nonneg u,sq_nonneg |u|])
    simpa [Real.log_pow] using h
  have hu := (hloc u).trans (mul_le_mul_of_nonneg_left (hb u (by linarith)) hA)
  have hu' := (hloc (u-1)).trans (mul_le_mul_of_nonneg_left
    (hb (u-1) (by simpa [sub_eq_add_neg] using abs_add_le u (-1:ℝ))) hA)
  rw [← Finset.sum_filter_add_sum_filter_not F p (mass d j)]
  linarith

end W3ActualCount
