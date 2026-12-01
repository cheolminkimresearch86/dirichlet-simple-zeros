module

public import SelectedAnalysis.W5CountAveraged

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory Metric SelectedEnergy.Analytic
namespace W5CountDisk
variable {q J : ℕ} [NeZero q]

/-- Distinct locations projected from the original finite occurrence set. -/
def locations (d : Family q J) (l r H : ℝ) : Finset ℂ := by
  classical
  exact (finite_window_data d l r H).1.toFinset.image Prod.fst

theorem location_bounds (d : Family q J) {l r H : ℝ} {z : ℂ}
    (hz : z∈locations d l r H) : l<z.re ∧ z.re<r ∧ 0<z.im ∧ z.im≤H := by
  classical
  obtain ⟨⟨w,i⟩,hw,hz'⟩ := Finset.mem_image.mp hz
  change w=z at hz'
  subst z
  change (w,i) ∈ (finite_window_data d l r H).1.toFinset at hw
  have e := (finite_window_data d l r H).1.mem_toFinset.mp hw
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩

/-- Every original tag maps into its own location's full familySum multiplicity
range. An upper bound suffices when the Jensen cost is nonnegative. -/
theorem count_le_locations (d : Family q J) (l r H : ℝ) :
    wholeCount d l r H ≤ ∑ z∈locations d l r H, multiplicity d z := by
  classical
  let t := (finite_window_data d l r H).1.toFinset
  let s := locations d l r H
  let b := fun z : ℂ => (Finset.range (multiplicity d z)).image (Prod.mk z)
  have cover : t ⊆ s.biUnion b := by
    rintro ⟨z,i⟩ hp
    apply Finset.mem_biUnion.mpr
    refine ⟨z,Finset.mem_image_of_mem Prod.fst hp,Finset.mem_image.mpr ⟨i,?_,rfl⟩⟩
    apply Finset.mem_range.mpr
    exact ((finite_window_data d l r H).1.mem_toFinset.mp hp).2.2.2.2.2
  calc wholeCount d l r H = t.card := Set.ncard_eq_toFinset_card _ (finite_window_data d l r H).1
       _ ≤ (s.biUnion b).card := Finset.card_le_card cover
       _ ≤ ∑ z∈s, (b z).card := Finset.card_biUnion_le
       _ ≤ _ := Finset.sum_le_sum (fun z _ => (Finset.card_image_le).trans_eq (Finset.card_range _))

/-- Integrated Jensen on *wholeCount* of F on its original half-open real-height
window. A single known zero ordinate at either endpoint requires no perturbation. -/
theorem averaged_wholeCount (d : Family q J) {l r c R H : ℝ} (hlr : l<r)
    (hrc : r≤c) (hR : c-l≤R) (hH : 0≤H)
    (centre : ∀ t : ℝ, familySum d ((c:ℂ)+t*Complex.I)≠0)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-(R-(c-l))) (H+(R-(c-l))))
    (bound : ∀ t∈Icc (-(R-(c-l))) (H+(R-(c-l))),
      Real.circleAverage (fun z => Real.log ‖familySum d z‖) ((c:ℂ)+t*Complex.I) R -
        Real.log ‖familySum d ((c:ℂ)+t*Complex.I)‖ ≤ g t) :
    (wholeCount d l r H : ℝ) * (2*(R-(c-l)-(c-l)*Real.log (R/(c-l)))) ≤
      ∫ t in (-(R-(c-l)))..(H+(R-(c-l))), g t := by
  let D := c-l
  have hD : 0<D := sub_pos.mpr (hlr.trans_le hrc)
  have hpos : 0≤2*(R-D-D*Real.log (R/D)) := by
    rw [←full_mass hD hR]
    apply intervalIntegral.integral_nonneg (by dsimp [D] at *; linarith)
    intro t ht
    apply Real.log_nonneg
    apply (one_le_div (by positivity : 0<D+|t|)).mpr
    have := abs_le.mpr (show -(R-D) ≤ t ∧ t≤R-D from ht)
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (wholeCount d l r H : ℝ) ≤ ∑ z∈locations d l r H,(multiplicity d z : ℝ) by
      exact_mod_cast count_le_locations d l r H) hpos)
  apply averaged_locations d (locations d l r H) hD hR (by dsimp [D] at *; linarith) _ (fun t _ => centre t) g hg bound
  intro z hz
  obtain ⟨h1,h2,h3,h4⟩ := location_bounds d hz
  dsimp [D]
  exact ⟨h2.trans_le hrc,by linarith,by linarith,by linarith⟩

end W5CountDisk
