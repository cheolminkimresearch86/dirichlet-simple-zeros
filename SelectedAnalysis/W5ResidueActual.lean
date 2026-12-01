module

public import SelectedAnalysis.W5ResidueWeighted
public import SelectedAnalysis.W5ResidueCompletion

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Topology DirichletCharacter SelectedEnergy.Analytic W5Residue
open scoped BigOperators Interval
namespace W5Formula
open ResidueSource

/-- Both signs of the height are retained. Nonvanishing is only required on the
horizontal edges of this particular rectangle. The side edges follow from the
location of the zeros of the actual completed primitive Dirichlet L-function. -/
theorem finite_rectangle {q J : ℕ} [NeZero q] (d : Family q J) (j : Fin J)
    {k : ℝ→ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c R : ℝ}
    (hc : 1<c) (hR : 0<R)
    (good : ∀ s : ℂ, (s.im=R ∨ s.im= -R) → 1-c≤s.re → s.re≤c →
      (d.χ j).completedLFunction s ≠ 0) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s∈Z ↔ s∈W3Actual.carrier d j ∧ -R<s.im ∧ s.im<R) ∧
      W5Residue.RectangleIntegral' (fun s => Hfn k s * logDeriv (completed (d.χ j)) s)
        ((1-c:ℝ)-R*I) ((c:ℝ)+R*I) =
          ∑ s∈Z, (analyticOrderNatAt (d.χ j).LFunction s:ℂ)*Hfn k s := by
  classical
  let χ := d.χ j
  let z : ℂ := (1-c:ℝ)-R*I
  let w : ℂ := (c:ℝ)+R*I
  have hre : z.re≤w.re := by simp [z,w]; linarith
  have him : z.im≤w.im := by simp [z,w]; linarith
  have mem (s : ℂ) : s∈Rectangle z w ↔ (1-c≤s.re ∧ s.re≤c) ∧ -R≤s.im ∧ s.im≤R := by
    simp only [Rectangle,mem_reProdIm,uIcc_of_le hre,uIcc_of_le him,mem_Icc]
    simp [z,w]
  have zeros (s : ℂ) : completed χ s=0 ↔ s∈W3Actual.carrier d j :=
    completed_eq_zero_iff d.conductor_gt_one (d.primitive j)
  have holo : AnalyticOnNhd ℂ (completed χ) (Rectangle z w) :=
    fun s _ => (differentiable_completed (d.nonprincipal j)).analyticAt s
  have H : AnalyticOnNhd ℂ (Hfn k) (Rectangle z w) := by
    have diff : Differentiable ℂ (Hfn k) :=
      (differentiable_paperFT hk.continuous hkc).comp ((differentiable_id.sub_const _).div_const _)
    exact fun s _ => diff.analyticAt s
  have notEdge (s : ℂ) (hs : s∈W5Residue.RectangleBorder z w) : completed χ s≠0 := by
    intro h0
    have hz₀ := (zeros s).mp h0
    rcases hz₀ with ⟨_,hp,hm⟩
    have bounds := (mem s).mp (W5Residue.rectangleBorder_subset_rectangle z w hs)
    have border := (completed_eq_zero_iff' (χ:=χ) s).mp h0
    rcases hs with ((hs|hs)|hs)|hs
    · exact good s (Or.inr (by simpa [z] using hs.2)) bounds.1.1 bounds.1.2 border
    · have hrow : s.re = 1-c := by simpa [z] using hs.1
      linarith
    · exact good s (Or.inl (by simpa [w] using hs.2)) bounds.1.1 bounds.1.2 border
    · have hrow : s.re = c := by simpa [w] using hs.1
      linarith
  have zborder : z ∈ W5Residue.RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc,rfl⟩))
  have fin := W5Residue.finite_zeros_rectangle holo (W5Residue.rectangleBorder_subset_rectangle z w zborder) (notEdge z zborder)
  let Z := fin.toFinset
  have zmem (s : ℂ) : s∈Z ↔ s∈Rectangle z w ∧ completed χ s=0 := fin.mem_toFinset
  have eqset (s : ℂ) : s∈Z ↔ s∈W3Actual.carrier d j ∧ -R<s.im ∧ s.im<R := by
    rw [zmem,mem,zeros]
    constructor
    · rintro ⟨⟨b,hlo,hhi⟩,hs⟩
      have nz := (completed_eq_zero_iff' (χ:=χ) s).mp ((zeros s).mpr hs)
      refine ⟨hs,lt_of_le_of_ne hlo (fun e => good s (Or.inr e.symm) b.1 b.2 nz),
        lt_of_le_of_ne hhi (fun e => good s (Or.inl e) b.1 b.2 nz)⟩
    · rintro ⟨hs,hlo,hhi⟩
      exact ⟨⟨⟨by linarith [hs.2.1],by linarith [hs.2.2]⟩,hlo.le,hhi.le⟩,hs⟩
  refine ⟨Z,eqset,?_⟩
  have rect := W5Residue.rectangleIntegral'_mul_logDeriv hre him holo H notEdge Z
    (fun s hs => by rw [zmem]; simp [hs]) (fun s hs => ((zmem s).mp hs).1)
  apply rect.trans
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [analyticOrderNatAt_completed d.conductor_gt_one (d.nonprincipal j) (((eqset s).mp hs).1.2.1)]

end W5Formula
