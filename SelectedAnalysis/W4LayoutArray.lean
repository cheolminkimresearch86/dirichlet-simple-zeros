module

public import SelectedAnalysis.W3End
public import SelectedAnalysis.W3ActualCount

@[expose] public section

noncomputable section
open Set SelectedEnergy.Analytic SelectedAnalysis

namespace W4Layout

variable {q J : ℕ} [NeZero q]

abbrev orderAt (d : Family q J) (j : Fin J) (z : ℂ) :=
  ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt z).order

/-- Physical ordinates in a selected set; each analytic order supplies that many slots. -/
def roots (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ) : Multiset ℝ := by
  classical
  exact ∑ z ∈ (W2ComponentCount.zeros_finite d j T).toFinset,
    if z.im ∈ S then Multiset.replicate (orderAt d j z).toNat z.im else 0

def ordinates (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ) : List ℝ :=
  (roots d j T S).sort (· ≤ ·)

theorem sorted (d : Family q J) (j : Fin J) (T : ℝ) (S : Set ℝ) :
    (ordinates d j T S).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- Evaluating any commutative-monoid valued probe on all occurrence slots
agrees with evaluating the probe on locations with their analytic weights. -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (d : Family q J) (j : Fin J)
    (T : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)] (f : ℝ → M) :
    ((ordinates d j T S).map f).sum =
    ∑ z ∈ (W2ComponentCount.zeros_finite d j T).toFinset,
      if z.im ∈ S then (orderAt d j z).toNat • f z.im else 0 := by
  classical
  let F : Multiset ℝ →+ M := { toFun := fun s => (s.map f).sum
                               map_zero' := by simp
                               map_add' := by simp }
  change F (↑((roots d j T S).sort (· ≤ ·)) : Multiset ℝ) = _
  rw [Multiset.sort_eq, roots, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z.im ∈ S
  · simp only [if_pos h]
    change ((Multiset.replicate _ _).map f).sum = _
    rw [Multiset.map_replicate,Multiset.sum_replicate]
  · simp [h]

theorem sum_all_actual (d : Family q J) (j : Fin J) (T v : ℝ) (K : ℝ → ℝ) :
    ((ordinates d j T univ).map (fun t => K (v-W2Coeff.cT T*t))).sum =
      W2ComponentCount.actualD d j K T v := by
  classical
  rw [sum_slots]
  simp [W2ComponentCount.actualD,nsmul_eq_mul,orderAt]

private theorem multiplicity_sum (t : ℝ) (l : List ℝ) :
    CarrierParity.multiplicity t l = (l.map (fun x => if x = t then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [CarrierParity.multiplicity,ih,eq_comm]

/-- On every retained subinterval the sorted occurrence list is complete,
at every real point, with the exact complex analytic order. -/
theorem complete (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (T : ℝ) (S : Set ℝ) {t : ℝ} (ht : t ∈ Ioc T (2*T)) (hs : t ∈ S) :
    orderAt d j (crit t) = (CarrierParity.multiplicity t (ordinates d j T S) : ℕ∞) := by
  classical
  rw [multiplicity_sum, sum_slots]
  have im : (crit t).im = t := by simp [crit]
  have re' : (crit t).re = 1/2 := by simp [crit]
  rw [Finset.sum_eq_single (crit t)]
  · simp [im,hs,ENat.natCast_toNat (W2ComponentCount.order_finite d j (crit t))]
  · intro z hz hne
    have zr := W2ComponentCount.on_line d grh ((W2ComponentCount.zeros_finite d j T).mem_toFinset.mp hz)
    have zi : z.im ≠ t := by
      intro eq
      exact hne (Complex.ext (zr.trans re'.symm) (eq.trans im.symm))
    simp [zi]
  · intro h
    have hn : (d.χ j).LFunction (crit t) ≠ 0 := by
      intro hz
      apply h
      apply (W2ComponentCount.zeros_finite d j T).mem_toFinset.mpr
      refine ⟨?_,?_,?_,?_,hz⟩
      · rw [re']; norm_num
      · rw [re']; norm_num
      · simpa [im] using ht.1
      · simpa [im] using ht.2
    have ho := ((DirichletCharacter.differentiable_LFunction (d.nonprincipal j)).analyticAt (crit t)).order_eq_zero_iff.mpr hn
    simp [im,hs,orderAt,ho]

end W4Layout
