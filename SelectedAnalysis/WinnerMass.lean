module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ProbabilityTheory

namespace SelectedEnergy.WinnerMass

/-- Unique strict maximum at a specified coordinate. -/
def event {J : ℕ} (j : Fin J) : Set (Fin J → ℝ) := {x | ∀ k, k ≠ j → x k < x j}

theorem measurable_event {J : ℕ} (j : Fin J) : MeasurableSet (event j) := by
  classical
  have h : event j = ⋂ k : {k : Fin J // k ≠ j}, {x : Fin J → ℝ | x k < x j} := by
    ext x
    simp [event]
  rw [h]
  exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_pi_apply k.val) (measurable_pi_apply j)

theorem events_disjoint {J : ℕ} {j k : Fin J} (h : j ≠ k) : Disjoint (event j) (event k) := by
  apply Set.disjoint_left.mpr
  intro x hj hk
  exact (lt_asymm (hj k h.symm)) (hk j h)

theorem mass_eq_of_iid {J : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (j k : Fin J) :
    (Measure.pi (fun _ : Fin J => ν)).real (event j) =
    (Measure.pi (fun _ : Fin J => ν)).real (event k) := by
  let e := Equiv.swap j k
  let σ : (Fin J → ℝ) → (Fin J → ℝ) := fun x i => x (e.symm i)
  have hp : MeasurePreserving σ (Measure.pi fun _ : Fin J => ν) (Measure.pi fun _ : Fin J => ν) :=
    measurePreserving_arrowCongr' (fun _ : Fin J => ν) (fun _ : Fin J => ν)
      e (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id ν)
  have hs : σ ⁻¹' event k = event j := by
    ext x
    change (∀ l, l ≠ k → x (e.symm l) < x (e.symm k)) ↔ ∀ l, l ≠ j → x l < x j
    have hjk : e j = k := Equiv.swap_apply_left j k
    have hkj : e.symm k = j := e.symm_apply_eq.mpr hjk.symm
    rw [hkj]
    constructor
    · intro h l hl
      have ne : e l ≠ k := by rw [← hjk]; exact e.injective.ne hl
      simpa using h (e l) ne
    · intro h l hl
      apply h
      intro hlj
      apply hl
      simpa [hlj, hjk] using (e.apply_symm_apply l).symm
  rw [← hs, Measure.real, Measure.real, hp.measure_preimage (measurable_event k).nullMeasurableSet]

theorem ae_distinct_coordinates {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) {i j : Fin (n+1)} (hij : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => ν), x i ≠ x j := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let ρ := Measure.pi fun _ : Fin n => ν
  have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ≠ p.2 k} := by
    change MeasurableSet ({p : ℝ × (Fin n → ℝ) | p.1 = p.2 k}ᶜ)
    apply MeasurableSet.compl
    exact measurableSet_eq_fun (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
      ((measurable_pi_apply k).comp measurable_snd)
  have hp : ∀ᵐ p ∂ν.prod ρ, p.1 ≠ p.2 k := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    apply ae_of_all
    intro y
    simpa [ae_iff] using hν (y k)
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i).quasiMeasurePreserving.ae hp

theorem probability_iid_winner {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} = 0) (j : Fin (n+1)) :
    (Measure.pi fun _ : Fin (n+1) => ν).real (event j) = 1 / ((n+1 : ℕ) : ℝ) := by
  classical
  let μ := Measure.pi fun _ : Fin (n+1) => ν
  have hinj : ∀ᵐ x ∂μ, Function.Injective x := by
    have hp : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → x i ≠ x j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro k
      by_cases h : i = k
      · filter_upwards [] with x; simp [h]
      · filter_upwards [ae_distinct_coordinates ν hν h] with x hx using fun _ => hx
    filter_upwards [hp] with x hx using fun a b hab => by
      by_contra h
      exact hx a b h hab
  have he : (⋃ k : Fin (n+1), event k) =ᵐ[μ] Set.univ := by
    filter_upwards [hinj] with x hx
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x ⟨j, Finset.mem_univ j⟩
      exact mem_iUnion.mpr ⟨k, fun l hl => lt_of_le_of_ne (hk l (Finset.mem_univ l)) (hx.ne hl)⟩
  have hsum : (∑ k : Fin (n+1), μ.real (event k)) = 1 := by
    rw [← measureReal_iUnion_fintype (fun _ _ h => events_disjoint h) measurable_event,
      measureReal_congr he, probReal_univ]
  have hprod : ((n+1 : ℕ) : ℝ) * μ.real (event j) = 1 := by
    have hs : (∑ k : Fin (n+1), μ.real (event k)) = ∑ _ : Fin (n+1), μ.real (event j) :=
      Finset.sum_congr rfl (fun k _ => mass_eq_of_iid ν k j)
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  exact (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])

theorem gaussian_winner {n : ℕ} (m : ℝ) (v : NNReal) (hv : v ≠ 0) (j : Fin (n+1)) :
    (Measure.pi fun _ : Fin (n+1) => ProbabilityTheory.gaussianReal m v).real (event j) =
      1 / ((n+1 : ℕ) : ℝ) := by
  apply probability_iid_winner
  intro x
  apply ProbabilityTheory.gaussianReal_absolutelyContinuous m hv
  exact measure_singleton x

end SelectedEnergy.WinnerMass

#print axioms SelectedEnergy.WinnerMass.measurable_event
#print axioms SelectedEnergy.WinnerMass.events_disjoint
#print axioms SelectedEnergy.WinnerMass.mass_eq_of_iid
#print axioms SelectedEnergy.WinnerMass.ae_distinct_coordinates
#print axioms SelectedEnergy.WinnerMass.probability_iid_winner
#print axioms SelectedEnergy.WinnerMass.gaussian_winner
