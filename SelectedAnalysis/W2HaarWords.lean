module

public import SelectedAnalysis.W2PhaseLaw
public import SelectedAnalysis.W2PrimeWords

@[expose] public section

noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance haarWordProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance W2HaarWordsProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance W2HaarWordsCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩

namespace SelectedEnergy.Covariance
open W2PrimeWords

def multiplicities (N : ℕ) (l : List ℕ) (i : Fin N) : ℤ := (l.count (i.val+1) : ℕ)
def primePhase (N p : ℕ) := mFourier (multiplicities N [p])

theorem primePhase_eq_coordinate {N : ℕ} (i : Fin N) :
    primePhase N (i.val+1) = phase i := by
  unfold primePhase phase
  congr 1
  funext j
  change (([i.val+1].count (j.val+1) : ℕ) : ℤ) = (Pi.single i (1:ℤ) : Fin N → ℤ) j
  by_cases e : i=j
  · subst j; simp
  · have h : i.val + 1 ≠ j.val + 1 := fun t => e (Fin.ext (by omega))
    simp [List.count_cons,Pi.single_eq_of_ne (Ne.symm e),h,show i.val ≠ j.val from fun a => e (Fin.ext a)]

private theorem list_frequency (N : ℕ) (l : List ℕ) (x : UnitAddTorus (Fin N)) :
    (l.map (fun n => primePhase N n x)).prod = mFourier (multiplicities N l) x := by
  induction l with
  | nil =>
    have e : multiplicities N [] = 0 := by ext i; simp [multiplicities]
    simp [e,mFourier_zero]
  | cons p l ih =>
    rw [List.map_cons,List.prod_cons,ih,primePhase,←mFourier_add]
    congr 2; funext i
    simp [multiplicities,List.count_cons]
    split_ifs <;> omega

private theorem word_frequency (N : ℕ) {k : ℕ} (w : Fin k → ℕ) (x : UnitAddTorus (Fin N)) :
    (∏ i, primePhase N (w i) x) = mFourier (multiplicities N (List.ofFn w)) x := by
  have h := list_frequency N (List.ofFn w) x
  simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using h

private theorem frequency_perm {N : ℕ} {L R : List ℕ}
    (hL : ∀ p∈L, 1≤p ∧ p≤N) (hR : ∀ p∈R, 1≤p ∧ p≤N) :
    multiplicities N L = multiplicities N R ↔ L.Perm R := by
  constructor
  · intro e
    apply List.perm_iff_count.mpr
    intro n
    by_cases hn : 1 ≤ n ∧ n ≤ N
    · have t := congrFun e (⟨n-1,by omega⟩ : Fin N)
      simp only [multiplicities,show n-1+1 = n by omega] at t
      exact_mod_cast t
    · have nl : n ∉ L := fun hm => hn (hL n hm)
      have nr : n ∉ R := fun hm => hn (hR n hm)
      simp [List.count_eq_zero_of_not_mem nl,List.count_eq_zero_of_not_mem nr]
  · intro h
    funext i
    simp only [multiplicities,h.count_eq _]

def phasePolynomial {k : ℕ} (N : ℕ) (s : Finset ℕ) (a : Fin k → ℕ → ℂ)
    (x : UnitAddTorus (Fin N)) : ℂ := ∏ i, ∑ p ∈ s, a i p * primePhase N p x

private theorem phase_expansion {k : ℕ} (N : ℕ) (s : Finset ℕ) (a : Fin k → ℕ → ℂ)
    (x : UnitAddTorus (Fin N)) :
    phasePolynomial N s a x =
      ∑ w ∈ words s k, W2PrimeWords.weight a w * mFourier (multiplicities N (List.ofFn w)) x := by
  unfold phasePolynomial
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro w _
  simp only [W2PrimeWords.weight,prod_mul_distrib,word_frequency]

/-- Arbitrary fixed complex mixed moment in the genuine normalized product
Haar law. Frequency agreement is exactly equality of all multiplicities;
repeated primes survive with the original coefficient product. -/
theorem haar_balanced_pair {N k l : ℕ} (s t : Finset ℕ) (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ)
    (hs : ∀ p∈s, 1 ≤ p ∧ p ≤ N) (ht : ∀ p∈t, 1 ≤ p ∧ p ≤ N) :
    (∫ x : UnitAddTorus (Fin N), phasePolynomial N s a x * star (phasePolynomial N t b x)) =
      balancedPair s t a b := by
  let A := fun w : Fin k → ℕ => mFourier (multiplicities N (List.ofFn w))
  let B := fun u : Fin l → ℕ => mFourier (multiplicities N (List.ofFn u))
  let f := fun w u (x : UnitAddTorus (Fin N)) =>
    (W2PrimeWords.weight a w * A w x) * star (W2PrimeWords.weight b u * B u x)
  have integ (w u) : Integrable (f w u) :=
    ((continuous_const.mul (A w).continuous).mul (continuous_const.mul (B u).continuous).star).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [phase_expansion,star_sum, sum_mul, mul_sum]
  change (∫ x, ∑ w ∈ words s k, ∑ u ∈ words t l, f w u x) = _
  rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun u _ => integ w u]
  unfold balancedPair
  apply sum_congr rfl
  intro w hw
  rw [integral_finsetSum _ fun u _ => integ w u]
  apply sum_congr rfl
  intro u hu
  have inner := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin N)))
    (multiplicities N (List.ofFn u)) (multiplicities N (List.ofFn w))
  rw [ContinuousMap.inner_toLp] at inner
  have cond := frequency_perm (N:=N) (L:=List.ofFn w) (R:=List.ofFn u)
    (fun p hm => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm; exact hs _ (Fintype.mem_piFinset.mp hw i))
    (fun p hm => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm; exact ht _ (Fintype.mem_piFinset.mp hu i))
  have move (x) : f w u x = (W2PrimeWords.weight a w * star (W2PrimeWords.weight b u)) * (A w x * star (B u x)) := by
    dsimp only [f]; rw [star_mul']; ring
  simp_rw [move]; rw [integral_const_mul]
  change _ * (∫ x, A w x * (starRingEnd ℂ) (B u x)) = _
  rw [show (∫ x, A w x * (starRingEnd ℂ) (B u x)) = _ from inner]
  by_cases h : (List.ofFn w).Perm (List.ofFn u)
  · simp [h,(cond.mpr h).symm]
  · have hn : multiplicities N (List.ofFn u) ≠ multiplicities N (List.ofFn w) := fun e => h (cond.mp e.symm)
    simp [hn,h]

end SelectedEnergy.Covariance
