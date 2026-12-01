module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.List.Permutation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SelectedAnalysis.W2Mean

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
namespace W2PrimeWords

def words (s : Finset ℕ) (k : ℕ) := Fintype.piFinset (fun _ : Fin k => s)
def index {k : ℕ} (w : Fin k → ℕ) := ∏ i, w i
def weight {k : ℕ} (a : Fin k → ℕ → ℂ) (w : Fin k → ℕ) := ∏ i, a i (w i)
def fibre (s : Finset ℕ) (k n : ℕ) := (words s k).filter (fun w => index w = n)
def coeff {k : ℕ} (s : Finset ℕ) (a : Fin k → ℕ → ℂ) (n : ℕ) :=
  ∑ w ∈ fibre s k n, weight a w

/-- Unique factorization describes exactly when two short-prime words
(possibly of different degrees) share a Fourier frequency. -/
theorem word_diagonal {s v : Finset ℕ} {k l : ℕ} (hs : ∀ p∈s, p.Prime)
    (hv : ∀ p∈v, p.Prime) {w : Fin k → ℕ} {u : Fin l → ℕ}
    (hw : w ∈ words s k) (hu : u ∈ words v l) :
    index w = index u ↔ (List.ofFn w).Perm (List.ofFn u) := by
  constructor
  · intro eq
    have resolve {s : Finset ℕ} {k : ℕ} {w : Fin k → ℕ}
        (hs : ∀ p∈s, p.Prime) (hw : w ∈ words s k) :
        (List.ofFn w).Perm (index w).primeFactorsList := by
      apply Nat.primeFactorsList_unique List.prod_ofFn
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hs _ (Fintype.mem_piFinset.mp hw i)
    exact (eq ▸ resolve hs hw).trans (resolve hv hu).symm
  · intro h
    simpa only [List.prod_ofFn,index] using h.prod_eq

/-- Every coefficient collects at most k! ordered words. Repeated primes
reduce the number of distinct words in the fibre. -/
theorem fibre_card {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) (k n : ℕ) :
    (fibre s k n).card ≤ k.factorial := by
  by_cases h : (fibre s k n).Nonempty
  · obtain ⟨w,hw⟩ := h
    have hu := Finset.mem_filter.mp hw
    calc _ ≤ (List.ofFn w).permutations.toFinset.card := by
            apply Finset.card_le_card_of_injOn List.ofFn _ List.ofFn_injective.injOn
            intro u hu'
            obtain ⟨huw,hun⟩ := Finset.mem_filter.mp hu'
            exact List.mem_toFinset.mpr (List.mem_permutations.mpr
              ((word_diagonal hs hs huw hu.1).mp (hun.trans hu.2.symm)))
         _ ≤ (List.ofFn w).permutations.length := List.toFinset_card_le _
         _ = _ := by simp [List.length_permutations]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

theorem coeff_sq_le {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {k : ℕ}
    (a : Fin k → ℕ → ℂ) (n : ℕ) :
    ‖coeff s a n‖^2 ≤ k.factorial * ∑ w ∈ fibre s k n, ‖weight a w‖^2 := by
  have q := Finset.sum_mul_sq_le_sq_mul_sq (fibre s k n)
      (fun _ => (1:ℝ)) (fun w => ‖weight a w‖)
  have q' : (∑ w ∈ fibre s k n, ‖weight a w‖)^2 ≤
      ((fibre s k n).card:ℝ)*(∑ w ∈ fibre s k n, ‖weight a w‖^2) := by simpa using q
  calc _ ≤ (∑ w ∈ fibre s k n, ‖weight a w‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
       _ ≤ _ := q'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card hs k n)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Counting all collisions charges at most k! times the product of k
coefficient square sums. Factors can belong to different characters. -/
theorem coeff_energy {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {k : ℕ}
    (a : Fin k → ℕ → ℂ) (t : Finset ℕ) :
    (∑ n ∈ t, ‖coeff s a n‖^2) ≤ (k.factorial:ℝ) * ∏ i, ∑ p ∈ s, ‖a i p‖^2 := by
  apply (Finset.sum_le_sum (fun n _ => coeff_sq_le hs a n)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [fibre,Finset.sum_fiberwise_eq_sum_filter]
  calc _ ≤ ∑ w ∈ words s k, ‖weight a w‖^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
       _ = _ := by
         simp only [words,weight,norm_prod,←Finset.prod_pow]
         exact Finset.sum_prod_piFinset s (fun i p => ‖a i p‖^2)

theorem one_to_N {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ i : Fin N, f (i.val+1)) = ∑ n ∈ Icc 1 N, f n := by
  apply Finset.sum_bij (fun i _ => i.val+1)
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
  · intro i _ j _ eq
    exact Fin.ext (by omega)
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    refine ⟨⟨n-1,by omega⟩,Finset.mem_univ _,?_⟩
    simp; omega
  · intro i _; rfl

def vec {k : ℕ} (s : Finset ℕ) (a : Fin k → ℕ → ℂ) (N : ℕ) (i : Fin N) :=
  coeff s a (i.val+1)

theorem vec_energy {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {k : ℕ}
    (a : Fin k → ℕ → ℂ) (N : ℕ) :
    (∑ i, ‖vec s a N i‖^2) ≤ (k.factorial:ℝ) * ∏ i, ∑ p ∈ s, ‖a i p‖^2 := by
  unfold vec
  rw [one_to_N N (fun n => ‖coeff s a n‖^2)]
  exact coeff_energy hs a (Icc 1 N)

theorem osc_prod {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0<w i) (t : ℝ) :
    (∏ i, W2Mean.osc (-Real.log (w i)) t) = W2Mean.osc (-Real.log (index w)) t := by
  have gen (S : Finset (Fin k)) : (∏ i ∈ S, W2Mean.osc (-Real.log (w i)) t) =
      W2Mean.osc (-Real.log (∏ i ∈ S, (w i:ℝ))) t := by
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.prod_insert ha,ih,W2Mean.osc_mul,Real.log_mul]
      · congr 1; ring
      · exact_mod_cast (hw a).ne'
      · exact (Finset.prod_pos (fun i _ => (show (0:ℝ)<w i by exact_mod_cast hw i))).ne'
  simpa [index] using gen univ

theorem index_interval {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {M k N : ℕ}
    (hM : ∀ p∈s, p≤M) (hN : M^k ≤ N) {w : Fin k → ℕ} (hw : w∈words s k) :
    index w ∈ Icc 1 N := by
    have small := Finset.prod_le_prod' (s:= (univ : Finset (Fin k))) (g := fun _ => M)
        (fun i _ => hM _ (Fintype.mem_piFinset.mp hw i))
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun i _ => (hs _ (Fintype.mem_piFinset.mp hw i)).pos),
      (by simpa [index] using (le_trans small (by simpa using hN)))⟩

/-- The compressed integer-index polynomial is exactly the product of the
original short prime sums, for arbitrary fixed degree and coefficients. -/
theorem product_dp {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {M k N : ℕ}
    (hM : ∀ p∈s, p≤M) (hN : M^k ≤ N) (a : Fin k → ℕ → ℂ) (t : ℝ) :
    W2Mean.dp (vec s a N) t = ∏ i, ∑ p ∈ s, a i p * W2Mean.osc (-Real.log p) t := by
  have eq (n : ℕ) : coeff s a n * W2Mean.osc (-Real.log n) t =
      ∑ w ∈ fibre s k n, weight a w * W2Mean.osc (-Real.log (index w)) t := by
    rw [coeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    rw [(Finset.mem_filter.mp hw).2]
  calc _ = ∑ n ∈ Icc 1 N, coeff s a n * W2Mean.osc (-Real.log n) t := by
          unfold W2Mean.dp vec W2Mean.freq
          simpa only [Nat.cast_add,Nat.cast_one] using
            one_to_N N (fun n => coeff s a n * W2Mean.osc (-Real.log n) t)
       _ = ∑ w ∈ words s k, weight a w * W2Mean.osc (-Real.log (index w)) t := by
          simp_rw [eq]; exact Finset.sum_fiberwise_of_maps_to (fun _ hw => index_interval hs hM hN hw) _
       _ = _ := by
          rw [Finset.prod_univ_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [weight,Finset.prod_mul_distrib,osc_prod (fun i => (hs _ (Fintype.mem_piFinset.mp hw i)).pos)]

/-- Every prime divisor of an aggregated short index is in the short set;
there is no assumption that the product index itself is a small prime. -/
theorem support_divisor {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) {k : ℕ}
    {w : Fin k → ℕ} (hw : w ∈ words s k) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ index w) : p ∈ s := by
  have pos : 0 < index w := Finset.prod_pos (fun i _ => (hs _ (Fintype.mem_piFinset.mp hw i)).pos)
  have hlist : (List.ofFn w).Perm (index w).primeFactorsList :=
    Nat.primeFactorsList_unique List.prod_ofFn (by
      intro q hq; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq; exact hs _ (Fintype.mem_piFinset.mp hw i))
  have hm : p ∈ (index w).primeFactorsList := Nat.mem_primeFactorsList'.mpr ⟨hp,hd,pos.ne'⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hlist.mem_iff.mpr hm)
  exact Fintype.mem_piFinset.mp hw i

def balancedPair {k l : ℕ} (s v : Finset ℕ) (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ) : ℂ :=
  ∑ w ∈ words s k, ∑ u ∈ words v l,
    if (List.ofFn w).Perm (List.ofFn u) then weight a w * star (weight b u) else 0

/-- All diagonal terms, including repeated primes, are retained with their
actual character weights. The surviving condition is equality of prime
multiplicities, the orthogonality rule for independent unit-circle phases. -/
theorem diag_balanced {s v : Finset ℕ} (hs : ∀ p∈s, p.Prime) (hv : ∀ p∈v, p.Prime)
    {k l N : ℕ} (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ)
    (hlen : ∀ w∈words s k, index w ∈ Icc 1 N) :
    W2Mean.diag (vec s a N) (vec v b N) = balancedPair s v a b := by
  classical
  unfold W2Mean.diag vec
  rw [one_to_N N (fun n => coeff s a n * star (coeff v b n))]
  calc _ = ∑ n ∈ Icc 1 N, ∑ w ∈ fibre s k n, weight a w * star (coeff v b (index w)) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [coeff,Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w hw; rw [(Finset.mem_filter.mp hw).2]
       _ = ∑ w ∈ words s k, weight a w * star (coeff v b (index w)) :=
            Finset.sum_fiberwise_of_maps_to hlen _
       _ = _ := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [coeff,star_sum,Finset.mul_sum,fibre,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro u hu
          by_cases h : index u = index w
          · simp [h,(word_diagonal hs hv hw hu).mp h.symm]
          · have hh : ¬(List.ofFn w).Perm (List.ofFn u) := fun e => h ((word_diagonal hs hv hw hu).mpr e).symm
            simp [h,hh]

def poly {k : ℕ} (s : Finset ℕ) (a : Fin k → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∏ i, ∑ p ∈ s, a i p * W2Mean.osc (-Real.log p) t
def timePair {k l : ℕ} (s v : Finset ℕ) (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ)
    (S H : ℝ) : ℂ :=
  (H : ℂ)⁻¹ * ∫ t in S..S+H, poly s a t * star (poly v b t)
def bound {k : ℕ} (s : Finset ℕ) (a : Fin k → ℕ → ℂ) : ℝ :=
  Real.sqrt (k.factorial * ∏ i, ∑ p ∈ s, ‖a i p‖^2)

/-- Uniform in the start of the interval, for all fixed unsigned
monomials on each side of the conjugate (with mixed characters). -/
theorem time_to_balanced {s v : Finset ℕ} (hs : ∀ p∈s, p.Prime)
    (hv : ∀ p∈v, p.Prime) {M k l N : ℕ} (hM : ∀ p∈s, p≤M) (hM' : ∀ p∈v, p≤M)
    (hr : M^k ≤ N) (hr' : M^l ≤ N) (hN : 0<N)
    (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ) (S H : ℝ) (hH : 0<H) :
    ‖timePair s v a b S H - balancedPair s v a b‖ ≤
      (4*(N:ℝ)/H)*(1+Real.log N)*bound s a*bound v b := by
  have eq : timePair s v a b S H = W2Mean.crossMean (vec s a N) (vec v b N) S H := by
    unfold timePair W2Mean.crossMean poly
    simp_rw [product_dp hs hM hr,product_dp hv hM' hr']
  rw [eq,←diag_balanced hs hv a b (fun _ hw => index_interval hs hM hr hw)]
  apply (W2Mean.elementary_log _ _ _ _ hN hH).trans
  have hp : 0≤4*(N:ℝ)/H*(1+Real.log N) := by
    have hlog := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)
    positivity
  apply mul_le_mul _ (Real.sqrt_le_sqrt (vec_energy hv b N)) (Real.sqrt_nonneg _)
    (mul_nonneg hp (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (vec_energy hs a N)) hp

theorem balanced_degree_mismatch {s v : Finset ℕ} {k l : ℕ} (h : k ≠ l)
    (a : Fin k → ℕ → ℂ) (b : Fin l → ℕ → ℂ) : balancedPair s v a b = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  apply Finset.sum_eq_zero
  intro u _
  apply if_neg
  exact fun e => h (by simpa using e.length_eq)

end W2PrimeWords
