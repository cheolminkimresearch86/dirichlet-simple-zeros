module

public import SelectedAnalysis.W2PrimeWords
public import SelectedAnalysis.W2CovarianceTaper

@[expose] public section
open scoped BigOperators Topology
open Finset Filter
noncomputable section
namespace W2PrimeWords

def cutoff (T : ℝ) := ⌊(W2Coeff.X T)^2⌋₊
def primesTo (M : ℕ) := (Icc 1 M).filter Nat.Prime
def shortSet (T : ℝ) := primesTo (cutoff T)
def actual {q k : ℕ} (χ : Fin k → DirichletCharacter ℂ q) (T : ℝ) (i : Fin k) (p : ℕ) :=
  W2Coeff.shortAt (χ i) T (W2Coeff.X T) p

theorem shortSet_prime {T : ℝ} {p : ℕ} (hp : p∈shortSet T) : p.Prime :=
  (mem_filter.mp hp).2
theorem shortSet_cutoff {T : ℝ} {p : ℕ} (hp : p∈shortSet T) : p≤cutoff T :=
  (mem_Icc.mp (mem_filter.mp hp).1).2

theorem true_short_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Tendsto (fun T => ∑ p ∈ shortSet T, ‖W2Coeff.shortAt χ T (W2Coeff.X T) p‖^2)
      atTop (𝓝 2) := by
  have h := (SelectedEnergy.Covariance.finite_short_covariance χ χ).mul_const 2
  simp only [ite_true,one_mul,if_pos rfl] at h
  apply h.congr
  intro T
  rw [Finset.sum_mul]
  have e : ∀ i : Fin (cutoff T),
      ((W2Coeff.shortVec χ T (W2Coeff.X T) _ i * star (W2Coeff.shortVec χ T (W2Coeff.X T) _ i)).re / 2) * 2 =
        ‖W2Coeff.shortAt χ T (W2Coeff.X T) (i.val+1)‖^2 := by
    intro i
    rw [div_mul_cancel₀ _ (by norm_num),Complex.sq_norm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    rfl
  unfold shortSet primesTo
  rw [Finset.sum_filter_of_ne (by
    intro n hn h
    by_contra hp
    exact h (by simp [W2Coeff.shortAt,hp]))]
  exact (Finset.sum_congr rfl (fun i _ => e i)).trans
    (one_to_N _ (fun n => ‖W2Coeff.shortAt χ T (W2Coeff.X T) n‖^2))

theorem actual_bound_limit {q k : ℕ} [NeZero q]
    (χ : Fin k → DirichletCharacter ℂ q) :
    Tendsto (fun T => bound (shortSet T) (actual χ T)) atTop
      (𝓝 (Real.sqrt (k.factorial * (2:ℝ)^k))) := by
  have h := tendsto_finsetProd univ (fun (i : Fin k) _ => true_short_energy (χ i))
  simpa [bound,actual] using (h.const_mul (k.factorial:ℝ)).sqrt

/-- Arbitrary fixed signed monomials in the actual short character sums:
their true height averages minus the complete multiplicity-balanced
diagonal tend to zero. No short-moment or MV estimate is assumed. -/
theorem short_time_minus_balanced {q k l : ℕ} [NeZero q]
    (χ : Fin k → DirichletCharacter ℂ q) (ξ : Fin l → DirichletCharacter ℂ q) :
    Tendsto (fun T => timePair (shortSet T) (shortSet T) (actual χ T) (actual ξ T) T T -
       balancedPair (shortSet T) (shortSet T) (actual χ T) (actual ξ T)) atTop (𝓝 0) := by
  let N := fun T => cutoff T ^ (k+l)
  have hl : ∀ᶠ T : ℝ in atTop, (N T : ℝ) ≤ T ^ (0:ℝ) * W2Scales.X T ^ (2*(k+l)) := by
    filter_upwards with T
    simp only [Real.rpow_zero,one_mul,N,Nat.cast_pow,cutoff,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (sq_nonneg _)) _
  have limit := W2Scales.length_loss (a:=0) (by norm_num) (k+l) N hl
  have main := (((limit.const_mul (4:ℝ)).mul (actual_bound_limit χ)).mul (actual_bound_limit ξ))
  simp only [mul_zero,zero_mul] at main
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ main
  filter_upwards [eventually_gt_atTop (0:ℝ), W2Scales.X_atTop.eventually_ge_atTop 1] with T hT hX
  have hM : 0 < cutoff T := Nat.floor_pos.mpr (one_le_pow₀ hX)
  have hNF : 0 < N T := pow_pos hM _
  have mv := time_to_balanced (s:=shortSet T) (v:=shortSet T)
    (fun _ => shortSet_prime) (fun _ => shortSet_prime)
    (fun _ => shortSet_cutoff) (fun _ => shortSet_cutoff)
    (Nat.pow_le_pow_right hM (Nat.le_add_right k l))
    (Nat.pow_le_pow_right hM (Nat.le_add_left l k)) hNF (actual χ T) (actual ξ T) T T hT
  calc _ ≤ _ := mv
       _ = _ := by ring

end W2PrimeWords
