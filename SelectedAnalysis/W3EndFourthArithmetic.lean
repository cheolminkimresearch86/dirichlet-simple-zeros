module

public import SelectedAnalysis.W3EndMajorant
public import SelectedAnalysis.W2ExplicitBridge

@[expose] public section

noncomputable section
open Finset ArithmeticFunction Filter MeasureTheory W2Fourth W2ProductMean W2Calls W2Coeff
open W2Mean W2Moments W2ExplicitBridge SelectedEnergy.Mertens
open scoped ArithmeticFunction BigOperators
namespace W3EndFourth

def compositeWeight (n : ℕ) : ℝ := if n.Prime then 0 else Λ n / Real.sqrt n

private theorem comp_nonneg (n : ℕ) : 0 ≤ compositeWeight n := by
  unfold compositeWeight
  split <;> positivity

private theorem one_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    compositeWeight (p^(k+2)) ≤ coeff p * (3/4:ℝ)^k := by
  let r := Real.sqrt (p : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hr2 : r^2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs : Real.sqrt ((p^(k+2) : ℕ):ℝ) = r^(k+2) := by
    rw [Nat.cast_pow, ←hr2,pow_right_comm,Real.sqrt_sq (pow_nonneg hr.le _)]
  have hi : r⁻¹ ≤ 3/4 := by
    rw [inv_eq_one_div,div_le_div_iff₀ hr (by norm_num : (0:ℝ)<4)]
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    by_contra! hn
    nlinarith [mul_pos (show 0 < 4-3*r by linarith) (show 0 < 4+3*r by positivity)]
  unfold compositeWeight
  split_ifs with h
  · positivity [show 0 ≤ coeff p by exact div_nonneg (primeLog_nonneg _) (Nat.cast_nonneg _)]
  · rw [vonMangoldt_apply_pow (by omega : k+2 ≠ 0),vonMangoldt_apply_prime hp,hs]
    have eq : Real.log p / r^(k+2) = coeff p * (r⁻¹)^k := by
      unfold coeff primeLog
      rw [if_pos hp,pow_add,←hr2,inv_pow]
      field_simp [hr.ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hi k)
      (div_nonneg (primeLog_nonneg _) (Nat.cast_nonneg _))

theorem composite_sum (N : ℕ) :
    ∑ n ∈ range (N+1), compositeWeight n ≤ 4 * primeSum N := by
  classical
  let A := primeSet N ×ˢ range (N+1)
  let key := fun pk : ℕ × ℕ => pk.1^(pk.2+2)
  let S := (range (N+1)).filter (fun n => compositeWeight n ≠ 0)
  have eqS : ∑ n ∈ range (N+1), compositeWeight n = ∑ n ∈ S, compositeWeight n := by
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : compositeWeight n = 0 <;> simp [h]
  have sub : S ⊆ A.image key := by
    intro n hn
    obtain ⟨hnN,hne⟩ := mem_filter.mp hn
    have hp : ¬n.Prime := by intro h; exact hne (by simp [compositeWeight,h])
    have hl : Λ n ≠ 0 := by intro h; exact hne (by simp [compositeWeight,h,hp])
    obtain ⟨p,k,pr,hk,eq⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hl)
    have htwo : 2≤k := by
      by_contra! h
      have e : k=1 := by omega
      rw [e,pow_one] at eq
      exact hp (eq ▸ pr)
    have hk' : k-2+2=k := by omega
    have hN : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hnN)
    have hpN : p ≤ N := (le_self_pow₀ pr.one_le (by omega : k≠0)).trans (eq.trans_le hN)
    have hkn : k < p^k := Nat.lt_pow_self pr.one_lt
    exact mem_image.mpr ⟨(p,k-2),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range_succ_iff.mpr hpN,pr⟩,
        mem_range.mpr (by omega)⟩,by simp [key,hk',eq]⟩
  have sg : (∑ k ∈ range (N+1), (3/4:ℝ)^k) ≤ 4 := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)).sum_le_tsum
      (range (N+1)) (fun _ _ => pow_nonneg (by norm_num) _)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    norm_num at h
    exact h
  rw [eqS]
  calc
    _ ≤ ∑ n ∈ A.image key, compositeWeight n :=
      sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => comp_nonneg n)
    _ ≤ ∑ pk ∈ A, compositeWeight (key pk) :=
      sum_image_le_of_nonneg (fun n _ => comp_nonneg n)
    _ ≤ ∑ pk ∈ A, coeff pk.1*(3/4:ℝ)^pk.2 :=
      sum_le_sum fun pk hk => one_power ((mem_filter.mp (mem_product.mp hk).1).2) _
    _ = (∑ p ∈ primeSet N, coeff p)*(∑ k ∈ range (N+1), (3/4:ℝ)^k) := by
      simp only [A,sum_product,mul_sum,sum_mul]
      exact sum_comm
    _ ≤ (∑ p ∈ primeSet N, coeff p)*4 :=
      mul_le_mul_of_nonneg_left sg (sum_nonneg fun i _ => div_nonneg (primeLog_nonneg _) (Nat.cast_nonneg _))
    _ = 4 * primeSum N := by
      rw [mul_comm]
      congr 1
      unfold primeSet primeSum
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [hp,coeff,primeLog]

end W3EndFourth
