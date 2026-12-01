module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

/-! Elementary finite convolution on the set of positive distances.
A direction and a distance specify a partial matching on the indices. -/
open scoped BigOperators
open Finset
namespace W2Schur
set_option maxHeartbeats 700000

private def diagonal {N : ℕ} (d : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1.val + d + 1 = p.2.val

private theorem projection {N : ℕ} (s : Finset (Fin N × Fin N))
    (pr : Fin N × Fin N → Fin N) (inj : Set.InjOn pr s) (v : Fin N → ℝ) :
    (∑ p ∈ s, v (pr p) ^ 2) ≤ ∑ i, v i ^ 2 := by
  classical
  calc _ = ∑ i ∈ s.image pr, v i ^ 2 := (Finset.sum_image inj).symm
       _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Each forward gap d+1 defines a partial matching. Cauchy–Schwarz on
that matching controls its sum by the full coefficient norms. -/
theorem shifted_cs {N : ℕ} (a b : Fin N → ℂ) (d : ℕ) :
    (∑ i, ∑ j, if i.val + d + 1 = j.val then ‖a i‖*‖b j‖ else 0) ≤
      Real.sqrt (∑ i, ‖a i‖^2) * Real.sqrt (∑ j, ‖b j‖^2) := by
  have first : Set.InjOn (Prod.fst : Fin N × Fin N → Fin N) (↑(diagonal (N:=N) d)) := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
    obtain rfl : i = k := eq
    have h1 : i.val+d+1 = j.val := (Finset.mem_filter.mp h).2
    have h2 : i.val+d+1 = l.val := (Finset.mem_filter.mp h').2
    congr 1
    exact Fin.ext (h1.symm.trans h2)
  have second : Set.InjOn (Prod.snd : Fin N × Fin N → Fin N) (↑(diagonal (N:=N) d)) := by
    rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
    obtain rfl : j = l := eq
    have h1 : i.val+d+1 = j.val := (Finset.mem_filter.mp h).2
    have h2 : k.val+d+1 = j.val := (Finset.mem_filter.mp h').2
    congr 1
    exact Fin.ext (by omega)
  have hsum :
      (∑ p ∈ diagonal (N:=N) d, ‖a p.1‖ * ‖b p.2‖) =
      ∑ i, ∑ j, if i.val+d+1=j.val then ‖a i‖*‖b j‖ else 0 := by
    change (∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1.val+d+1=p.2.val), ‖a p.1‖*‖b p.2‖) = _
    rw [Finset.sum_filter]
    exact Fintype.sum_prod_type _
  rw [←hsum]
  apply (Real.sum_mul_le_sqrt_mul_sqrt (diagonal (N:=N) d)
    (fun p : Fin N × Fin N => ‖a p.1‖) (fun p : Fin N × Fin N => ‖b p.2‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (projection (diagonal d) Prod.fst first (fun i => ‖a i‖)))
    (Real.sqrt_le_sqrt (projection (diagonal d) Prod.snd second (fun j => ‖b j‖))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private noncomputable def side {N : ℕ} (i j : Fin N) : ℝ :=
  ∑ d ∈ range (N-1), if i.val+d+1=j.val then 1/((d:ℝ)+1) else 0

private theorem side_eq {N : ℕ} {i j : Fin N} (h : i.val < j.val) :
    side i j = 1/((j.val:ℝ)-(i.val:ℝ)) := by
  let d := j.val-i.val-1
  have aux : i.val+d+1 = j.val := by dsimp [d]; omega
  have mem : d ∈ range (N-1) := by
    apply Finset.mem_range.mpr
    have := j.isLt
    omega
  unfold side
  rw [Finset.sum_eq_single_of_mem d mem]
  · rw [if_pos aux]
    have hx : (i.val:ℝ)+(d:ℝ)+1=(j.val:ℝ) := by exact_mod_cast aux
    congr 1
    linarith
  · intro e _ hend
    exact if_neg (by omega)

private theorem side_zero {N : ℕ} {i j : Fin N} (h : j.val ≤ i.val) : side i j = 0 :=
  Finset.sum_eq_zero fun d _ => if_neg (by omega)

private theorem split_weight {N : ℕ} (i j : Fin N) :
    1/|(i.val:ℝ)-(j.val:ℝ)| = side i j + side j i := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [side_eq h, side_zero h.le,add_zero,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h.le)
  · obtain rfl : i=j := Fin.ext h
    simp [side_zero (le_refl i.val)]
  · rw [side_zero h.le,side_eq h,zero_add,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h.le)

private theorem upper_bound {N : ℕ} (a b : Fin N → ℂ) :
    (∑ i, ∑ j, (‖a i‖*‖b j‖)*side i j) ≤
      (∑ d ∈ range (N-1), 1/((d:ℝ)+1)) *
      (Real.sqrt (∑ i, ‖a i‖^2) * Real.sqrt (∑ j, ‖b j‖^2)) := by
  let w (d : ℕ) : ℝ := 1/((d:ℝ)+1)
  let f (i j : Fin N) (d : ℕ) : ℝ := if i.val+d+1=j.val then ‖a i‖*‖b j‖ else 0
  have h (i j : Fin N) : (‖a i‖*‖b j‖)*side i j = ∑ d ∈ range (N-1), w d*f i j d := by
    rw [side,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases e : i.val+d+1=j.val <;> simp [w,f,e,mul_comm]
  simp_rw [h]
  calc (∑ i, ∑ j, ∑ d ∈ range (N-1), w d * f i j d) =
       ∑ d ∈ range (N-1), ∑ i, ∑ j, w d*f i j d := by
         simp_rw [show ∀ i : Fin N, (∑ j, ∑ d ∈ range (N-1), w d*f i j d) =
           ∑ d ∈ range (N-1), ∑ j, w d*f i j d from fun _ => Finset.sum_comm]
         rw [Finset.sum_comm]
       _ = ∑ d ∈ range (N-1), w d * (∑ i, ∑ j, f i j d) := by simp_rw [Finset.mul_sum]
       _ ≤ ∑ d ∈ range (N-1), w d *
           (Real.sqrt (∑ i, ‖a i‖^2) * Real.sqrt (∑ j, ‖b j‖^2)) := by
         apply Finset.sum_le_sum
         intro d _
         exact mul_le_mul_of_nonneg_left (shifted_cs a b d) (by dsimp [w]; positivity)
       _ = _ := (Finset.sum_mul _ _ _).symm

/-- Schur bound for the full reciprocal-distance matrix, with zero diagonal. -/
theorem cross_schur {N : ℕ} (a b : Fin N → ℂ) :
    (∑ i, ∑ j, ‖a i‖*‖b j‖/|(i.val:ℝ)-(j.val:ℝ)|) ≤
      2*(∑ d ∈ range (N-1), 1/((d:ℝ)+1)) *
      Real.sqrt (∑ i, ‖a i‖^2) * Real.sqrt (∑ j, ‖b j‖^2) := by
  have h (i j : Fin N) : ‖a i‖*‖b j‖/|(i.val:ℝ)-(j.val:ℝ)| =
      (‖a i‖*‖b j‖)*side i j + (‖b j‖*‖a i‖)*side j i := by
    calc _ = (‖a i‖*‖b j‖)*(1/|(i.val:ℝ)-(j.val:ℝ)|) := by ring
         _ = _ := by rw [split_weight]; ring
  simp_rw [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin N => ‖b j‖*‖a i‖*side j i)]
  nlinarith only [upper_bound a b, upper_bound b a]

/-- The pinned harmonic-number estimate applied at N, with the last summand
discarded. For N = 1 the left hand side is the empty sum. -/
theorem harmonic_le {N : ℕ} (_hN : 1 ≤ N) :
    (∑ d ∈ range (N-1), 1/((d:ℝ)+1)) ≤ 1 + Real.log (N:ℝ) := by
  calc _ ≤ ∑ d ∈ range N, 1/((d:ℝ)+1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
          (fun _ _ _ => by positivity)
       _ = (harmonic N : ℝ) := by simp [harmonic,one_div]
       _ ≤ _ := harmonic_le_one_add_log N

end W2Schur
