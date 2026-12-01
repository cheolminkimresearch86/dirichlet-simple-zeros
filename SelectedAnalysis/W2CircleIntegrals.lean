module

public import SelectedAnalysis.W2Circle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
open Finset
namespace W2Circle
open W2Mean

def angular (f : ℝ → ℂ) : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹ * ∫ t in (0:ℝ)..(2*Real.pi), f t

def translate (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := angular (fun t => f (z+c*osc 1 t))

/-- Independent continuous uniform phases, integrated one angle at a time. -/
def torus : List ℂ → (ℂ → ℂ) → ℂ
  | [], f => f 0
  | c::cs, f => torus cs (translate c f)

theorem translate_continuous (c : ℂ) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (translate c f) := by
  unfold translate angular
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (continuous_fst.add (continuous_const.mul ((osc_continuous 1).comp continuous_snd)))

theorem angular_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    angular (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, angular (f i) := by
  unfold angular
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).intervalIntegrable _ _), Finset.mul_sum]

theorem angular_mul (c : ℂ) (f : ℝ → ℂ) :
    angular (fun t => c*f t) = c*angular f := by
  unfold angular
  rw [intervalIntegral.integral_const_mul]
  ring

theorem torus_sum {ι : Type*} (cs : List ℂ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    torus cs (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, torus cs (f i) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have trans : translate c (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, translate c (f i) z := by
      funext z
      apply angular_sum
      intro i hi
      exact (hf i hi).comp (continuous_const.add (continuous_const.mul (osc_continuous _)))
    simp only [torus,trans]
    exact ih _ (fun i hi => translate_continuous c (hf i hi))

theorem torus_mul (cs : List ℂ) (d : ℂ) (f : ℂ → ℂ) :
    torus cs (fun z => d*f z) = d*torus cs f := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change torus cs _ = d*torus cs _
    have he : translate c (fun z => d*f z) = fun z => d*translate c f z :=
      funext (fun _ => angular_mul _ _)
    rw [he,ih]

def mono (k l : ℕ) (z : ℂ) : ℂ := z^k * (star z)^l

private lemma osc_pow (u t : ℝ) (k : ℕ) : (osc u t)^k = osc ((k:ℝ)*u) t := by
  unfold osc
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1; ring

/-- One-coordinate joint powers have exact Kronecker orthogonality. -/
theorem phase_mono (k l : ℕ) :
    angular (fun t => mono k l (osc 1 t)) = if k=l then 1 else 0 := by
  have hf : (fun t => mono k l (osc 1 t)) = osc (((k:ℤ)-(l:ℤ)):ℝ) := by
    funext t
    rw [mono,osc_star,osc_pow,osc_pow,osc_mul]
    congr 1; push_cast; ring
  rw [hf]
  have h := fourier_character ((k:ℤ)-(l:ℤ))
  simpa [angular,oscMean,sub_eq_zero] using h

private lemma translate_mono (c : ℂ) (k l : ℕ) (z : ℂ) :
    translate c (mono k l) z = ∑ r ∈ range (k+1),
      if r≤l then (c^r * (star c)^r * (k.choose r:ℂ) * (l.choose r:ℂ)) * mono (k-r) (l-r) z
      else 0 := by
  let A (r s : ℕ) := (c^r*(star c)^s*(k.choose r:ℂ)*(l.choose s:ℂ)) * mono (k-r) (l-s) z
  have term (t : ℝ) : mono k l (z+c*osc 1 t) = ∑ r ∈ range (k+1), ∑ s ∈ range (l+1),
      A r s * mono r s (osc 1 t) := by
    unfold mono
    rw [add_comm z,star_add,star_mul,add_pow,add_pow,Finset.sum_mul]
    apply sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [A,mono,mul_pow]
    ring
  have con (r s : ℕ) : Continuous (fun t => A r s * mono r s (osc 1 t)) :=
    continuous_const.mul (((osc_continuous 1).pow _).mul ((osc_continuous 1).star.pow _))
  unfold translate
  simp_rw [term]
  rw [angular_sum _ _ (fun r _ => continuous_finsetSum _ fun s _ => con r s)]
  apply sum_congr rfl
  intro r _
  rw [angular_sum _ _ (fun s _ => con r s)]
  simp_rw [angular_mul,phase_mono]
  by_cases hr : r≤l
  · rw [if_pos hr, sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_of_le hr))]
    · simp [A]
    · intro q hq hqr
      simp [Ne.symm hqr]
  · rw [if_neg hr]
    apply sum_eq_zero
    intro q hq
    have : r ≠ q := by have := mem_range.mp hq; omega
    simp [this]

private lemma mono_cont (k l : ℕ) : Continuous (mono k l) :=
  (continuous_id.pow _).mul (continuous_id.star.pow _)

private lemma torus_zero (cs : List ℂ) : torus cs (fun _ => 0) = 0 := by
  simpa only [zero_mul] using torus_mul cs 0 (fun _ : ℂ => 1)

theorem mixed_step (c : ℂ) (cs : List ℂ) (k l : ℕ) :
    torus (c::cs) (mono k l) = ∑ r ∈ range (k+1),
      if r≤l then (c^r * (star c)^r * (k.choose r:ℂ) * (l.choose r:ℂ)) *
          torus cs (mono (k-r) (l-r)) else 0 := by
  change torus cs (translate c (mono k l)) = _
  rw [show translate c (mono k l) = _ from funext (translate_mono c k l)]
  rw [torus_sum]
  · apply sum_congr rfl
    intro r _
    by_cases h : r≤l
    · simp only [if_pos h,torus_mul]
    · simp only [if_neg h,torus_zero]
  · intro r _
    dsimp
    split_ifs
    · exact continuous_const.mul (mono_cont _ _)
    · exact continuous_const

theorem unbalanced_zero (cs : List ℂ) (k l : ℕ) (h : k≠l) :
    torus cs (mono k l) = 0 := by
  induction cs generalizing k l with
  | nil =>
    unfold torus mono
    by_cases hk : k=0
    · subst k; simp [Ne.symm h]
    · simp [hk]
  | cons c cs ih =>
    rw [mixed_step]
    apply sum_eq_zero
    intro r hr
    by_cases hl : r≤l
    · have hk := Nat.le_of_lt_succ (mem_range.mp hr)
      rw [if_pos hl,ih _ _ (by omega),mul_zero]
    · rw [if_neg hl]

def weights (cs : List ℂ) : List ℝ≥0 := cs.map (fun c => ‖c‖₊ ^ 2)

/-- Exact complex balanced moment on a finite product of independent angular measures. -/
theorem modulus_moment (cs : List ℂ) (k : ℕ) :
    torus cs (mono k k) = ((k.factorial:ℝ) * balanced (weights cs) k : ℝ) := by
  induction cs generalizing k with
  | nil =>
    cases k <;> simp [torus,mono,balanced,weights]
  | cons c cs ih =>
    rw [mixed_step]
    change _ = (((k.factorial:ℝ) * (∑ r ∈ range (k+1), (‖c‖₊ ^ 2 : ℝ≥0).val ^r *
      balanced (weights cs) (k-r) * (k.choose r:ℝ)/(r.factorial:ℝ)):ℝ):ℂ)
    rw [Finset.mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro r hr
    have hrk := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [if_pos hrk,ih,←mul_pow,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have fac : (k.choose r:ℂ)*(r.factorial:ℂ)*((k-r).factorial:ℂ) = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
    have hnorm : ((‖c‖₊ ^ 2 : ℝ≥0).val : ℝ) = ‖c‖^2 := by rfl
    rw [hnorm]
    push_cast
    change _ = (k.factorial:ℂ) * (((‖c‖:ℂ)^2)^r * (balanced (weights cs) (k-r):ℂ) *
      (k.choose r:ℂ)/(r.factorial:ℂ))
    rw [←fac]
    field_simp [show (r.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos r).ne']
    all_goals ring

/-- Exact real even moment of the complex sum projected onto the real axis. -/
theorem real_even_moment (cs : List ℂ) (k : ℕ) :
    torus cs (fun z => ((z.re:ℂ)^(2*k))) =
      (((2*k).choose k : ℂ) / 2^(2*k)) * ((k.factorial:ℝ) * balanced (weights cs) k : ℝ) := by
  have expand (n : ℕ) (z : ℂ) :
      (z.re:ℂ)^n = ∑ r ∈ range (n+1), ((n.choose r:ℂ)/2^n)*mono r (n-r) z := by
    rw [Complex.re_eq_add_conj,div_pow,add_pow,Finset.sum_div]
    apply sum_congr rfl
    intro r _
    unfold mono
    rw [Complex.star_def]
    ring
  rw [show (fun z : ℂ => (z.re:ℂ)^(2*k)) = _ from funext (expand (2*k)),torus_sum]
  · simp_rw [torus_mul]
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · rw [show 2*k-k=k by omega,modulus_moment]
    · intro r hr hn
      rw [unbalanced_zero _ _ _ (by have := mem_range.mp hr; omega),mul_zero]
  · intro r _
    exact continuous_const.mul (mono_cont _ _)

theorem real_odd_moment (cs : List ℂ) (k : ℕ) :
    torus cs (fun z => ((z.re:ℂ)^(2*k+1))) = 0 := by
  let n := 2*k+1
  have expand (z : ℂ) :
      (z.re:ℂ)^n = ∑ r ∈ range (n+1), ((n.choose r:ℂ)/2^n)*mono r (n-r) z := by
    rw [Complex.re_eq_add_conj,div_pow,add_pow,Finset.sum_div]
    apply sum_congr rfl
    intro r _
    unfold mono; rw [Complex.star_def]; ring
  change torus cs (fun z => (z.re:ℂ)^n) = 0
  rw [show (fun z : ℂ => (z.re:ℂ)^n) = _ from funext expand,torus_sum]
  · simp_rw [torus_mul]
    apply sum_eq_zero
    intro r hr
    rw [unbalanced_zero _ _ _ (by dsimp [n] at *; have := mem_range.mp hr; omega),mul_zero]
  · intro r _
    exact continuous_const.mul (mono_cont _ _)

end W2Circle
