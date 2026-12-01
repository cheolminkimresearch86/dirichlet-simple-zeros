module

public import SelectedAnalysis.W2Calls
public import SelectedAnalysis.W2Scales
public import SelectedAnalysis.W2A6
public import SelectedAnalysis.W2ProductMean

@[expose] public section

/-! The two prime factors in a square can coincide. Each product has at most
two ordered prime factorizations. No disjointness of prime supports is used. -/
open scoped BigOperators
open Finset
noncomputable section
namespace W2Fourth
open W2Mean W2Calls W2Coeff W2ProductMean

def pairs (s : Finset ℕ) (n : ℕ) :=
  (s ×ˢ s).filter (fun v => v.1 * v.2 = n)

def squareVec (s : Finset ℕ) (f : ℕ → ℂ) (M : ℕ) (i : Fin M) : ℂ :=
  ∑ v ∈ pairs s (i.val+1), f v.1 * f v.2

theorem fiber_card_le_two (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (pairs s n).card ≤ 2 := by
  obtain he | ⟨⟨a,b⟩,hab⟩ := (pairs s n).eq_empty_or_nonempty
  · simp [he]
  have dp := mem_filter.mp hab
  have ha := hs a (mem_product.mp dp.1).1
  have hb := hs b (mem_product.mp dp.1).2
  refine (card_le_card (t := {(a,b),(b,a)}) ?_).trans card_le_two
  rintro ⟨u,v⟩ huv
  have dq := mem_filter.mp huv
  have hu := hs u (mem_product.mp dq.1).1
  have heq : u*v = a*b := dq.2.trans dp.2.symm
  have hd : u ∣ a*b := heq ▸ dvd_mul_right u v
  rcases hu.dvd_mul.mp hd with h | h
  · have h' := (ha.eq_one_or_self_of_dvd u h).resolve_left hu.ne_one
    subst u
    have := Nat.mul_left_cancel ha.pos heq
    simp [this]
  · have h' := (hb.eq_one_or_self_of_dvd u h).resolve_left hu.ne_one
    subst u
    rw [mul_comm a b] at heq
    have := Nat.mul_left_cancel hb.pos heq
    simp [this]

private theorem gather {G : Type*} [AddCommMonoid G] (s : Finset ℕ) (M : ℕ)
    (g : ℕ × ℕ → G) (h : ∀ v ∈ s ×ˢ s, 0<v.1*v.2 ∧ v.1*v.2≤M) :
    (∑ i : Fin M, ∑ v ∈ pairs s (i.val+1), g v) = ∑ v ∈ s ×ˢ s, g v := by
  simp_rw [pairs,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro v hv
  let i : Fin M := ⟨v.1*v.2-1,by have := h v hv; omega⟩
  have ei : i.val+1 = v.1*v.2 := by dsimp [i]; have := h v hv; omega
  rw [sum_eq_single i]
  · simp [ei]
  · intro j _ ne
    exact if_neg fun he => ne (Fin.ext (by omega))
  · simp

private theorem support_range (s : Finset ℕ) (N : ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hlen : ∀ p ∈ s, p ≤ N) : ∀ v ∈ s ×ˢ s, 0 < v.1*v.2 ∧ v.1*v.2 ≤ N^2 := by
  intro v hv
  have hm := mem_product.mp hv
  exact ⟨Nat.mul_pos (hp _ hm.1).pos (hp _ hm.2).pos,
    (sq N) ▸ Nat.mul_le_mul (hlen _ hm.1) (hlen _ hm.2)⟩

theorem square_coeff_l2 (s : Finset ℕ) (f : ℕ → ℂ) (N : ℕ)
    (hp : ∀ p ∈ s, p.Prime) (hlen : ∀ p ∈ s, p ≤ N) :
    ∑ i, ‖squareVec s f (N^2) i‖^2 ≤ 2*(∑ n ∈ s, ‖f n‖^2)^2 := by
  have one (i : Fin (N^2)) :
      ‖squareVec s f (N^2) i‖^2 ≤ 2*∑ v ∈ pairs s (i.val+1), ‖f v.1*f v.2‖^2 := by
    let P := pairs s (i.val+1)
    let a := fun v : ℕ × ℕ => f v.1 * f v.2
    change ‖∑ v ∈ P, a v‖^2 ≤ 2*∑ v ∈ P, ‖a v‖^2
    calc
      _ ≤ (∑ v ∈ P, ‖a v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (P.card:ℝ)*∑ v ∈ P, ‖a v‖^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun v => ‖a v‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_card_le_two s hp (i.val+1))
        (sum_nonneg fun _ _ => sq_nonneg _)
  apply (sum_le_sum (fun i _ => one i)).trans_eq
  rw [←Finset.mul_sum,gather s (N^2) _ (support_range s N hp hlen), Finset.sum_product, sq, Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  simp only [norm_mul,mul_pow]

theorem square_eval (s : Finset ℕ) (f : ℕ → ℂ) (N : ℕ) (t : ℝ)
    (hp : ∀ p ∈ s, p.Prime) (hlen : ∀ p ∈ s, p ≤ N) :
    dp (squareVec s f (N^2)) t = (sparse s f t)^2 := by
  calc
    _ = ∑ i : Fin (N^2), ∑ v ∈ pairs s (i.val+1),
        (f v.1*f v.2)* osc (-Real.log (v.1*v.2:ℕ)) t := by
      unfold dp squareVec
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro v hv
      have he : v.1*v.2 = i.val+1 := (mem_filter.mp hv).2
      simp [he, freq]
    _ = _ := by
      rw [gather s (N^2) _ (support_range s N hp hlen),Finset.sum_product]
      unfold sparse
      rw [sq,Finset.sum_mul]
      apply sum_congr rfl
      intro p h
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (hp p h).ne_zero)
        (by exact_mod_cast (hp z hz).ne_zero),neg_add, ←osc_mul]
      ring

theorem fourth_mean (s : Finset ℕ) (f : ℕ → ℂ) (N : ℕ) (S H : ℝ)
    (hN : 0<N) (hH : 0<H) (hp : ∀ p ∈ s, p.Prime) (hlen : ∀ p ∈ s, p ≤ N) :
    H⁻¹ * (∫ t in S..S+H, ‖sparse s f t‖^4) ≤
      (1 + loss (N^2) H) * (2*(∑ p ∈ s, ‖f p‖^2)^2) := by
  have hloss : 0 ≤ loss (N^2) H := by
    unfold loss
    have := Real.log_nonneg (show (1:ℝ) ≤ (N^2:ℕ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hN.ne'))
    positivity
  have b := relative_square (squareVec s f (N^2)) S H (pow_pos hN _) hH
  have eq : meanSquare (squareVec s f (N^2)) S H = H⁻¹ * (∫ t in S..S+H, ‖sparse s f t‖^4) := by
    unfold meanSquare
    simp only [square_eval s f N _ hp hlen, norm_pow, ←pow_mul]
  rw [←eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (square_coeff_l2 s f N hp hlen) (by linarith))
  linarith [(le_abs_self _).trans b]

def primeSet (N : ℕ) := (range (N+1)).filter Nat.Prime

/-- Actual positive short-bandwidth envelope prime polynomial on the extended
physical window. Its coefficients use cutoff T^(1/4), while H=T+2. -/
theorem envelope_prime_fourth {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (T : ℝ)
    (ht : 1<T) :
    let n := ⌊T^(1/4:ℝ)⌋₊
    let s := primeSet n
    let b := longAt χ (fourierWeight K) T 0
    (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1), ‖sparse s b t‖^4) ≤
      (1 + loss (n^2) (T+2)) * (2*(∑ p ∈ s, ‖b p‖^2)^2) := by
  dsimp only
  have hn : 0 < ⌊T ^ (1/4:ℝ)⌋₊ := Nat.floor_pos.mpr (Real.one_le_rpow ht.le (by norm_num))
  have hh := fourth_mean (primeSet ⌊T^(1/4:ℝ)⌋₊)
    (longAt χ (fourierWeight K) T 0) _ (T-1) (T+2) hn (by linarith)
    (fun n h => (mem_filter.mp h).2) (fun n h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))
  rwa [show T-1+(T+2)=2*T+1 by ring] at hh

open SelectedEnergy.Mertens Filter Topology MeasureTheory

/-- Uniform bound for the real part of the actual Fourier transform in the
V3 convention. V3's kernels are Schwartz, so the norm integrals are finite. -/
theorem fourier_bound (K : ℝ → ℝ) (u : ℝ) :
    |fourierWeight K u| ≤ ∫ t : ℝ, |K t| := by
  unfold fourierWeight
  apply (Complex.abs_re_le_norm _).trans
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp [norm_smul,Complex.norm_exp]

theorem prime_diag_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    {T : ℝ} (N : ℕ) (ht : 1<T) (hn : (N:ℝ) ≤ T) :
    ∑ p ∈ primeSet N, ‖longAt χ (fourierWeight K) T 0 p‖^2 ≤
      ((∫ t : ℝ, |K t|)^2 / Real.log T) * primeSum N := by
  let M : ℝ := ∫ t : ℝ, |K t|
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have htlog := Real.log_pos ht
  have e : (∑ p ∈ primeSet N, coeff p) = primeSum N := by
    unfold primeSet primeSum
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [h,coeff,primeLog]
  rw [←e,mul_sum]
  apply sum_le_sum
  intro p hp
  have h := mem_filter.mp hp
  have hpr : p.Prime := h.2
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hpr.one_le
  have hg := Real.log_nonneg h1
  have hl := Real.log_le_log h0 ((show (p:ℝ) ≤ N by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h.1)).trans hn)
  have hχ : ‖χ p‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one (p:ZMod q)) 2
  have hk : fourierWeight K (Real.log p/Real.log T)^2 ≤ M^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fourier_bound K _) 2
  rw [longAt_sq,if_pos ⟨hpr,h0⟩]
  simp only [coeff,primeLog,if_pos hpr]
  change _ ≤ M^2 / _ * (_ / _)
  have hb := mul_le_mul (mul_le_mul_of_nonneg_right hl hg) hχ (sq_nonneg _) (mul_nonneg htlog.le hg)
  have hc := mul_le_mul hb hk (sq_nonneg _) (by positivity : 0 ≤ Real.log T * Real.log p * 1)
  apply (div_le_iff₀ (mul_pos h0 (sq_pos_of_pos htlog))).2
  calc _ ≤ Real.log T * Real.log p * 1 * M^2 := by simpa only [sq] using hc
       _ = _ := by field_simp <;> ring

/-- The short-bandwidth prime polynomial has bounded fourth moment on the
enlarged interval, without assuming a prime-polynomial fourth moment. -/
theorem envelope_fourth_bounded {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop,
      (T+2)⁻¹ * (∫ t in (T-1)..(2*T+1),
        ‖sparse (primeSet ⌊T^(1/4:ℝ)⌋₊) (longAt χ (fourierWeight K) T 0) t‖^4) ≤
        16 * (∫ t : ℝ, |K t|)^4 := by
  let n := fun T : ℝ => ⌊T^(1/4:ℝ)⌋₊
  have hb : ∀ᶠ T : ℝ in atTop, ((n T ^ 2 : ℕ):ℝ) ≤ T^(1/2:ℝ) * W2Scales.X T^(2*0) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    simp only [Nat.cast_pow, Nat.mul_zero, pow_zero, mul_one]
    have h := Nat.floor_le (Real.rpow_nonneg (by linarith : 0≤T) (1/4))
    calc _ ≤ (T^(1/4:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
         _ = _ := by rw [←Real.rpow_mul_natCast (by linarith : 0≤T)]; norm_num
  have hz := W2Scales.length_loss (a:=(1/2:ℝ)) (by norm_num) 0 (fun T => n T ^2) hb
  obtain ⟨C,_,hC⟩ := prime_mertens
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop C,
    hz.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with T ht hC' hsmall
  set N := n T
  have hn : 0<N := Nat.floor_pos.mpr (Real.one_le_rpow ht.le (by norm_num))
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hnt : (N:ℝ) ≤ T := (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    ((Real.rpow_le_rpow_of_exponent_le ht.le (by norm_num : (1/4:ℝ)≤1)).trans (Real.rpow_one _).le)
  have htlog := Real.log_pos ht
  have hnlog := Real.log_nonneg (show (1:ℝ)≤(N^2:ℕ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hn.ne'))
  have loss_le : loss (N^2) (T+2) ≤ 1 := by
    change ((N^2:ℕ):ℝ) * (1+Real.log (N^2:ℕ)) / T < 1/4 at hsmall
    have ht0 : 0<T := by linarith
    rw [div_lt_iff₀ ht0] at hsmall
    unfold loss
    rw [div_mul_eq_mul_div,div_le_one (by linarith : 0<T+2)]
    linarith
  let M : ℝ := ∫ t : ℝ, |K t|
  have hc : primeSum N ≤ 2*Real.log T := by
    have := (le_abs_self _).trans (hC N hn)
    linarith [Real.log_le_log hN0 hnt]
  have hdiag : (∑ p ∈ primeSet N, ‖longAt χ (fourierWeight K) T 0 p‖^2) ≤ 2*M^2 := by
    calc _ ≤ (M^2 / Real.log T) * primeSum N := prime_diag_bound χ K N ht hnt
         _ ≤ (M^2 / Real.log T) * (2*Real.log T) := mul_le_mul_of_nonneg_left hc (by positivity)
         _ = _ := by field_simp <;> ring
  apply (envelope_prime_fourth χ K T ht).trans
  calc _ ≤ 2 * (2 * (2 * M^2)^2) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hdiag 2) (by norm_num))
            (by positivity) (by norm_num)
       _ = _ := by ring

end W2Fourth
