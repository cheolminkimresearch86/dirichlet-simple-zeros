module

public import SelectedAnalysis.W5SelbergContract

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W3Log W3ZeroShell SelectedEnergy.Analytic
open scoped Topology BigOperators
namespace W5Selberg

/-- A dyadic-height slab of length 6T contains at most 21 C T log T total
mass. This holds for every finite subset, so it requires neither an enumeration
nor a choice of zero ordering. -/
theorem near_mass {w : ℂ → ℝ} {C T : ℝ} (hc : 0≤C) (count : UnitCount w C)
    (ht : 3≤T) (F : Finset ℂ) (hin : ∀ z∈F, |z.im|≤3*T) :
    ∑ z∈F, w z ≤ (21*C)*T*Real.log T := by
  classical
  let bin := fun z : ℂ => ⌊z.im+3*T⌋₊
  let N := ⌊6*T⌋₊
  have hT : 0<T := by linarith
  have hN : (N:ℝ)≤6*T := Nat.floor_le (by positivity)
  have hmaps : ∀ z∈F, bin z∈Finset.range (N+1) := by
    intro z hz
    rw [Finset.mem_range]
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    linarith [(abs_le.mp (hin z hz)).2]
  have hlog : Real.log (2+3*T) ≤ 3 * Real.log T := by
    have sq : 3*T ≤ T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hT.le]
    have cu : 3*T^2 ≤ T^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg T)]
    calc _ ≤ Real.log (T^3) := Real.log_le_log (by positivity) (by nlinarith)
         _ = _ := by rw [Real.log_pow]; norm_num
  have hf (k : ℕ) (hk : k∈Finset.range (N+1)) :
      ∑ z ∈ F with bin z=k, w z ≤ C*(3*Real.log T) := by
    have hk' : k≤N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have kr : (k:ℝ)≤6*T := (Nat.cast_le.mpr hk').trans hN
    have hab : |(k:ℝ)-3*T|≤3*T := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) k],by linarith⟩
    apply (count ((k:ℝ)-3*T) _ ?_).trans
    · apply mul_le_mul_of_nonneg_left _ hc
      exact (Real.log_le_log (by positivity) (add_le_add_right hab 2)).trans hlog
    · intro z hz
      obtain ⟨hzf,hzbin⟩ := Finset.mem_filter.mp hz
      have lo := Nat.floor_le (show 0≤z.im+3*T by linarith [(abs_le.mp (hin z hzf)).1])
      have hi := Nat.lt_floor_add_one (z.im+3*T)
      change (bin z:ℝ) ≤ _ at lo
      change _ < (bin z:ℝ)+1 at hi
      rw [hzbin] at lo hi
      constructor <;> linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply (Finset.sum_le_sum hf).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have n : (N:ℝ)+1≤7*T := by linarith
  have lg : 0≤Real.log T := Real.log_nonneg (by linarith)
  calc _ ≤ (7*T)*(C*(3*Real.log T)) :=
        mul_le_mul_of_nonneg_right n (by positivity)
       _ = _ := by ring

/-- For the genuine nontrivial zeros and their analytic multiplicities, no
cardinality input is needed beyond the already derived local count. -/
theorem near_weighted_bank {q J : ℕ} [NeZero q] (d : Family q J) (grh : ComponentGRH d)
    (j : Fin J) {C T x b : ℝ} (hc : 0≤C) (count : UnitCount (mass d j) C)
    (ht : 3≤T) (hx : 1<x) (hb : 1/Real.log x≤b)
    (F : Finset ℂ) (hρ : ∀ z∈F, z∈W3Actual.carrier d j)
    (hin : ∀ z∈F, |z.im|≤3*T) :
    (∫ u in (1/Real.log x)..b, ∫ t in Ioc T (2*T),
      ‖∑ z∈F, (mass d j z : ℂ) * smoothingKernel x (z-horizontal (1/2+u) t)‖) / T ≤
      (2*Real.pi*(21*C))*(Real.log T/Real.log x) := by
  classical
  let m := fun z : F => (analyticOrderAt (d.χ j).LFunction z.val).toNat
  let Z := Σ z : F, Fin (m z)
  let ρ : Z → ℂ := fun a => a.1.val
  have hm (z : F) : mass d j z.val = (m z : ℝ) := by
    obtain ⟨hh,h1,h2⟩ := hρ z z.property
    simp [mass, hh,h1,h2,m]
  have card : (Fintype.card Z : ℝ) = ∑ z∈F, mass d j z := by
    rw [show Fintype.card Z = ∑ z : F, m z by simp [Z]]
    rw [Nat.cast_sum,←Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl (fun z _ => (hm z).symm)
  have banks (u t : ℝ) : (∑ i : Z, smoothingKernel x (ρ i-horizontal (1/2+u) t)) =
      ∑ z∈F, (mass d j z : ℂ)*smoothingKernel x (z-horizontal (1/2+u) t) := by
    rw [←Finset.sum_coe_sort F]
    change (∑ i : Σ z : F, Fin (m z), _) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    simp [ρ,hm z,nsmul_eq_mul]
  have est := near_bank_budget d grh j ρ (fun i => (hρ _ i.1.property).2)
    (fun i => (hρ _ i.1.property).1) hx (show 0<T by linarith) hb
    (card.trans_le (near_mass hc count ht F hin))
  simpa only [banks] using est

end W5Selberg
