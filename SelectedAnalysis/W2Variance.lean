module

public import SelectedAnalysis.W2Scales
public import SelectedAnalysis.W2PrimeQuadrature
public import SelectedAnalysis.W2Coefficients
public import SelectedAnalysis.W2Mertens
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section
namespace W2Variance
open Filter Finset Real Topology SelectedEnergy.Mertens

def weight (Khat : ℝ → ℝ) (u : ℝ) : ℝ := u * Khat u ^ 2

theorem weight_lipschitz {K : ℝ → ℝ} (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) :
    ∃ M, LipschitzWith M (weight K) := by
  have hs : HasCompactSupport (weight K) := by
    change HasCompactSupport (fun u : ℝ => u * K u ^ 2)
    simpa [sq, Pi.mul_def] using
      (HasCompactSupport.mul_left (f := id) (HasCompactSupport.mul_right (f' := K) hc))
  exact ContDiff.lipschitzWith_of_hasCompactSupport hs (contDiff_id.mul (hk.pow 2)) (by norm_num)

theorem above_conductor {q p : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (hqp : q<p) : ‖χ (p:ZMod q)‖ = 1 := by
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr
    (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hqp) (Nat.le_of_dvd (NeZero.pos _) h)))
  exact χ.unit_norm_eq_one hu.unit

theorem long_mass_at {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ)
    (T z : ℝ) (hq : (q:ℝ)≤z) (hz : 0≤z) (p : ℕ) :
    ‖W2Coeff.longAt χ K T z p‖ ^ 2 =
      if ⌊z⌋₊ < p then coeff p / log T * weight K (log p / log T) else 0 := by
  rw [W2Coeff.longAt_sq]
  by_cases h : z < (p : ℝ)
  · rw [if_pos ((Nat.floor_lt hz).mpr h)]
    by_cases hpr : p.Prime
    · rw [if_pos ⟨hpr,h⟩, above_conductor χ hpr (by exact_mod_cast hq.trans_lt h)]
      simp [coeff,primeLog,hpr,weight]
      ring
    · simp [hpr,coeff,primeLog]
  · simp [h,not_lt.mpr (Nat.le_floor (le_of_not_gt h))]

private theorem sum_above (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ p ∈ range (n+1), if m < p then f p else 0) =
      (∑ p ∈ range (n+1), f p) - ∑ p ∈ range (m+1), f p := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [sub_self]
    apply Finset.sum_eq_zero
    intro p hp
    exact if_neg (by have := mem_range.mp hp; omega)
  | succ n h ih =>
    rw [sum_range_succ,sum_range_succ (f:=f),ih,if_pos (by omega)]
    ring

theorem long_mass (χ : DirichletCharacter ℂ q) [NeZero q] (K : ℝ → ℝ)
    (T z : ℝ) (N : ℕ) (hq : (q:ℝ)≤z) (hz : 0≤z) (hc : ⌊z⌋₊ ≤ N) :
    (∑ i, ‖W2Coeff.longVec χ K T z N i‖^2) =
      (∑ p ∈ range (N+1), coeff p / log T * weight K (log p / log T)) -
      ∑ p ∈ range (⌊z⌋₊+1), coeff p / log T * weight K (log p / log T) := by
  unfold W2Coeff.longVec
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖W2Coeff.longAt χ K T z (i+1)‖^2) N]
  rw [← sum_above _ hc, Finset.sum_range_succ']
  simp_rw [long_mass_at χ K T z hq hz]
  simp

end W2Variance

namespace W2Variance
open Filter Finset Real Topology SelectedEnergy.Mertens
/-- For the genuine V3 long prime vector the diagonal mass has its precise
Fourier cost, including both moving cutoffs and all conductor factors. -/
theorem long_variance {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q] (K : ℝ → ℝ)
    (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ} (ha : 0<a) :
    Tendsto (fun T : ℝ => ∑ i, ‖W2Coeff.longVec χ K T (W2Scales.Z T) ⌊T^a⌋₊ i‖ ^ 2)
       atTop (𝓝 (∫ u in (0:ℝ)..a, u * K u ^ 2)) := by
  obtain ⟨M,hM⟩ := weight_lipschitz hk hc
  have high := weighted_limit (weight K) hM Real.tendsto_log_atTop
    ((tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ha)).eventually_ge_atTop 1)
    (W2Scales.high_log_ratio ha)
  have low := weighted_limit (weight K) hM Real.tendsto_log_atTop
    ((tendsto_nat_floor_atTop.comp W2Scales.Z_atTop).eventually_ge_atTop 1)
    W2Scales.low_log_ratio
  have eqcut : ∀ᶠ T : ℝ in atTop, W2Scales.Z T ≤ T^a := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : 0<(1/16:ℝ))).comp W2Scales.W_atTop
    filter_upwards [eventually_ge_atTop (1:ℝ),h.eventually_lt_const ha] with T ht he
    exact Real.rpow_le_rpow_of_exponent_le ht he.le
  have diff := high.sub low
  simp only [intervalIntegral.integral_same,sub_zero] at diff
  apply diff.congr'
  filter_upwards [eqcut,W2Scales.Z_atTop.eventually_ge_atTop (q:ℝ)] with T hT hq
  exact (long_mass χ K T _ _ hq ((Nat.cast_nonneg q).trans hq) (Nat.floor_mono hT)).symm
end W2Variance
