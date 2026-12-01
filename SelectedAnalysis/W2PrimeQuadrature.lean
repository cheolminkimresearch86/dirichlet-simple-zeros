module

public import SelectedAnalysis.W2Mertens
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace SelectedEnergy.Mertens
open Finset Filter MeasureTheory Topology

def weighted (g : ℝ → ℝ) (L : ℝ) (n : ℕ) :=
  ∑ p ∈ range (n+1), coeff p / L * g (Real.log p / L)

private def node (L : ℝ) (n : ℕ) := Real.log n / L
private def gap (L : ℝ) (n : ℕ) := primeSum n / L - node L n
private def remn (g : ℝ → ℝ) (L : ℝ) (n : ℕ) :=
  weighted g L n - (∫ u in (0:ℝ)..node L n, g u) - g (node L n) * gap L n

private theorem remn_bound (g : ℝ → ℝ) {M : NNReal} (hg : LipschitzWith M g)
    {C L : ℝ} (hC : ∀ n : ℕ, 1≤n → |primeSum n - Real.log n| ≤ C) (hL : 0<L)
    (n : ℕ) (hn : 1≤n) :
    |remn g L n| ≤ ((M:ℝ)*(1+C)/L) * node L n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [remn,weighted,primeSum,coeff,primeLog,node,gap, Finset.sum_range_succ]
  | succ n hn ih =>
    let x := node L n
    let y := node L (n+1)
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have np1 : 0 < ((n+1:ℕ):ℝ) := by positivity
    have xy : x ≤ y := div_le_div_of_nonneg_right (Real.log_le_log np (by exact_mod_cast n.le_succ)) hL.le
    have st : y-x ≤ 1/L := by
      change Real.log (n+1:ℕ)/L - Real.log n/L ≤ 1/L
      rw [← sub_div,div_le_div_iff_of_pos_right hL, ← Real.log_div np1.ne' np.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos np1 np)
      refine h.trans ?_
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ np).mpr
      push_cast
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have bound : |gap L n| ≤ C/L := by
      simpa only [gap,node,← sub_div,abs_div,abs_of_pos hL] using
        div_le_div_of_nonneg_right (hC n hn) hL.le
    have lip : |g y - g x| ≤ M*(y-x) := by
      simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr xy)] using hg.dist_le_mul y x
    have qi : |∫ u in x..y, (g y - g u)| ≤ (M*(y-x))*(y-x) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y)
        (f:=fun u=>g y-g u) (C:=M*(y-x)) (fun u hu => by
          rw [Set.uIoc_of_le xy] at hu
          calc ‖g y - g u‖ ≤ (M:ℝ) * (y-u) := by
                 simpa [Real.dist_eq,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)] using hg.dist_le_mul y u
               _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hu.1]) M.coe_nonneg)
      simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr xy)] using h
    have qid : (∫ u in x..y, (g y - g u)) = g y * (y-x) - ∫ u in x..y,g u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.continuous.intervalIntegrable _ _)]
      simp [mul_comm]
    have addI := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.intervalIntegrable x y)
    have incr : remn g L (n+1) = remn g L n + (∫ u in x..y, g y-g u) -
        (g y-g x)*gap L n := by
      have sw : weighted g L (n+1) = weighted g L n + coeff (n+1)/L*g y := by simp only [weighted, sum_range_succ, y,node]
      have sa : primeSum (n+1) = primeSum n + coeff (n+1) := by simp only [primeSum,sum_range_succ]
      rw [qid]; unfold remn
      change weighted g L (n+1) - (∫ u in (0:ℝ)..y,g u) - g y * (primeSum (n+1)/L-y) =
        weighted g L n - (∫ u in (0:ℝ)..x,g u) - g x * (primeSum n/L-x) + _ - _ * (primeSum n/L-x)
      rw [sw,sa,←addI]
      ring
    have drain := abs_sub_le (remn g L n + (∫ u in x..y,g y-g u)) 0 ((g y-g x)*gap L n)
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at drain
    have abs1 := abs_add_le (remn g L n) (∫ u in x..y,g y-g u)
    have bprod := mul_le_mul lip bound (abs_nonneg _) (mul_nonneg M.coe_nonneg (sub_nonneg.mpr xy))
    have bquad := mul_le_mul_of_nonneg_left st (mul_nonneg M.coe_nonneg (sub_nonneg.mpr xy))
    rw [incr]
    change _ ≤ (↑M*(1+C)/L)*y
    change |remn g L n| ≤ (↑M*(1+C)/L)*x at ih
    calc _ ≤ |remn g L n| + |∫ u in x..y, g y-g u| + |g y-g x| * |gap L n| := by linarith
         _ ≤ _ := by
           simp only [div_eq_mul_inv] at *
           linarith only [ih, qi, bprod, bquad]

theorem weighted_limit {ι : Type*} {l : Filter ι} {L : ι → ℝ} {N : ι → ℕ} {a : ℝ}
    (g : ℝ → ℝ) {M : NNReal} (hg : LipschitzWith M g)
    (hL : Tendsto L l atTop) (hn : ∀ᶠ t in l, 1 ≤ N t)
    (hx : Tendsto (fun t => Real.log (N t : ℝ) / L t) l (𝓝 a)) :
    Tendsto (fun t => weighted g (L t) (N t)) l (𝓝 (∫ u in (0:ℝ)..a,g u)) := by
  obtain ⟨C,hC,hM⟩ := prime_mertens
  have hinv := tendsto_inv_atTop_zero.comp hL
  have hpos := hL.eventually_gt_atTop 0
  have hx' : Tendsto (fun t => node (L t) (N t)) l (𝓝 a) := hx
  have hgap : Tendsto (fun t => gap (L t) (N t)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun t => C / L t) ?_ ?_
    · filter_upwards [hn,hpos] with t h1 h2
      change |primeSum (N t) / L t - Real.log (N t : ℝ)/L t| ≤ C / L t
      rw [← sub_div,abs_div,abs_of_pos h2]
      exact div_le_div_of_nonneg_right (hM _ h1) h2.le
    · simpa [div_eq_mul_inv] using hinv.const_mul C
  have hr : Tendsto (fun t => remn g (L t) (N t)) l (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun t => (↑M*(1+C)/L t)*node (L t) (N t)) ?_ ?_
    · filter_upwards [hn,hpos] with t h1 h2
      exact remn_bound g hg hM h2 _ h1
    · simpa [div_eq_mul_inv] using (hinv.const_mul ((M:ℝ)*(1+C))).mul hx'
  have hi := ((hg.continuous.integral_hasStrictDerivAt 0 a).hasDerivAt.continuousAt.tendsto).comp hx'
  have hv := (hg.continuous.continuousAt.tendsto.comp hx').mul hgap
  have h := (hr.add hi).add hv
  convert h using 1
  · funext t; dsimp [remn]; ring
  · simp
end SelectedEnergy.Mertens
