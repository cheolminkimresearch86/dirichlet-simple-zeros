module

public import SelectedAnalysis.W2MomentsSquare
public import SelectedAnalysis.W2Variance

@[expose] public section

noncomputable section
open scoped Topology
open Filter W2Mean
namespace W2Moments

/-- Full normalized time average in the v=c_T*t coordinate. -/
def heightAvg (T : ℝ) (f : ℝ → ℂ) := avg (W2Coeff.cT T*T) (W2Coeff.cT T*T) f

def heightD {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T v : ℝ) :=
  Dpoly (K 0) (longCoeff χ K a T) (v/W2Coeff.cT T)

/-- A3 for the constant test monomial. No covariance, PNT in progressions,
or zero-statistic assumption occurs in this proof. -/
theorem A3_one_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ}
    (ha : a < 1) (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => heightAvg T (heightD χ K a T)) atTop (𝓝 (K 0 : ℂ)) := by
  apply (A3_one χ ha hc).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (avg_rescale _ _ _ (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne' _).symm

/-- A2 for the constant test monomial. The prime variance enters through
the proved ordinary-Mertens/partial-summation theorem. -/
theorem A2_one_normalized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℝ → ℝ) (hk : ContDiff ℝ 1 K) (hc : HasCompactSupport K) {a : ℝ}
    (ha0 : 0 < a) (ha : a < 1) :
    Tendsto (fun T => heightAvg T (fun v => heightD χ K a T v ^ 2)) atTop
      (𝓝 ((K 0 : ℂ)^2 + 2*((∫ u in (0:ℝ)..a, u*K u^2 : ℝ):ℂ))) := by
  have hm := A2_one_remainder χ ha0.le ha hk.continuous.continuousOn
  have hv : Tendsto (fun T : ℝ => (longVariance χ K a T:ℂ)) atTop
      (𝓝 ((∫ u in (0:ℝ)..a, u*K u^2 : ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (W2Variance.long_variance χ K hk hc ha0)
  have r := hm.add ((tendsto_const_nhds (x:=(K 0:ℂ)^2)).add (hv.const_mul 2))
  simp only [zero_add] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  simp only [sub_add_cancel]
  exact (avg_rescale _ _ _ (div_pos (Real.log_pos hT) (mul_pos (by norm_num) Real.pi_pos)).ne' _).symm

end W2Moments
