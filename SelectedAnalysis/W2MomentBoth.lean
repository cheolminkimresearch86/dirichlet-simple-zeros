module

public import SelectedAnalysis.AvgSix436
public import SelectedAnalysis.W2MomentAllOpposite
public import SelectedAnalysis.W2MomentsMainTerm

public section

set_option maxHeartbeats 800000
noncomputable section
namespace W2Moments
open W2Mean Filter
open scoped BigOperators Topology

private theorem full_identity {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ q) (K : ℝ → ℝ) (a T : ℝ) :
    let U := Umon χs T
    let b := B χ K a T
    let d : ℂ := K 0
    let V : ℂ := longVariance χ K a T
    avg T T (fun t => U t * Dpoly (K 0) (longCoeff χ K a T) t^2) -
      avg T T U * (d^2+2*V) =
      -(2*d)*avg T T (fun t => U t*b t) - (2*d)*star (avg T T (fun t => U t*b t)) +
      avg T T (fun t => U t*b t^2) + star (avg T T (fun t => U t*b t^2)) +
      2*(avg T T (fun t => U t*(b t * star (b t))) - avg T T U * V) := by
  dsimp only
  let U := Umon χs T
  let b := B χ K a T
  let d : ℂ := K 0
  have hU := Umon_cont χs T
  have hB : Continuous b := dp_cont _
  have h1 : Continuous (fun t => U t * b t) := hU.mul hB
  have h2 : Continuous (fun t => U t * b t^2) := hU.mul (hB.pow 2)
  have h3 : Continuous (fun t => U t * (b t*star (b t))) := hU.mul (hB.mul hB.star)
  have h (t : ℝ) : U t * Dpoly (K 0) (longCoeff χ K a T) t ^ 2 =
      (d^2)*U t - (2*d)*(U t*b t) - (2*d)*star (U t*b t) +
      U t*b t^2 + star (U t*b t^2) + 2*(U t*(b t*star (b t))) := by
    simp only [U,star_mul,star_pow,star_Umon,Dpoly,b,B,d]
    ring
  change avg T T (fun t => U t * _) - _ = _
  simp_rw [h]
  rw [avg_six T d U (fun t => U t*b t) (fun t => U t*b t^2) (fun t => U t*(b t*star (b t))) hU h1 h2 h3]
  dsimp [U,b,d]; ring

/-- Complete decorrelation of the square weight for any fixed mixed real
short monomial. No conclusion on unweighted Gaussian moments is assumed. -/
theorem A2_monomial_remainder {q r : ℕ} (χs : Fin r → DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ q) {K : ℝ → ℝ} {a : ℝ} (ha0 : 0≤a) (ha : a<1)
    (hc : ContinuousOn K (Set.Icc 0 1)) :
    Tendsto (fun T => avg T T (fun t => Umon χs T t * Dpoly (K 0) (longCoeff χ K a T) t^2) -
      avg T T (Umon χs T) * ((K 0:ℂ)^2+2*(longVariance χ K a T:ℂ))) atTop (𝓝 0) := by
  have h1 := mixed_vanish χs χ ha hc 1 (Or.inl rfl)
  have h2 := mixed_vanish χs χ ha hc 2 (Or.inr rfl)
  have h3 := opposite_monomial_remainder χs χ ha0 ha hc
  simp only [pow_one] at h1
  simp_rw [full_identity χs χ K a]
  simpa using (((((h1.const_mul (-(2*(K 0:ℂ)))).sub (h1.star.const_mul (2*(K 0:ℂ)))).add h2).add h2.star).add
    (h3.const_mul 2))

end W2Moments
