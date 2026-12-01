module

public import SelectedAnalysis.W2HaarJoint
public import SelectedAnalysis.W2RealTime
public import SelectedAnalysis.W2GaussianProjection
public import SelectedAnalysis.W2GaussianMoments

public section

noncomputable section
open Finset Filter Topology MeasureTheory UnitAddTorus
open scoped Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance shortGaussProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance W2ShortGaussianProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance W2ShortGaussianCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩

namespace SelectedEnergy.Covariance
open W2Polarization W2GaussianProjection

theorem gaussian_projection_explicit {J : ℕ} (u : Fin J → ℝ) (r : ℕ) :
    (∫ x, (projection u x)^r ∂std J) = projectionMoment r (∑ j, u j^2) := by
  rw [projection_moment]
  rcases Nat.even_or_odd r with he|ho
  · obtain ⟨k,hk⟩ := he
    have e : r = 2*k := by omega
    rw [e,W2GaussianMoments.even_moment]
    have hh : Even (2*k) := ⟨k,by omega⟩
    simp only [projectionMoment,if_pos hh,show 2*k/2=k by omega,variance]
    change _ * _ * (2*∑ j, u j^2)^k = _
    ring
  · obtain ⟨k,hk⟩ := ho
    have e : r = 2*k+1 := by omega
    rw [e,W2GaussianMoments.odd_moment]
    have hh : ¬Even (2*k+1) := by rintro ⟨l,hl⟩; omega
    simp only [projectionMoment,if_neg hh]

theorem gaussian_joint_explicit {J r : ℕ} (j : Fin r → Fin J) :
    (∫ x : Fin J → ℝ, ∏ i, x (j i) ∂std J) = jointMoment j := by
  have h := integral_product (std J) j (fun x => x) (fun u => projection_integrable u r)
  simpa only [jointMoment,gaussian_projection_explicit] using h

theorem haar_joint_gaussian {q J r : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (j : Fin r → Fin J) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), ∏ i, model (col (χ (j i)) T) x)
       atTop (𝓝 (∫ x : Fin J → ℝ, ∏ i, x (j i) ∂std J)) := by
  rw [gaussian_joint_explicit]
  exact haar_joint_explicit χ hi j

/-- Every finite ordered monomial in the actual V3 short Dirichlet polynomials,
under the unweighted height average, tends to its actual product Gaussian integral. -/
theorem short_time_joint_gaussian {q J r : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (j : Fin r → Fin J) :
    Tendsto (fun T : ℝ => W2Moments.avg T T (W2Moments.Umon (fun i => χ (j i)) T))
       atTop (𝓝 (Complex.ofReal (∫ x : Fin J → ℝ, ∏ i, x (j i) ∂std J))) := by
  have h := (W2RealTime.real_time_haar (fun i => χ (j i))).add
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (haar_joint_gaussian χ hi j))
  simp only [zero_add] at h
  apply h.congr
  intro T
  simp only [Function.comp_apply,←integral_complex_ofReal,Complex.ofReal_prod,sub_add_cancel]
  exact sub_add_cancel _ _

end SelectedEnergy.Covariance
