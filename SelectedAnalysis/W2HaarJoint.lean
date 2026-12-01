module

public import SelectedAnalysis.W2HaarMoments
public import SelectedAnalysis.W2Polarization

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory UnitAddTorus
open scoped Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance jointProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance W2HaarJointProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance W2HaarJointCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩

namespace SelectedEnergy.Covariance
open W2Polarization

/-- Scalar Gaussian moment polynomial, with the normalization of the actual short coefficients. -/
def projectionMoment (r : ℕ) (v : ℝ) : ℝ :=
  if Even r then (r.choose (r/2):ℝ) / 2^r * ((r/2).factorial * (2*v)^(r/2)) else 0

/-- Full ordered mixed coefficient obtained by polarization, with repeated coordinates allowed. -/
def jointMoment {r J : ℕ} (j : Fin r → Fin J) :=
  (r.factorial:ℝ)⁻¹ * ∑ t ∈ (univ : Finset (Fin r)).powerset, (-1:ℝ)^(r-t.card) *
    projectionMoment r (∑ k, (direction j t k)^2)

theorem model_projected {q J : ℕ} (χ : Fin J → DirichletCharacter ℂ q) (u : Fin J → ℝ)
    (T : ℝ) (x : UnitAddTorus (Fin (count T))) :
    model (projected χ u T) x = projection u (fun j => model (col (χ j) T) x) := by
  simp only [model,projected,projection,Finset.sum_mul,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,Complex.re_ofReal_mul]

theorem model_continuous {n : ℕ} (c : Fin n → ℂ) : Continuous (model c) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_const.mul (phase i).continuous)

theorem haar_projected_moment {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (r : ℕ) (u : Fin J → ℝ) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), model (projected χ u T) x ^ r)
      atTop (𝓝 (projectionMoment r (∑ j, u j^2))) := by
  rcases Nat.even_or_odd r with he|ho
  · obtain ⟨k,hk⟩ := he
    have e : r = 2*k := by omega
    rw [e]
    simpa [projectionMoment,show Even (2*k) from ⟨k,by omega⟩,Nat.mul_div_cancel_left] using
      W2Circle.actual_projected_even χ hi u k
  · obtain ⟨k,hk⟩ := ho
    have e : r = 2*k+1 := by omega
    rw [e]
    simp only [W2Circle.haar_odd]
    have hn : ¬Even (2*k+1) := by rintro ⟨l,hl⟩; omega
    simpa only [projectionMoment,if_neg hn] using (tendsto_const_nhds (x:=0) (f:=(atTop : Filter ℝ)))

/-- Arbitrary ordered mixed Haar moments for the exact normalized V3 coefficients,
with the target expressed as a finite list of Gaussian projection moments. -/
theorem haar_joint_explicit {q J r : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (j : Fin r → Fin J) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), ∏ i, model (col (χ (j i)) T) x)
       atTop (𝓝 (jointMoment j)) := by
  let V := fun (T : ℝ) (x : UnitAddTorus (Fin (count T))) j => model (col (χ j) T) x
  have hI (T u) : Integrable (fun x => projection u (V T x)^r) := by
    change Integrable (fun x => projection u (fun j => model (col (χ j) T) x) ^ r)
    simp_rw [←model_projected]
    exact ((model_continuous _).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  change Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), ∏ i, V T x (j i)) _ _
  simp_rw [integral_product volume j (V _) (hI _)]
  unfold jointMoment
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro t _
  apply Filter.Tendsto.const_mul
  simpa only [V,←model_projected] using haar_projected_moment χ hi r (direction j t)

end SelectedEnergy.Covariance
