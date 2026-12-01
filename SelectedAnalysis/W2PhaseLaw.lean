module

public import SelectedAnalysis.W2Projection
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Filter Topology MeasureTheory UnitAddTorus
open scoped Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance phaseProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance torusCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩
namespace SelectedEnergy.Covariance

private def ei {N : ℕ} (i : Fin N) : Fin N → ℤ := Pi.single i 1
def phase {N : ℕ} (i : Fin N) := mFourier (Pi.single i (1 : ℤ))
def model {N : ℕ} (a : Fin N → ℂ) (x : UnitAddTorus (Fin N)) : ℝ :=
  ∑ i, (a i * phase i x).re

theorem phase_coordinate {N : ℕ} (i : Fin N) (x : UnitAddTorus (Fin N)) :
    phase i x = fourier 1 (x i) := mFourier_single x i

private theorem intMonomial {N : ℕ} (m : Fin N → ℤ) :
    (∫ x : UnitAddTorus (Fin N), mFourier m x) = if m=0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin N))) 0 m
  rw [ContinuousMap.inner_toLp] at h
  simpa only [mFourier_zero,ContinuousMap.one_apply,map_one,mul_one,eq_comm (a:=(0:Fin N→ℤ))] using h

private theorem distinct_freq {N : ℕ} (i j : Fin N) : ei i + ei j ≠ 0 := by
  intro h
  have hh := congrFun h i
  by_cases e : i = j
  · subst j; simp [ei] at hh
  · simp [ei,Pi.single_eq_of_ne e] at hh

private theorem phase_cross {N : ℕ} (i j : Fin N) :
    (∫ x : UnitAddTorus (Fin N), phase i x * star (phase j x)) = if i=j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin N))) (ei j) (ei i)
  rw [ContinuousMap.inner_toLp] at h
  have he : ei j = ei i ↔ i=j := by
    constructor
    · intro e
      by_contra hn
      have := congrFun e i
      simp [ei,Pi.single_eq_of_ne hn] at this
    · rintro rfl; rfl
  change (∫ x : UnitAddTorus (Fin N), mFourier (ei i) x * star (mFourier (ei j) x)) = _
  simpa only [Complex.star_def,he] using h

theorem phase_centered {N : ℕ} (i : Fin N) :
    (∫ x : UnitAddTorus (Fin N), phase i x) = 0 := by
  have h : ei i ≠ 0 := by intro he; have := congrFun he i; simp [ei] at this
  exact (intMonomial _).trans (if_neg h)

private theorem phase_square_cross {N : ℕ} (i j : Fin N) :
    (∫ x : UnitAddTorus (Fin N), phase i x * phase j x) = 0 := by
  change (∫ x : UnitAddTorus (Fin N), mFourier (ei i) x * mFourier (ei j) x) = 0
  simpa only [←mFourier_add,if_neg (distinct_freq i j)] using
    intMonomial (ei i + ei j)

private theorem real_prod (z w : ℂ) : z.re*w.re = (z * w + z * star w).re / 2 := by
  simp only [Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem phase_pair_integral {N : ℕ} (i j : Fin N) (z w : ℂ) :
    (∫ x : UnitAddTorus (Fin N), (z * phase i x).re * (w * phase j x).re) =
      if i = j then (z * star w).re / 2 else 0 := by
  let f := fun x : UnitAddTorus (Fin N) => (z*w) * (phase i x * phase j x)
  let g := fun x : UnitAddTorus (Fin N) => (z*star w) * (phase i x * star (phase j x))
  have cf : Continuous f := continuous_const.mul ((phase i).continuous.mul (phase j).continuous)
  have cg : Continuous g := continuous_const.mul ((phase i).continuous.mul (phase j).continuous.star)
  have hf := cf.integrable_of_hasCompactSupport (μ:=volume) (.of_compactSpace _)
  have hg := cg.integrable_of_hasCompactSupport (μ:=volume) (.of_compactSpace _)
  have step (x : UnitAddTorus (Fin N)) :
      (z*phase i x).re * (w*phase j x).re = (f x + g x).re / 2 := by
    rw [real_prod,star_mul']; dsimp [f,g]; congr 2 <;> ring
  simp_rw [step]
  rw [integral_div,show (∫ x, (f x + g x).re) = (∫ x, f x + g x).re from integral_re (hf.add hg),
      integral_add hf hg]
  change ((∫ x, (z*w)*(phase i x*phase j x)) + (∫ x, (z*star w)*(phase i x*star (phase j x)))).re / 2 = _
  rw [integral_const_mul,integral_const_mul,phase_square_cross,phase_cross]
  split_ifs <;> simp

theorem phase_model_centered {N : ℕ} (a : Fin N → ℂ) :
    (∫ x : UnitAddTorus (Fin N), model a x) = 0 := by
  unfold model
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have hf := (continuous_const.mul (phase i).continuous).integrable_of_hasCompactSupport
      (μ:=volume) (HasCompactSupport.of_compactSpace (fun x => a i * phase i x))
    rw [show (∫ x, (a i * phase i x).re) = (∫ x, a i * phase i x).re from integral_re hf,
      integral_const_mul,phase_centered,mul_zero,Complex.zero_re]
  · intro i _
    exact (Complex.continuous_re.comp (continuous_const.mul (phase i).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem phase_model_covariance {N : ℕ} (a b : Fin N → ℂ) :
    (∫ x : UnitAddTorus (Fin N), model a x * model b x) =
      ∑ i, (a i * star (b i)).re / 2 := by
  let f := fun i j (x : UnitAddTorus (Fin N)) => (a i * phase i x).re * (b j * phase j x).re
  have h (i j) : Integrable (f i j) :=
    ((Complex.continuous_re.comp (continuous_const.mul (phase i).continuous)).mul
      (Complex.continuous_re.comp (continuous_const.mul (phase j).continuous))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  unfold model
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  change (∫ x, ∑ i, ∑ j, f i j x) = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j]
  change (∑ j, ∫ x : UnitAddTorus (Fin N), (a i * phase i x).re * (b j * phase j x).re) = _
  simp only [phase_pair_integral, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Actual products of Haar phase-model short vector components converge
to the identity covariance matrix, with mean zero at every height. -/
theorem actual_phase_model_covariance {q : ℕ} [NeZero q] (χ ξ : DirichletCharacter ℂ q) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)),
        model (col χ T) x * model (col ξ T) x) atTop (𝓝 (if χ=ξ then 1 else 0)) := by
  simpa only [phase_model_covariance,col,count] using finite_short_covariance χ ξ

end SelectedEnergy.Covariance
