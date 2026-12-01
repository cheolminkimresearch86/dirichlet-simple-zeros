module

public import SelectedAnalysis.W4PairBounds
public import SelectedAnalysis.W4Decay
public import SelectedAnalysis.W4Row
public import SelectedAnalysis.W4Clusters

public section
noncomputable section
open MeasureTheory Set W4Cos W4Four
namespace W4Gram

theorem K0_integrable {a : ℝ} (ha : 0<a) (ha1 : a<1) : Integrable (K0 a) := by
  obtain ⟨_,_,h⟩ := W4Decay.K0_decay ha ha1
  exact K0_integrable_of_decay ha (by norm_num : (1:ℝ)<3/2) h

theorem K0_memLp_two {a : ℝ} (ha : 0<a) (ha1 : a<1) : MemLp (K0 a) 2 volume :=
  K0_memLp_of_integrable ha (K0_integrable ha ha1)

theorem transform_K0 {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    W2FourierActual.transform (K0 a) = liftR (g a) :=
  transform_K0_of_integrable ha (K0_integrable ha ha1)

theorem K0_self_convolution {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    convR (K0 a) (K0 a) = pair a := K0_convolution_of_integrable ha (K0_integrable ha ha1)

theorem pair_gram {a : ℝ} (ha : 0<a) (ha1 : a<1) (x y : ℝ) :
    (∫ v, K0 a (v-x) * K0 a (v-y)) = pair a (x-y) :=
  pair_gram_of_integrable ha (K0_integrable ha ha1) x y

theorem gramKernel_eq_pair {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    W2Boundary.gramKernel (K0 a) = pair a := by
  funext d
  change (∫v, K0 a v * K0 a (v+d)) = pair a d
  have hh := pair_gram ha ha1 0 (-d)
  rw [zero_sub,neg_neg] at hh
  simpa only [sub_zero,sub_neg_eq_add] using hh

theorem array_gram {M : ℕ} (s : Finset (Fin M)) (x : Fin M → ℝ)
    {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    (∫ v, (∑ i ∈ s, K0 a (v-x i))^2) = ∑ i ∈ s, ∑ j ∈ s, pair a (x i-x j) :=
  array_gram_of_integrable s x ha (K0_integrable ha ha1) (K0_memLp_two ha ha1)

theorem squareSum_gram (x : ℕ → ℝ) (N : ℕ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    W4Clusters.squareSum (fun i j => pair a (x i-x j)) N =
      ∫ v, (∑ i ∈ Finset.range N, K0 a (v-x i))^2 := by
  have h := (array_gram Finset.univ (fun i : Fin N => x i) ha ha1).symm
  unfold W4Clusters.squareSum
  simp_rw [←Fin.sum_univ_eq_sum_range]
  exact h

theorem actual_row_gram {q J : ℕ} [NeZero q] (d : SelectedEnergy.Analytic.Family q J) (j : Fin J)
    (T l R : ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    let slots := W4Row.row d j T l R
    (∫ v, (∑ i : Fin slots.length, K0 a (v-W2Coeff.cT T*slots[i]))^2) =
      W4Row.pairCost slots (pair a) (W2Coeff.cT T) :=
  array_gram Finset.univ _ ha ha1

end W4Gram
