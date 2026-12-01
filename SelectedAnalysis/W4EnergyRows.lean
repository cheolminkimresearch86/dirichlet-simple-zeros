module

public import SelectedAnalysis.W4Row
public import SelectedAnalysis.W4KeptCost
public import SelectedAnalysis.W4UniformEnvelope

@[expose] public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Boundary W4Local W2Selection W4Won W4Row
open SelectedEnergy.Analytic W3ClassicalBridge W4Envelope
open scoped Topology ENNReal Classical Function
namespace W4EnergyRows
variable {q J : ℕ} [NeZero q]

def evalRow (l : List ℝ) (K : ℝ → ℝ) (c v : ℝ) := ∑ i : Fin l.length, K (v-c*l[i])

theorem evalRow_list (l : List ℝ) (K : ℝ → ℝ) (c v : ℝ) :
    evalRow l K c v = (l.map (fun t => K (v-c*t))).sum := by
  unfold evalRow
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem row_sq_int (l : List ℝ) (K : ℝ → ℝ) (hK : MemLp K 2 volume) (c : ℝ) :
    Integrable (fun v => evalRow l K c v^2) volume := by
  have mh (i : Fin l.length) : MemLp (fun v => K (v-c*l[i])) 2 volume :=
    hK.comp_measurePreserving (measurePreserving_sub_right volume (c*l[i]))
  have mm : MemLp (evalRow l K c) 2 volume := memLp_finsetSum Finset.univ (fun i _ => mh i)
  exact mm.integrable_sq

theorem row_gram (l : List ℝ) (K : ℝ → ℝ) (hK : MemLp K 2 volume) (c : ℝ) :
    (∫ v, evalRow l K c v^2) = pairCost l (gramKernel K) c :=
  finite_gram Finset.univ (fun i : Fin l.length => c*l[i]) K hK

def vector (d : Family q J) (j : Fin J) (T : ℝ) {m : ℕ} (a : Fin m → ℝ)
    (R : ℝ) (K : ℝ → ℝ) (v : ℝ) : EuclideanSpace ℝ (Fin m) :=
  zerosSum d j T (fun x => K (v-x) • tag a R x)

theorem coordinate (d : Family q J) (j : Fin J) (T : ℝ) {m : ℕ} (a : Fin m → ℝ)
    (R : ℝ) (K : ℝ → ℝ) (v : ℝ) (i : Fin m) :
    vector d j T a R K v i = evalRow (row d j T (a i) R) K (cT T) v := by
  classical
  let P := PiLp.projₗ (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin m => ℝ) i
  change P (∑ z ∈ (zeros_finite d j T).toFinset, _ • K (v-cT T*z.im) • tag a R (cT T*z.im)) = _
  rw [map_sum,evalRow_list,row,W4Layout.sum_slots]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [map_smul, smul_eq_mul]
  change _ * (K (v-cT T*z.im) * tag a R (cT T*z.im) i) = _
  rw [tag_coordinate]
  by_cases h : cT T*z.im ∈ Ioc (a i) (a i+R)
  · have h' : cT T*z.im ∈ W2Boundary.block a R i := h
    have h'' : z.im ∈ (fun t : ℝ => cT T*t) ⁻¹' Ioc (a i) (a i+R) := h
    simp only [if_pos h',if_pos h'',mul_one,nsmul_eq_mul]
  · have h' : cT T*z.im ∉ W2Boundary.block a R i := h
    have h'' : z.im ∉ (fun t : ℝ => cT T*t) ⁻¹' Ioc (a i) (a i+R) := h
    simp only [if_neg h',if_neg h'',mul_zero]

theorem vector_gram (d : Family q J) (j : Fin J) (T : ℝ) {m : ℕ} (a : Fin m → ℝ)
    (R : ℝ) (K : ℝ → ℝ) (hK : MemLp K 2 volume) :
    (∫ v, ‖vector d j T a R K v‖^2) =
      ∑ i, pairCost (row d j T (a i) R) (gramKernel K) (cT T) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
  rw [integral_finsetSum _ (fun i _ => row_sq_int _ K hK (cT T))]
  simp_rw [row_gram _ K hK]

theorem vector_mem (d : Family q J) (j : Fin J) (T : ℝ) {m : ℕ} (a : Fin m → ℝ)
    (R : ℝ) (K : ℝ → ℝ) (cK : Continuous K) (hK : MemLp K 2 volume) :
    MemLp (vector d j T a R K) 2 volume := by
  have cm : Continuous (vector d j T a R K) := by
    unfold vector zerosSum
    apply continuous_finsetSum
    intro z _
    fun_prop
  apply (integrable_norm_rpow_iff cm.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)).mp
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
  exact integrable_finsetSum _ (fun i _ => row_sq_int _ K hK _)

theorem gram_norm (d : Family q J) (j : Fin J) (T : ℝ) {m : ℕ} (a : Fin m → ℝ)
    (R : ℝ) (K : ℝ → ℝ) (cK : Continuous K) (hK : MemLp K 2 volume) (hp : 0<V T) :
    eLpNorm (vector d j T a R K) 2 (normVolume (V T)) =
    ENNReal.ofReal (Real.sqrt ((∑ i, pairCost (row d j T (a i) R) (gramKernel K) (cT T))/V T)) := by
  have mf := (vector_mem d j T a R K cK hK).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
  rw [normVolume,mf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,smul_eq_mul,
    vector_gram _ _ _ _ _ _ hK,Real.sqrt_eq_rpow,div_eq_inv_mul]
  simp [one_div,div_eq_mul_inv,mul_comm]

end W4EnergyRows
