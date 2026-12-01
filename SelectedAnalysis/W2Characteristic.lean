module

public import SelectedAnalysis.W2CharTaylor

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset Complex
open scoped Topology
namespace W2Characteristic

variable {E F ι : Type*} [MeasurableSpace E] [MeasurableSpace F]
def characteristic (μ : Measure E) (f : E → ℝ) : ℂ := ∫ x, exp ((f x : ℂ)*I) ∂μ
def moment (μ : Measure E) (f : E → ℝ) (n : ℕ) := ∫ x, f x ^ n ∂μ
def approx (μ : Measure E) (f : E → ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, (I^k/k.factorial) * ((moment μ f k : ℝ):ℂ)

private theorem char_int (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hm : Measurable f) :
    Integrable (fun x => exp ((f x : ℂ)*I)) μ :=
  (integrable_const (1:ℝ)).mono' (continuous_exp.measurable.comp
    ((continuous_ofReal.measurable.comp hm).mul_const _)).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_exp_ofReal_mul_I _).le)

theorem integrated_remainder (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (hm : Measurable f)
    (hi : ∀ n : ℕ, Integrable (fun x => f x^n) μ) (k : ℕ) :
    ‖characteristic μ f - approx μ f (2*k)‖ ≤ moment μ f (2*k) / (2*k).factorial := by
  let n := 2*k
  have he (x : E) : Q n ((f x : ℂ)*I) =
      ∑ i ∈ range n, (I^i/i.factorial) * ((f x^i : ℝ):ℂ) := by
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  have hiQ : Integrable (fun x => Q n ((f x:ℂ)*I)) μ := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => (hi i).ofReal.const_mul _
  have eq : approx μ f n = ∫ x, Q n ((f x:ℂ)*I) ∂μ := by
    simp_rw [he]
    rw [integral_finsetSum (range n) (f := fun i x => (I^i/i.factorial) * ((f x^i : ℝ):ℂ)) (fun i _ => (hi i).ofReal.const_mul (I^i/i.factorial))]
    simp only [approx,moment,integral_const_mul,integral_complex_ofReal]
  change ‖characteristic μ f - approx μ f n‖ ≤ _
  rw [eq,characteristic,← integral_sub (char_int μ hm) hiQ]
  apply (norm_integral_le_integral_norm _).trans
  have bound (x : E) : ‖exp ((f x:ℂ)*I) - Q n ((f x:ℂ)*I)‖ ≤ (n.factorial:ℝ)⁻¹ * f x^n := by
    have h := char_remainder n (f x)
    have e : |f x|^n = f x^n := by dsimp [n]; rw [pow_mul,pow_mul,sq_abs]
    rw [e,div_eq_mul_inv] at h
    simpa only [mul_comm ((n.factorial:ℝ)⁻¹)] using h
  exact (integral_mono ((char_int μ hm).sub hiQ).norm ((hi n).const_mul _) bound).trans_eq (by
    rw [integral_const_mul]; unfold moment; ring)

/-- Characteristic convergence from convergent moments and a Gaussian-order even
moment tail. The changing measures and their target may live on different spaces. -/
theorem char_of_moments {l : Filter ι} (μ : ι → Measure E) [∀ t, IsFiniteMeasure (μ t)]
    (ν : Measure F) [IsFiniteMeasure ν] (f : E → ℝ) (g : F → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hμ : ∀ t (n : ℕ), Integrable (fun x => f x^n) (μ t))
    (hν : ∀ n : ℕ, Integrable (fun x => g x^n) ν)
    (hm : ∀ n, Tendsto (fun t => moment (μ t) f n) l (𝓝 (moment ν g n)))
    (htail : Tendsto (fun k : ℕ => moment ν g (2*k)/(2*k).factorial) atTop (𝓝 0)) :
    Tendsto (fun t => characteristic (μ t) f) l (𝓝 (characteristic ν g)) := by
  have hap (n : ℕ) : Tendsto (fun t => approx (μ t) f n) l (𝓝 (approx ν g n)) := by
    apply tendsto_finsetSum
    intro k _
    exact (continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := (htail.eventually_lt_const (show 0<ε/4 by linarith)).exists
  have hbound := ((hm (2*k)).div_const ((2*k).factorial:ℝ)).eventually_lt_const
    (show moment ν g (2*k)/(2*k).factorial < ε/3 by linarith)
  have hl := Metric.tendsto_nhds.mp (hap (2*k)) (ε/3) (by linarith)
  filter_upwards [hbound,hl] with t ht hnear
  rw [dist_eq_norm] at hnear ⊢
  have tr := norm_add_le (characteristic (μ t) f - approx (μ t) f (2*k))
      (approx (μ t) f (2*k) - characteristic ν g)
  have tr' := norm_add_le (approx (μ t) f (2*k) - approx ν g (2*k))
    (approx ν g (2*k) - characteristic ν g)
  rw [sub_add_sub_cancel] at tr tr'
  rw [norm_sub_rev (approx ν g (2*k))] at tr'
  linarith only [tr,tr',integrated_remainder (μ t) f hf (hμ t) k,integrated_remainder ν g hg hν k,hk,ht,hnear,hε]
end W2Characteristic
