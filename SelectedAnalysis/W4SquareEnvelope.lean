module

public import SelectedAnalysis.W4UniformEnvelope

public section

noncomputable section
open Filter Set MeasureTheory W2Coeff W2ComponentCount W2Boundary W2Window
open W3ClassicalBridge SelectedEnergy.Analytic
open scoped Topology ENNReal
namespace W4Envelope
variable {q J : ℕ} [NeZero q]

theorem actual_sub (d : Family q J) (j : Fin J) (T : ℝ) (K H : ℝ → ℝ) :
    actualD d j (K-H) T = actualD d j K T - actualD d j H T := by
  funext v
  simp only [actualD,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem actual_add (d : Family q J) (j : Fin J) (T : ℝ) (K H : ℝ → ℝ) :
    actualD d j (K+H) T = actualD d j K T + actualD d j H T := by
  funext v
  simp only [actualD,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem window_le_all {T : ℝ} (hV : 0 < cT T*T) : mu T ≤ normVolume (cT T*T) := by
  rw [mu,window,if_pos hV,normVolume]
  rw [←Measure.restrict_smul]
  exact Measure.restrict_le_self

private theorem sqrt_square {f : ℝ → ℝ} {μ : Measure ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (Real.sqrt (∫ v, f v^2 ∂μ)) = eLpNorm f 2 μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,one_div]

/-- Arbitrary selection sets may depend on height or the data. The cutoff is chosen before
the two kernels and envelopes. Both signs of the kernels are permitted. -/
theorem square_error_uniform (d : Family q J) (grh : ComponentGRH d) (j : Fin J)
    (ef : ExplicitFormula d j) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ A : Set ℝ, ∀ K H : ℝ → ℝ, Continuous K → Continuous H →
      ∀ u w : ℤ → ℝ, (∀ n, 0 ≤ u n) → (∀ n, 0 ≤ w n) → Summable u → Summable w →
      Covers (K-H) u → Covers (K+H) w →
      |(∫ v in A, actualD d j K T v ^ 2 ∂mu T) - ∫ v in A, actualD d j H T v ^ 2 ∂mu T|
        ≤ ((∑' n, u n)*B) * ((∑' n, w n)*B) := by
  obtain ⟨B,hB,bd⟩ := uniform_actual_two_four d grh j ef
  refine ⟨B,hB,?_⟩
  filter_upwards [bd,eventually_gt_atTop (1:ℝ)] with T ht hT
  have hV : 0 < cT T*T := mul_pos (div_pos (Real.log_pos hT) (by positivity)) (by linarith)
  intro A K H ck ch u w nu nw su sw du aw
  let f := actualD d j K T
  let g := actualD d j H T
  have ml (k : ℝ → ℝ) (c : Continuous k) : MemLp (actualD d j k T) 2 (mu T) :=
    (memLp_two_iff_integrable_sq (actual_cont d j c T).aestronglyMeasurable).mpr
      (continuous_integrable ((actual_cont d j c T).pow 2) _)
  have mf : MemLp f 2 (mu T) := ml _ ck
  have mg : MemLp g 2 (mu T) := ml _ ch
  have est (k : ℝ → ℝ) (c : Continuous k) (b : ℤ → ℝ) (nb : ∀ n,0 ≤ b n)
      (sb : Summable b) (cv : Covers k b) :
      eLpNorm (actualD d j k T) 2 (mu T) ≤ ENNReal.ofReal ((∑' n, b n)*B) :=
    (eLpNorm_mono_measure _ (window_le_all hV)).trans (ht k c.measurable b nb sb cv _ (Or.inl rfl))
  have sub := est (K-H) (ck.sub ch) u nu su du
  have add := est (K+H) (ck.add ch) w nw sw aw
  rw [actual_sub,←sqrt_square (mf.sub mg)] at sub
  rw [actual_add,←sqrt_square (mf.add mg)] at add
  have bd₁ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg nu) hB)).mp sub
  have bd₂ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg nw) hB)).mp add
  have se := SelectedEnergy.W2WeightTransfer.square_selector (mu T) A f g mf mg
  rw [integral_sub mf.integrable_sq.restrict mg.integrable_sq.restrict] at se
  exact se.trans (mul_le_mul bd₁ bd₂ (Real.sqrt_nonneg _) (mul_nonneg (tsum_nonneg nu) hB))

/-- If H is covered by w and K-H by u, the plus envelope in the polarization estimate
can be built from these same two inputs. -/
theorem covers_plus_of_difference {K H : ℝ → ℝ} {w u : ℤ → ℝ} (hs : Covers H w)
    (hd : Covers (K-H) u) : Covers (K+H) (fun n => u n + 2*w n) := by
  intro n v hv
  change |K v+H v| ≤ u n+2*w n
  have h := hd n v hv
  change |K v-H v| ≤ u n at h
  calc |K v + H v| = |(K v - H v) + (H v + H v)| := by ring_nf
       _ ≤ |K v - H v| + |H v + H v| := abs_add_le .. 
       _ ≤ _ := by linarith [abs_add_le (H v) (H v),hs n v hv]

end W4Envelope
