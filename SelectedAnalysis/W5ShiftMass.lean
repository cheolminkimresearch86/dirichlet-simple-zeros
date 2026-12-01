module

public import SelectedAnalysis.W5ShiftKernel
public import SelectedAnalysis.W2ShiftKernels

public section

noncomputable section
open Real Set MeasureTheory Filter
namespace W5Shift

theorem loss_mass {h : ℝ} (hh : 0<h) : (∫ t, loss h t) = Real.pi*h := by
  simp only [loss,div_pow,integral_div,W2ShiftKernels.horizontal_log_mass hh]
  ring

theorem loss_integrable {h : ℝ} (hh : 0<h) : Integrable (loss h) := by
  by_contra hn
  exact (mul_pos Real.pi_pos hh).ne' ((loss_mass hh).symm.trans (integral_undef hn))

/-- For zero ordinates far from a unit height interval there is no logarithmic
singularity. The bound is uniform through all larger positive and negative heights. -/
theorem far_point {b t γ h : ℝ} (ht : t∈Icc b (b+1)) (hf : 2 < |b-γ|)
    (hp : 0 < h) (hh : h≤1) : loss h (t-γ) ≤ 5*Real.pi*h/(1+(b-γ)^2) := by
  have hd : |b-γ| ≤ 1+|t-γ| := by
    calc _ = |(b-t)+(t-γ)| := by ring_nf
         _ ≤ |b-t| + |t-γ| := abs_add_le _ _
         _ ≤ _ := by rw [abs_of_nonpos (by linarith [ht.1] : b-t≤0)]; linarith [ht.2]
  have x : 1 < |t-γ| := by linarith
  have y : |b-γ|≤2*|t-γ| := by linarith
  have ys := sq_le_sq' (by linarith [abs_nonneg (b-γ)] : -(2*|t-γ|) ≤ |b-γ|) y
  rw [sq_abs] at ys
  have sq : (b-γ)^2 ≤ 4*(t-γ)^2 := by nlinarith [sq_abs (t-γ)]
  have xx : 1 ≤ (t-γ)^2 := by nlinarith [sq_abs (t-γ),sq_nonneg (|t-γ|-1)]
  have ht0 : (t-γ)^2>0 := by linarith
  have hs : h^2 ≤ h := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]
  apply (loss_le_sq h (t-γ)).trans
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).2
  rw [div_right_comm]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ ht0).2
  have aux := mul_le_mul_of_nonneg_left (show 1+(b-γ)^2≤5*(t-γ)^2 by linarith) (by positivity : 0≤h^2/2)
  have hs' := mul_le_mul_of_nonneg_right hs ht0.le
  have hpi := mul_le_mul_of_nonneg_right (show (5:ℝ)/2 ≤ 5*Real.pi by linarith [Real.two_le_pi])
    (mul_nonneg hp.le ht0.le)
  nlinarith only [aux,hs',hpi]

/-- The mass in any height cell is controlled by an integrable discrete Poisson envelope. -/
theorem loss_cell {h : ℝ} (hh : 0<h) (hh1 : h≤1) (b γ : ℝ) :
    (∫ t in Ioc b (b+1), loss h (t-γ)) ≤ 5*Real.pi*h/(1+(b-γ)^2) := by
  have hi := (loss_integrable hh).comp_sub_right γ
  by_cases hnear : |b-γ|≤2
  · have h := setIntegral_le_integral (s:=Ioc b (b+1)) hi (Eventually.of_forall (fun t => loss_nonneg h (t-γ)))
    rw [integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (loss _) γ,loss_mass hh] at h
    apply h.trans
    apply (le_div_iff₀ (by positivity)).2
    have h2 : (b-γ)^2 ≤ 4 := by nlinarith [sq_abs (b-γ),mul_nonneg (by linarith : 0≤2-|b-γ|) (by positivity : 0≤2+|b-γ|)]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 1+(b-γ)^2 ≤ 5) (mul_pos Real.pi_pos hh).le]
  · let D := 5*Real.pi*h/(1+(b-γ)^2)
    have hm : (∫ t in Ioc b (b+1), loss h (t-γ)) ≤ ∫ _ in Ioc b (b+1), D :=
      setIntegral_mono_on hi.integrableOn continuous_const.integrableOn_Ioc measurableSet_Ioc
        (fun t ht => far_point (Ioc_subset_Icc_self ht) (lt_of_not_ge hnear) hh hh1)
    simpa [D,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] using hm

end W5Shift
