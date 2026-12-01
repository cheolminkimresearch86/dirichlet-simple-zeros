module

public import SelectedAnalysis.W4CosProfile
public import SelectedAnalysis.W4Cost
public import SelectedAnalysis.W4FourSmooth
public import SelectedAnalysis.W2SquareWinner

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter FourierTransform W4Four W4Cos
open scoped Topology Convolution Pointwise
namespace W4Spectral

def Knu {a ν : ℝ} (ha : 0<a) (hν : 0<ν) := smoothK (g a) (g_int ha) (g_compact a) hν

def Gnu {a ν : ℝ} (ha : 0<a) (hν : 0<ν) := spectrum (g a) (g_int ha) (g_compact a) hν

theorem Knu_even {a ν : ℝ} (ha : 0<a) (hν : 0<ν) : Function.Even (Knu ha hν : ℝ → ℝ) :=
  smoothK_even _ _ _ (g_even a) hν

theorem Gnu_even {a ν : ℝ} (ha : 0<a) (hν : 0<ν) : Function.Even (Gnu ha hν : ℝ → ℝ) :=
  conv_even _ _ (ψ_even hν) (g_even a)

theorem transform_Knu {a ν : ℝ} (ha : 0<a) (hν : 0<ν) :
    W2FourierActual.transform (Knu ha hν) = liftR (Gnu ha hν) := by
  let S := (Gnu ha hν).postcompCLM Complex.ofRealCLM
  have eq : liftR (Knu ha hν) = ((𝓕⁻ S : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [SchwartzMap.fourierInv_coe S]
    have hh := lift_inv (Gnu ha hν : ℝ → ℝ) (Gnu_even ha hν)
    convert hh using 1
    funext v
    apply congrArg Complex.ofReal
    change ((𝓕⁻ S) v).re = (𝓕⁻ (S : ℝ → ℂ) v).re
    rw [← SchwartzMap.fourierInv_coe]
    rfl
  change 𝓕 (liftR (Knu ha hν)) = _
  rw [eq, ←SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl

theorem smooth_band {a ν b : ℝ} (ha : 0<a) (hν : 0<ν) (hb : a+ν<b) :
    tsupport (W2FourierActual.transform (Knu ha hν)) ⊆ Ioo (-b) b := by
  rw [transform_Knu]
  apply Set.Subset.trans (b := Icc (-(a+ν)) (a+ν))
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    have hs : x ∈ Function.support (convR (ψ hν) (g a)) := by
      intro hz
      exact hx (congrArg Complex.ofReal hz)
    obtain ⟨u,hu,v,hv,rfl⟩ := MeasureTheory.support_convolution_subset
        (ContinuousLinearMap.mul ℝ ℝ) hs
    change u ∈ Function.support ((bump hν).normed volume) at hu
    rw [(bump hν).support_normed_eq,Metric.mem_ball, Real.dist_eq,sub_zero] at hu
    change |u|<ν at hu
    have hh := g_support a (subset_closure hv)
    rw [abs_lt] at hu
    exact ⟨by linarith [hu.1,hh.1],by linarith [hu.2,hh.2]⟩
  · intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem Gnu_tends {ι : Type*} {l : Filter ι} {ν : ι → ℝ} (hp : ∀ i, 0<ν i)
    (hz : Tendsto ν l (𝓝 0)) {a : ℝ} (ha : 0<a) (x : ℝ) :
    Tendsto (fun i => Gnu ha (hp i) x) l (𝓝 (g a x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp ((g_cont ha).continuousAt (x:=x)) (ε/2) (half_pos hε)
  filter_upwards [hz.eventually_lt_const hδ] with i hi
  have hh : dist (Gnu ha (hp i) x) (g a x) ≤ ε/2 :=
    MeasureTheory.dist_convolution_le (half_pos hε).le ((bump (hp i)).support_normed_eq.subset)
        ((bump (hp i)).nonneg_normed) (ψ_mass (hp i)) (g_cont ha).aestronglyMeasurable
        (fun y hy => (hg (Metric.mem_ball.mp hy |>.trans hi)).le)
  exact hh.trans_lt (half_lt_self hε)

theorem Gnu_bound {a ν : ℝ} (ha : 0<a) (hν : 0<ν) {C : ℝ} (hB : ∀ x, ‖g a x‖ ≤ C) (x : ℝ) :
    ‖Gnu ha hν x‖ ≤ C := by
  rw [←dist_zero_right]
  exact MeasureTheory.dist_convolution_le ((norm_nonneg _).trans (hB 0))
    ((bump hν).support_normed_eq.subset) ((bump hν).nonneg_normed) (ψ_mass hν)
    (g_cont ha).aestronglyMeasurable (fun y _ => by simpa using hB y)

theorem half_weighted {a b : ℝ} (ha : 0<a) (hb : a<b) :
    2*(∫u in (0:ℝ)..b, u*Q a u) = W2CosineCost.B a := by
  let F := fun u : ℝ => |u| * Q a u
  have c : Continuous F := continuous_abs.mul (Q_cont ha)
  have hs : Function.support F ⊆ Ioc (-b) b := by
    intro x hx
    have h : |x| ≤ a := by
      by_contra! hh
      exact hx (by simp [F,Q_outside hh])
    exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  have eq := intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hs
  have en : ∀ x, F (-x) = F x := fun x => by simp only [F,abs_neg,Q_even a x]
  have he : (∫x in (-b)..0, F x) = ∫x in (0:ℝ)..b, F x := by
    simpa only [en,neg_zero] using (intervalIntegral.integral_comp_neg F (a:=0) (b:=b)).symm
  have ep : (∫x in (0:ℝ)..b, F x) = ∫x in (0:ℝ)..b, x*Q a x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp [F,abs_of_nonneg hx.1]
  rw [←W4Cost.Q_weighted ha]
  change _ = ∫u, F u
  rw [←eq, ←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) (-b) 0) (c.intervalIntegrable (μ:=volume) 0 b),he,ep]
  ring

theorem smooth_cost_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ν : ι → ℝ} (hp : ∀ i, 0<ν i) (hz : Tendsto ν l (𝓝 0)) {a b : ℝ} (ha : 0<a) (hb : a<b) :
    Tendsto (fun i => W2SquareWinner.fourierEnergy (Knu ha (hp i)) b) l
      (𝓝 (W2CosineCost.A a + W2CosineCost.B a)) := by
  obtain ⟨C,hC⟩ := (g_compact a).exists_bound_of_continuous (g_cont ha)
  have h0 := (Gnu_tends hp hz ha 0).pow 2
  have hI : Tendsto (fun i => ∫u in (0:ℝ)..b, u*(Gnu ha (hp i) u)^2) l
        (𝓝 (∫u in (0:ℝ)..b, u*(g a u)^2)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => |x| * C^2)
    · exact .of_forall fun i => (continuous_id.mul ((Gnu ha (hp i)).continuous.pow 2)).aestronglyMeasurable
    · exact .of_forall fun i => .of_forall fun x _ => by
        rw [Real.norm_eq_abs,abs_mul,abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Gnu_bound ha (hp i) hC x) 2) (abs_nonneg _)
    · exact (continuous_abs.mul continuous_const).intervalIntegrable _ _
    · exact .of_forall fun x _ => tendsto_const_nhds.mul ((Gnu_tends hp hz ha x).pow 2)
  have eq (i) : W2SquareWinner.fourierEnergy (Knu ha (hp i)) b =
        (Gnu ha (hp i) 0)^2 + 2*(∫u in (0:ℝ)..b, u*(Gnu ha (hp i) u)^2) := by
    simp only [W2SquareWinner.fourierEnergy,transform_Knu,liftR,Complex.ofReal_re,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [eq]
  have gs (x) : (g a x)^2 = Q a x := Real.sq_sqrt (Q_nonneg ha x)
  have h := h0.add ((tendsto_const_nhds (x:= (2:ℝ))).mul hI)
  simpa only [gs,Q_zero ha,half_weighted ha hb] using h

end W4Spectral
