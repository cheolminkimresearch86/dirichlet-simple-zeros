module

public import SelectedAnalysis.W2CircleIntegrals
public import SelectedAnalysis.W2PhaseLaw
public import SelectedAnalysis.W2GaussianMoments
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Finset Filter Topology MeasureTheory UnitAddTorus
open scoped Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] instMeasureSpaceUnitAddCircle
local instance phaseProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance W2HaarMomentsProb (N : ℕ) : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin N))) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => (volume : Measure UnitAddCircle))))
local instance W2HaarMomentsCompact (N : ℕ) : IsFiniteMeasureOnCompacts (volume : Measure (UnitAddTorus (Fin N))) :=
  ⟨fun {_} _ => measure_lt_top (volume : Measure (UnitAddTorus (Fin N))) _⟩

namespace W2Circle
open SelectedEnergy.Covariance W2Mean

theorem translate_haar (c z : ℂ) (f : ℂ → ℂ) :
    (∫ t : UnitAddCircle, f (z+c*fourier 1 t)) = translate c f z := by
  have lifted := UnitAddCircle.intervalIntegral_preimage 0 (fun t => f (z+c*fourier 1 t))
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at lifted
  calc _ = ∫ a in (0:ℝ)..(0+1), f (z+c*fourier 1 (a:UnitAddCircle)) := lifted.symm
       _ = _ := by
        simp only [zero_add]
        have eq (t : ℝ) : fourier 1 (t : UnitAddCircle) = osc 1 ((2*Real.pi)*t) := by
          rw [fourier_coe_apply]
          unfold osc
          push_cast
          ring_nf
        simp_rw [eq]
        have h := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
          (fun s => f (z+c*osc 1 s)) Real.two_pi_pos.ne'
        simpa [translate,angular,mul_zero,mul_one,Complex.real_smul,Complex.ofReal_inv] using h

def cmodel {n : ℕ} (a : Fin n → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑ j, a j * fourier 1 (x j)

private lemma cont_cmodel {n : ℕ} (a : Fin n → ℂ) : Continuous (cmodel a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul ((fourier 1).continuous.comp (continuous_apply j))

/-- Fubini for the V3 finite probability Haar product, with angles scaled to [0,2π]. -/
theorem haar_as_torus {n : ℕ} (a : Fin n → ℂ) (f : ℂ → ℂ) (hf : Continuous f) :
    (∫ x : UnitAddTorus (Fin n), f (cmodel a x)) = torus (List.ofFn a) f := by
  induction n generalizing f with
  | zero => simp [cmodel,torus]
  | succ n ih =>
    let tail := fun i : Fin n => a i.succ
    let g := fun (u : UnitAddCircle × UnitAddTorus (Fin n)) =>
      f (cmodel tail u.2+a 0 * fourier 1 u.1)
    have gcont : Continuous g := hf.comp (((cont_cmodel tail).comp continuous_snd).add
      (continuous_const.mul ((fourier 1).continuous.comp continuous_fst)))
    calc _ = ∫ u : UnitAddCircle × UnitAddTorus (Fin n), g u := by
           rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => UnitAddCircle) 0).symm _).integral_comp']
           apply integral_congr_ae
           apply Filter.Eventually.of_forall
           intro u
           simp only [cmodel,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
             Fin.sum_univ_succ, Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,
             Fin.cons_zero,Fin.cons_succ,g,tail]
           congr 1; ring
         _ = ∫ u : UnitAddTorus (Fin n), translate (a 0) f (cmodel tail u) := by
           rw [Measure.volume_eq_prod,integral_prod_symm g]
           · apply integral_congr_ae
             apply Filter.Eventually.of_forall
             intro u
             exact translate_haar (a 0) (cmodel tail u) f
           · rw [← Measure.volume_eq_prod]
             exact gcont.integrable_of_hasCompactSupport (.of_compactSpace _)
         _ = _ := by
           simpa only [List.ofFn_succ,torus] using ih tail _ (translate_continuous _ hf)

theorem model_re {n : ℕ} (a : Fin n → ℂ) (x : UnitAddTorus (Fin n)) :
    (cmodel a x).re = model a x := by
  simp only [cmodel,Complex.re_sum,model,phase_coordinate]

theorem haar_even {n : ℕ} (a : Fin n→ℂ) (k : ℕ) :
    (∫ x : UnitAddTorus (Fin n), model a x^(2*k)) =
      ((2*k).choose k : ℝ) / 2^(2*k) * (k.factorial * balanced (weights (List.ofFn a)) k) := by
  have h := haar_as_torus a (fun z => (z.re:ℂ)^(2*k))
    (Complex.continuous_ofReal.comp Complex.continuous_re |>.pow _)
  rw [real_even_moment] at h
  simp only [model_re, ← Complex.ofReal_pow,integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  push_cast
  push_cast at h
  exact h

theorem haar_odd {n : ℕ} (a : Fin n→ℂ) (k : ℕ) :
    (∫ x : UnitAddTorus (Fin n), model a x^(2*k+1)) = 0 := by
  have h := haar_as_torus a (fun z => (z.re:ℂ)^(2*k+1))
    (Complex.continuous_ofReal.comp Complex.continuous_re |>.pow _)
  rw [real_odd_moment] at h
  simp only [model_re, ← Complex.ofReal_pow,integral_complex_ofReal] at h
  exact_mod_cast h

private lemma var_ofFn {n : ℕ} (a : Fin n→ℂ) :
    variance (weights (List.ofFn a)) = ∑ i, ‖a i‖^2 := by
  induction n with
  | zero => simp [variance,weights]
  | succ n h =>
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    change ‖a 0‖^2 + variance (weights (List.ofFn (fun i : Fin n => a i.succ))) = _
    rw [h]

private lemma coll_ofFn {n : ℕ} (a : Fin n→ℂ) :
    collision (weights (List.ofFn a)) = ∑ i, ‖a i‖^4 := by
  induction n with
  | zero => simp [collision,weights]
  | succ n h =>
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    change (‖a 0‖^2)^2 + collision (weights (List.ofFn (fun i : Fin n => a i.succ))) = _
    rw [h,←pow_mul]

/-- For every real projection of the actual short-prime coefficient vector,
all fixed even moments on the iid Haar phase model have their Gaussian value. -/
theorem actual_projected_even {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (u : Fin J → ℝ) (k : ℕ) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), model (projected χ u T) x^(2*k))
      atTop (𝓝 (((2*k).choose k:ℝ) / 2^(2*k) * (k.factorial * (2 * ∑ j, u j^2)^k))) := by
  let w := fun T => weights (List.ofFn (projected χ u T))
  let V := 2 * ∑ j, u j ^ 2
  have hv : Tendsto (fun T => variance (w T)) atTop (𝓝 V) := by
    have h := (projected_variance χ hi u).const_mul 2
    convert h using 1
    funext T
    rw [var_ofFn]
    rw [← Finset.sum_div]
    ring
  have hc : Tendsto (fun T => collision (w T)) atTop (𝓝 0) := by
    simpa only [w,coll_ofFn] using projected_fourth_collision χ hi u
  have hb : Tendsto (fun T => balanced (w T) k) atTop (𝓝 (V^k)) := by
    have h0 := (hc.mul_const ((2:ℝ)^k)).mul ((hv.const_add 1).pow k)
    have lower := (hv.pow k).sub h0
    simp only [zero_mul,sub_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower (hv.pow k)
    · intro T
      have h := balanced_collision (w T) k
      dsimp only
      linarith only [h]
    · exact fun T => (balanced_bounds (w T) k).2
  simpa only [haar_even,w] using (hb.const_mul (k.factorial:ℝ)).const_mul
    (((2*k).choose k:ℝ)/2^(2*k))

set_option backward.isDefEq.respectTransparency false in
theorem actual_projected_gaussian {q J : ℕ} [NeZero q]
    (χ : Fin J → DirichletCharacter ℂ q) (hi : Function.Injective χ) (u : Fin J → ℝ) (m : ℕ) :
    Tendsto (fun T : ℝ => ∫ x : UnitAddTorus (Fin (count T)), model (projected χ u T) x^m)
      atTop (𝓝 (∫ x : ℝ, x^m ∂(ProbabilityTheory.gaussianReal 0 ⟨∑ j, u j^2, by positivity⟩))) := by
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨k,hk⟩ := he
    rw [show m=2*k by omega,SelectedEnergy.W2GaussianMoments.even_moment ⟨∑ j, u j^2, by positivity⟩ k]
    change Tendsto _ atTop (𝓝 (((2*k).choose k:ℝ) / 2^(2*k) * k.factorial * (2 * ∑ j, u j^2)^k))
    simpa only [mul_assoc] using actual_projected_even χ hi u k
  · obtain ⟨k,hk⟩ := ho
    rw [show m=2*k+1 by omega,SelectedEnergy.W2GaussianMoments.odd_moment ⟨∑ j, u j^2, by positivity⟩ k]
    simpa only [haar_odd] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))

end W2Circle
