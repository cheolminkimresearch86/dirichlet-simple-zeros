module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import SelectedAnalysis.W2Polarization

@[expose] public section

noncomputable section
open Set Filter MeasureTheory UnitAddTorus AddCircle
open scoped Topology BigOperators BoundedContinuousFunction
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace W2TorusWeak
abbrev X (J : ℕ) := Fin J→ℝ
abbrev Tor (J : ℕ) := UnitAddTorus (Fin J)

def tor {J : ℕ} (s : ℝ) (x : X J) (i : Fin J) : UnitAddCircle := (s*x i:ℝ)
def decode {J : ℕ} (s : ℝ) (z : Tor J) (i : Fin J) : ℝ :=
  Real.arcsin ((fourier (1:ℤ) (z i)).im) / (2*Real.pi*s)

theorem tor_cont {J : ℕ} (s : ℝ) : Continuous (tor (J:=J) s) := by
  apply continuous_pi; intro i
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_apply i))

theorem decode_cont {J : ℕ} (s : ℝ) : Continuous (decode (J:=J) s) := by
  apply continuous_pi; intro i
  exact (Real.continuous_arcsin.comp (Complex.continuous_im.comp
    ((fourier (T:=1) (1:ℤ)).continuous.comp (continuous_apply i)))).div_const _

theorem decode_tor {J : ℕ} {R : ℝ} (hR : 0<R) {x : X J} (hx : x ∈ Metric.closedBall 0 R) :
    decode (4*R)⁻¹ (tor (4*R)⁻¹ x) = x := by
  funext i
  have hxi := (pi_norm_le_iff_of_nonneg hR.le).mp (by simpa [Metric.mem_closedBall] using hx) i
  rw [Real.norm_eq_abs,abs_le] at hxi
  let θ := 2*Real.pi*((4*R)⁻¹*x i)
  have he : (fourier (1:ℤ) (tor (4*R)⁻¹ x i)) = Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [tor,fourier_coe_apply]; dsimp [θ]; push_cast; ring_nf
  have hθ : -(Real.pi/2)≤θ ∧ θ≤Real.pi/2 := by
    have eq : θ = (Real.pi/2)*(x i/R) := by dsimp [θ]; field_simp <;> ring
    rw [eq]
    have h := (abs_le.mpr hxi)
    have q : |x i / R| ≤ 1 := by rwa [abs_div,abs_of_pos hR,div_le_one hR]
    rcases abs_le.mp q with ⟨hl,hu⟩
    constructor <;> nlinarith [mul_nonneg Real.pi_pos.le (show 0≤x i/R+1 by linarith),
      mul_nonneg Real.pi_pos.le (show 0≤1-x i/R by linarith)]
  rw [decode,he,Complex.exp_ofReal_mul_I_im,Real.arcsin_sin hθ.1 hθ.2]
  dsimp [θ]; field_simp [hR.ne',Real.pi_ne_zero]

def oscill {J : ℕ} (u x : X J) : ℂ := Complex.exp ((W2Polarization.projection u x:ℂ)*Complex.I)

theorem tor_monomial {J : ℕ} (n : Fin J→ℤ) (s : ℝ) (x : X J) :
    mFourier n (tor s x) = oscill (fun i => 2*Real.pi*n i*s) x := by
  dsimp only [mFourier,ContinuousMap.coe_mk,tor,oscill,W2Polarization.projection]
  simp_rw [fourier_coe_apply]
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def test {J : ℕ} (s : ℝ) (m : FiniteMeasure (X J)) (g : C(Tor J,ℂ)) : ℂ :=
  ∫ x, g (tor s x) ∂(m:Measure (X J))

theorem test_integrable {J : ℕ} (s : ℝ) (m : FiniteMeasure (X J)) (g : C(Tor J,ℂ)) :
    Integrable (fun x => g (tor s x)) (m:Measure (X J)) :=
  (integrable_const ‖g‖).mono' (g.continuous.comp (tor_cont s)).aestronglyMeasurable
    (Eventually.of_forall fun x => g.norm_coe_le_norm _)

theorem test_dist {J : ℕ} (s : ℝ) (m : FiniteMeasure (X J)) (g f : C(Tor J,ℂ)) :
    dist (test s m g) (test s m f) ≤ dist g f * (m:Measure (X J)).real univ := by
  rw [dist_eq_norm,dist_eq_norm,test,test,←integral_sub (test_integrable s m g) (test_integrable s m f)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => (g-f).norm_coe_le_norm _)

theorem torus_tests {J : ℕ} (ms : ℝ→FiniteMeasure (X J)) (m : FiniteMeasure (X J))
    (M : ℝ) (hM : 0<M) (hbound : ∀ᶠ T in atTop, (ms T:Measure (X J)).real univ ≤ M)
    (hm : (m:Measure (X J)).real univ ≤ M)
    (hchar : ∀ u : X J, Tendsto (fun T => ∫ x, oscill u x ∂(ms T:Measure (X J))) atTop
      (𝓝 (∫ x,oscill u x ∂(m:Measure (X J)))))
    (s : ℝ) (f : C(Tor J,ℂ)) : Tendsto (fun T => test s (ms T) f) atTop (𝓝 (test s m f)) := by
  let S := Submodule.span ℂ (range (mFourier (d:=Fin J)))
  have onSpan : ∀ g ∈ S, Tendsto (fun T => test s (ms T) g) atTop (𝓝 (test s m g)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g he =>
      obtain ⟨n,rfl⟩ := he
      simp only [test,tor_monomial]
      exact hchar _
    | zero => simp [test]
    | add x y _ _ hx hy =>
      simpa only [test,ContinuousMap.add_apply,integral_add (test_integrable _ _ _) (test_integrable _ _ _)] using hx.add hy
    | smul c g _ hg =>
      simpa only [test,ContinuousMap.smul_apply,Pi.smul_apply,smul_eq_mul,integral_const_mul] using hg.const_mul c
  have hmem : f ∈ closure (S:Set C(Tor J,ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]; trivial
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hmem (ε/(4*M)) (by positivity)
  have hd : dist f g * M < ε/4 := by
    have h := (lt_div_iff₀ (show 0<4*M by positivity)).mp hfg; linarith
  filter_upwards [hbound,Metric.tendsto_nhds.mp (onSpan g hg) (ε/4) (by positivity)] with T hT hmiddle
  have hl := (test_dist s (ms T) f g).trans (mul_le_mul_of_nonneg_left hT (dist_nonneg))
  have hr := (test_dist s m g f).trans (mul_le_mul_of_nonneg_left hm (dist_nonneg))
  rw [dist_comm g f] at hr
  linarith [dist_triangle4 (test s (ms T) f) (test s (ms T) g) (test s m g) (test s m f)]

def folded {J : ℕ} (s : ℝ) (f : X J →ᵇ ℂ) : C(Tor J,ℂ) :=
  ⟨fun z => f (decode s z),f.continuous.comp (decode_cont s)⟩

theorem folded_error {J : ℕ} {R : ℝ} (hR : 0<R) (m : FiniteMeasure (X J)) (f : X J →ᵇ ℂ) :
    dist (∫ x, f x ∂(m:Measure (X J))) (test (4*R)⁻¹ m (folded (4*R)⁻¹ f)) ≤
      2*‖f‖*(m:Measure (X J)).real (Metric.closedBall 0 R)ᶜ := by
  let s := (4*R)⁻¹
  let g := folded s f
  let e := fun x => f x - g (tor s x)
  have hf : Integrable (fun x => f x) (m:Measure (X J)) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)
  have hE : Integrable e (m:Measure (X J)) :=
    hf.sub (test_integrable s m g)
  have hz : (∫ x in Metric.closedBall 0 R, e x ∂(m:Measure (X J))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      change f x - f (decode (4*R)⁻¹ (tor (4*R)⁻¹ x)) = 0
      rw [decode_tor hR hx,sub_self]
  have hcomp := integral_add_compl (s:=Metric.closedBall (0:X J) R) Metric.isClosed_closedBall.measurableSet hE
  rw [hz,zero_add] at hcomp
  rw [dist_eq_norm,test,←integral_sub hf (test_integrable s m g)]
  change ‖∫ x, e x ∂(m:Measure (X J))‖ ≤ _
  rw [←hcomp]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro x _
  exact (norm_sub_le _ _).trans (by dsimp only [g,folded,ContinuousMap.coe_mk]; linarith [f.norm_coe_le_norm x,f.norm_coe_le_norm (decode s (tor s x))])

/-- Weak convergence of finite positive laws on a real finite-dimensional
space from pointwise directional characteristic convergence and uniform compact
tails. The compact torus approximation avoids subsequential extraction. -/
theorem weak_of_char {J : ℕ} (ms : ℝ → FiniteMeasure (X J)) (m : FiniteMeasure (X J))
    (hchar : ∀ u : X J, Tendsto (fun T => ∫ x, oscill u x ∂(ms T:Measure (X J))) atTop
      (𝓝 (∫ x,oscill u x ∂(m:Measure (X J)))))
    (htail : ∀ ε : ℝ, 0<ε → ∃ R>0, (∀ᶠ T : ℝ in atTop,
      (ms T:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε) ∧
      (m:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε) :
    Tendsto ms atTop (𝓝 m) := by
  have hmass := Complex.continuous_re.continuousAt.tendsto.comp (hchar 0)
  simp [oscill,W2Polarization.projection,Complex.real_smul] at hmass
  let M := (m:Measure (X J)).real univ + 1
  have hM : 0<M := by dsimp [M]; positivity
  have hm : (m:Measure (X J)).real univ < M := by dsimp [M]; linarith
  apply (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := 2*‖f‖ + 1
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨R,hR,hRB,hRm⟩ := htail (ε/(4*A)) (by positivity)
  let s := (4*R)⁻¹
  have hh := torus_tests ms m M hM (hmass.eventually_le_const hm) hm.le hchar s (folded s f)
  filter_upwards [hRB,Metric.tendsto_nhds.mp hh (ε/4) (by positivity)] with T hT hm'
  have E (ν : FiniteMeasure (X J)) (hv : (ν:Measure (X J)).real (Metric.closedBall 0 R)ᶜ ≤ ε/(4*A)) :
      dist (∫ x, f x ∂(ν:Measure (X J))) (test s ν (folded s f)) ≤ ε/4 := by
    refine (folded_error hR ν f).trans ?_
    have h0 : 0≤2*‖f‖ := by positivity
    calc
      _ ≤ A*(ε/(4*A)) := mul_le_mul (show 2*‖f‖≤A by dsimp [A]; linarith) hv (by positivity) hA.le
      _ = ε/4 := by field_simp <;> ring
  have hl := E (ms T) hT
  have hr := E m hRm
  rw [dist_comm] at hr
  linarith [dist_triangle4 (∫ x, f x ∂(ms T:Measure (X J))) (test s (ms T) (folded s f))
    (test s m (folded s f)) (∫ x, f x ∂(m:Measure (X J)))]

end W2TorusWeak
