module

public import SelectedAnalysis.W5FormulaLineLimit
public import SelectedAnalysis.W5ResidueContour
public import SelectedAnalysis.W5ComponentCount
public import SelectedAnalysis.W5SelbergFar

public section

noncomputable section
open Complex MeasureTheory Real Set Filter Topology W3Actual SelectedEnergy.Analytic W5Residue
open scoped BigOperators
namespace W5Formula
variable {q J : ℕ} [NeZero q]

theorem actual_zero_summable (d : Family q J) (j : Fin J) {k : ℝ→ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) : Summable (zeroTerm d j k) := by
  obtain ⟨C,hC,hu⟩ := W5ComponentCount.unit_count d j
  exact summable_zeroTerm_of_count d j (le_max_left 1 C) (W5Selberg.carrier_integer_count d j hC hu) hk hc

theorem horizontal_error_tendsto (a b : ℝ) (f : ℂ→ℂ) (hab : a≤b)
    {R : ℕ→ℝ} (hr : ∀ n : ℕ, (n:ℝ)+7≤R n) {C : ℝ} (hC : 0≤C)
    (h : ∀ n x y, (y=R n ∨ y= -R n) → a≤x → x≤b →
      ‖f ((x:ℂ)+y*I)‖ ≤ C*(Real.log ((q:ℝ)*((n:ℝ)+10)))^2/(1+(R n)^2)) :
    Tendsto (fun n => HIntegral f a b (R n)) atTop (𝓝 0) ∧
    Tendsto (fun n => HIntegral f a b (-R n)) atTop (𝓝 0) := by
  let X := fun n : ℕ => (n:ℝ)+10
  have ht : Tendsto X atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have htq : Tendsto (fun n => (q:ℝ)*X n) atTop atTop := ht.const_mul_atTop hq
  have hr0 : Tendsto (fun n => Real.log ((q:ℝ)*X n)/((q:ℝ)*X n)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htq
  let B := fun n => ((4*C*(q:ℝ)^2)*(b-a))*(Real.log ((q:ℝ)*X n)/((q:ℝ)*X n))^2
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (hr0.pow 2).const_mul ((4*C*(q:ℝ)^2)*(b-a))
  have aux (y : ℕ→ℝ) (hy : ∀ n, y n=R n ∨ y n= -R n) :
      Tendsto (fun n => HIntegral f a b (y n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hB
    have H : 0≤R n := by linarith [hr n,Nat.cast_nonneg (α:=ℝ) n]
    have hX : 0<X n := by dsimp [X]; positivity
    have hXR : X n ≤ 2*R n := by dsimp [X]; linarith [hr n,Nat.cast_nonneg (α:=ℝ) n]
    have hsq := pow_le_pow_left₀ hX.le hXR 2
    have hpt := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
      (C:=C*Real.log ((q:ℝ)*X n)^2/(1+(R n)^2))
      (fun x hx => h n x (y n) (hy n) (by rw [uIoc_of_le hab] at hx; exact hx.1.le) (by rw [uIoc_of_le hab] at hx; exact hx.2))
    dsimp [HIntegral]
    apply hpt.trans
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc
      _ ≤ (C*Real.log ((q:ℝ)*X n)^2*(4/(X n)^2))*(b-a) := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (sq_nonneg _))
        rw [←one_div,div_le_div_iff₀ (by positivity) (sq_pos_of_pos hX)]
        nlinarith only [hsq]
      _ = B n := by dsimp [B]; field_simp <;> ring
  exact ⟨aux R (fun _ => Or.inl rfl),aux (fun n => -R n) (fun _ => Or.inr rfl)⟩

theorem rectangle_limit (d : Family q J) (j : Fin J) {k : ℝ→ℂ} (hk : ContDiff ℝ 2 k)
    (hc : HasCompactSupport k) {R : ℕ→ℝ} (hr : Tendsto R atTop atTop)
    (Z : ℕ→Finset ℂ)
    (hZ : ∀ n z, z∈Z n ↔ z∈carrier d j ∧ -R n < z.im ∧ z.im < R n)
    (hrct : ∀ n, RectangleIntegral' (fun s => Hfn k s*logDeriv (completed (d.χ j)) s)
      (((1-5/4:ℝ):ℂ) - R n*I) (((5/4:ℝ):ℂ) + R n*I) =
      ∑ z ∈ Z n, ((analyticOrderAt (d.χ j).LFunction z).toNat : ℂ)*Hfn k z)
    (hedges : let f := fun s => Hfn k s*logDeriv (completed (d.χ j)) s
              Tendsto (fun n => HIntegral f (1-5/4) (5/4) (R n)) atTop (𝓝 0) ∧
              Tendsto (fun n => HIntegral f (1-5/4) (5/4) (-R n)) atTop (𝓝 0)) :
    contour (d.χ j) k (5/4) = ∑' z, zeroTerm d j k z := by
  classical
  let c : ℝ := 5/4
  let f := fun s => Hfn k s*logDeriv (completed (d.χ j)) s
  let S := fun n => (Z n).subtype (·∈carrier d j)
  have hs n (z : carrier d j) : z∈S n ↔ |z.val.im|<R n := by
    simp [S, hZ, z.property, abs_lt]
  have hsum := truncated_zeros_tendsto d j (actual_zero_summable d j hk hc) hr S hs
  have hsub n : ∑ z ∈ S n, zeroTerm d j k z = ∑ z ∈ Z n, ((analyticOrderAt (d.χ j).LFunction z).toNat : ℂ)*Hfn k z := by
    have eqn := Finset.sum_subtype_eq_sum_filter (s:=Z n) (p:=(·∈carrier d j))
      (fun z : ℂ => ((analyticOrderAt (d.χ j).LFunction z).toNat : ℂ)*Hfn k z)
    rw [Finset.filter_true_of_mem (fun z hz => ((hZ n z).mp hz).1)] at eqn
    exact eqn
  have hvertical := intervalIntegral_tendsto_integral (linePart_integrable d.conductor_gt_one
    (d.nonprincipal j) hk hc (c:=c) (by norm_num [c]) (by norm_num [c]))
    (tendsto_neg_atTop_atBot.comp hr) hr
  have hlim := ((hedges.2.sub hedges.1).const_mul (1/(2*Real.pi*I):ℂ)).add
    (hvertical.const_mul (1/(2*Real.pi):ℂ))
  simp only [sub_zero,mul_zero,zero_add] at hlim
  apply tendsto_nhds_unique _ hsum
  apply hlim.congr
  intro n
  rw [hsub,←hrct]
  have hfold := vertical_fold_integrals d j hk hc (c:=c) (by norm_num [c]) (R n)
  change _ = (1/(2*Real.pi*I):ℂ) • RectangleIntegral f (((1-c:ℝ):ℂ) - R n*I) ((c:ℂ) + R n*I)
  simp only [RectangleIntegral, Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,sub_zero,add_zero,Complex.sub_im,Complex.add_im,Complex.mul_I_im,
    zero_sub,zero_add,VIntegral,smul_eq_mul]
  change _ = _ * (_ - _ + I * _ - I * _)
  rw [show ∀ (a b u v:ℂ), a-b+I*u-I*v = a-b+I*(u-v) from fun _ _ _ _ => by ring]
  dsimp only [f]
  rw [hfold]
  dsimp only [c,Function.comp_apply,Pi.neg_apply]
  push_cast
  field_simp <;> ring_nf

end W5Formula
