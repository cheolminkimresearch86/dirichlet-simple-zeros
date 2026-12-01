module

public import SelectedAnalysis.W6Final

@[expose] public section

noncomputable section

open Filter Set Topology SelectedEnergy.Analytic W2Denominator W2CosineCost
namespace W7Limits

variable {q J : ℕ} [NeZero q]

def ratio (d : Family q J) (l r H : ℝ) : ℝ :=
  (simpleCount d H : ℝ) / (wholeCount d l r H : ℝ)

theorem simple_le_total (d : Family q J) (l r H : ℝ) (hs : FixedStrip d l r) :
    simpleCount d H ≤ wholeCount d l r H :=
  (Nat.le_add_right _ _).trans (finite_simple_bound d l r H hs.1 hs.2.1)

/-- Positions are distinct complex points and counted exactly once in (T,2T]. -/
theorem count_injection (d : Family q J) {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    (f : Fin m → ℂ) (hinj : Function.Injective f)
    (hf : ∀ i, f i ∈ simpleLocations d (2*T) ∧ T < (f i).im) :
    (m : ℝ) ≤ (simpleCount d (2*T) : ℝ) - (simpleCount d T : ℝ) := by
  classical
  let A := simpleLocations d T
  let B := simpleLocations d (2*T)
  have fin : B.Finite := ((finite_window_data d 0 1 _).2).subset (simple_subset_odd d _)
  have hsub : A ⊆ B := fun z h => ⟨h.1,h.2.1,by linarith [h.2.2.1],h.2.2.2⟩
  have hset : Set.range f ⊆ B \ A := by
    rintro z ⟨i,rfl⟩
    exact ⟨(hf i).1,fun h => ((hf i).2).not_ge h.2.2.1⟩
  have hcard := Set.ncard_le_ncard hset fin.sdiff
  rw [Set.ncard_range_of_injective hinj] at hcard
  simp only [Nat.card_fin] at hcard
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub fin
  have hnat : m + simpleCount d T ≤ simpleCount d (2*T) := by
    change m + A.ncard ≤ B.ncard
    omega
  exact (le_sub_iff_add_le).mpr (by exact_mod_cast hnat)

def Dyadic (d : Family q J) (b : ℝ) : Prop :=
  ∀ y < b, ∀ᶠ T : ℝ in atTop,
    y < ((simpleCount d (2*T) : ℝ) - (simpleCount d T : ℝ)) / scale T

theorem nonnegative_density (d : Family q J) {l r : ℝ} (hs : FixedStrip d l r) :
    0 ≤ liminf (ratio d l r) atTop :=
  le_liminf_of_le ((isCoboundedUnder_ge_of_le (atTop : Filter ℝ) (x := (1:ℝ))
    (f := ratio d l r) fun H => SelectedEnergy.Multiplicity.proportion_le_one
      (simple_le_total d l r H hs))) (.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem density_of_dyadic (d : Family q J) (hg : ComponentGRH d) {l r b : ℝ}
    (hs : FixedStrip d l r) (delta : Dyadic d b) :
    b ≤ liminf (ratio d l r) atTop := by
  by_cases hb : 0 < b
  swap
  · exact (le_of_not_gt hb).trans (nonnegative_density d hs)
  have hO := W2Dyadic.sum_windows (fun T => (simpleCount d T : ℝ))
    (fun _ => Nat.cast_nonneg _) hb delta
  obtain ⟨s,t,hst,hu⟩ := W5End.denominator q J d hg
  have hN := W3End.upper_transfer d hst hu l r
  have posN : ∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H := by
    filter_upwards [hO 0 hb,scale_eventually_pos] with H hp hscale
    have hx : 0 < (simpleCount d H : ℝ) := (div_pos_iff_of_pos_right hscale).mp hp
    exact (show 0 < simpleCount d H by exact_mod_cast hx).trans_le (simple_le_total d l r H hs)
  have htop : (atTop : Filter ℝ).IsCoboundedUnder (· ≥ ·) (ratio d l r) :=
    isCoboundedUnder_ge_of_le _ (x := (1:ℝ)) (fun H =>
      SelectedEnergy.Multiplicity.proportion_le_one (simple_le_total d l r H hs))
  have hbot : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) (ratio d l r) :=
    isBoundedUnder_of_eventually_ge (.of_forall (fun H =>
      (show 0 ≤ ratio d l r H from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  apply (le_liminf_iff htop hbot).mpr
  intro y hy
  by_cases hyp : 0 < y
  · let z := ((b/y)+1)/2
    have hz : 1 < z := by dsimp [z]; linarith [(one_lt_div hyp).mpr hy]
    have hyz : y*z < b := by
      have eqn : y*z = (b+y)/2 := by dsimp [z]; field_simp [hyp.ne']
      rw [eqn]; linarith
    filter_upwards [hO (y*z) hyz,hN z hz,scale_eventually_pos,posN] with H ho hn hscale hp
    apply (lt_div_iff₀ (show 0 < (wholeCount d l r H:ℝ) by exact_mod_cast hp)).mpr
    calc _ < y * (z * scale H) := mul_lt_mul_of_pos_left ((div_lt_iff₀ hscale).mp hn) hyp
         _ = (y*z)*scale H := (mul_assoc _ _ _).symm
         _ < _ := (lt_div_iff₀ hscale).mp ho
  · filter_upwards [hO 0 hb,scale_eventually_pos,posN] with H ho hscale hp
    exact (le_of_not_gt hyp).trans_lt (div_pos ((div_pos_iff_of_pos_right hscale).mp ho)
      (by exact_mod_cast hp))

abbrev N (d : Family q J) (j₀ : Fin J) (T R : ℝ) : ℕ :=
  SelectedEnergy.Finite.n (W4Clusters.layout d j₀ T R)
abbrev E (d : Family q J) (j₀ : Fin J) (k : ℝ → ℝ) (T R : ℝ) : ℝ :=
  ∑ j, W4WindowBudgets.componentEnergy d j₀ j k T R
abbrev B (d : Family q J) (j₀ : Fin J) (T R : ℝ) : ℕ :=
  (W4Clusters.layout d j₀ T R).length

/-- One fixed R precedes the universal tail of real heights. All three quantities are
those of the original data-dependent retained grid, with the original winner. -/
def Budgets (d : Family q J) (j₀ : Fin J) (k : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ T : ℝ in atTop,
    (1-ε)*scale T ≤ (N d j₀ T R : ℝ) ∧ E d j₀ k T R ≤ (C+ε)*scale T ∧
    (B d j₀ T R : ℝ) ≤ ε*scale T

theorem cosine_budgets (d : Family q J) (hg : ComponentGRH d) (j₀ : Fin J)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Budgets d j₀ (W4Cos.pair a) (A a+W2CosineCost.B a) := by
  cases J with
  | zero => exact Fin.elim0 j₀
  | succ n =>
    intro ε hε
    obtain ⟨U,shift⟩ := W5Shift.shift_input q (n+1) d hg
    obtain ⟨S,selberg⟩ := W5End.selberg q (n+1) d hg
    have ef := W5End.formula q (n+1) d hg
    have count := W4A7.total d hg j₀ ef shift selberg hε
    have en := W4LimitAlgebra.sum_of_component_sqrt
      (fun j T R => W4WindowBudgets.componentEnergy d j₀ j (W4Cos.pair a) T R)
      (W4LimitAlgebra.cosine_cost_nonneg ha.1)
      (fun j δ hδ => W4EnergyBudget.component_upper d hg j₀ j (ef j) shift selberg ha.1 ha.2 hδ) hε
    obtain ⟨R,hR,heR,tail⟩ := W4LimitAlgebra.fix_scales hε count en
    have hr : 0<R := by linarith
    refine ⟨R,hr,?_⟩
    filter_upwards [tail,W4Blocks.V_infty.eventually_ge_atTop R] with T h hv
    rw [← W4LimitAlgebra.scale_eq T]
    exact ⟨(W4Regroup.layout_count d j₀ T hr).symm ▸ h.1,h.2,
      W4LimitAlgebra.card_budget (hr.le.trans hv) hr hε heR
        (W4Clusters.actual_length_bound d j₀ T R hr hv)⟩

end W7Limits
