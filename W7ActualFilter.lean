module

public import W7GridRate
public import W7LogBounds

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Set MeasureTheory Filter SelectedEnergy.Analytic W2Selection W2Coeff W7Analytic
namespace W7Filter
variable {q J : ℕ} [NeZero q]

def Yplus (d : Family q J) (T : ℝ) (j : Fin J) := shifted (d.χ j) T
abbrev keptPlus (d : Family q J) (T R : ℝ) := remaining d (Yplus d T) T R
abbrev lostPlus (d : Family q J) (T R : ℝ) := discarded d (Yplus d T) T R

/-- The two constants are independent of R. The grid width is fixed before the height limit. -/
theorem actual_discard_rate (d : Family q J) (grh : ComponentGRH d) :
    ∃ E H : ℝ, ∀ R : ℝ, 0<R → ∀ᶠ T : ℝ in atTop, ((lostPlus d T R).card:ℝ)/V T ≤
      (4*((J:ℝ)*E)/R)*W T^(-(5/16:ℝ)) + (4*((J:ℝ)*H))*W T^(-(7/16:ℝ)) := by
  obtain ⟨E,hE⟩ := shifted_proxy d grh
  obtain ⟨H,hH⟩ := R3_family d grh
  refine ⟨E,H,fun R hr => grid_rate d (Yplus d) hr ?_ ?_⟩
  · filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1,hE] with T hx he j
    have cy : Continuous (shifted (d.χ j) T) := continuous_iff_continuousAt.mpr
      (fun v => (shifted_deriv d grh j hx v).continuousAt)
    have cu : Continuous (proxy (d.χ j) T) := continuous_iff_continuousAt.mpr
      (fun v => (short_hasDerivAt _ T _ _ v).continuousAt)
    exact ⟨(cy.sub cu).abs.integrableOn_Ioc,he j⟩
  · filter_upwards [W2Scales.X_atTop.eventually_gt_atTop 1,hH] with T hx hh j
    exact ⟨(shifted_deriv_cont d grh j hx).abs.integrableOn_Ioc,hh j⟩

theorem actual_discard_vanish (d : Family q J) (grh : ComponentGRH d) {R : ℝ} (hr : 0<R) :
    Tendsto (fun T : ℝ => ((lostPlus d T R).card:ℝ)/V T) atTop (𝓝 0) := by
  obtain ⟨E,H,h⟩ := actual_discard_rate d grh
  exact grid_vanish d (Yplus d) (h R hr)

/-- Endpoint-closed R4 for each member of the actual twice-filtered set. -/
theorem R4 (d : Family q J) (grh : ComponentGRH d) {T R : ℝ} (hx : 1<X T)
    {b : ℕ} (hb : b ∈ keptPlus d T R) :
    ∀ v ∈ Icc (W4Blocks.left d T R b) (W4Blocks.left d T R b+R), ∀ j,
      |shifted (d.χ j) T v-proxy (d.χ j) T v| ≤ 3*eps T/2 := by
  apply remaining_error d (Yplus d T) hb
  · exact fun j x _ => (shifted_deriv d grh j hx x).differentiableAt
  · exact fun j => (shifted_deriv_cont d grh j hx).integrableOn_Ioc

/-- R5: same-list loss is o(V) if the original unfiltered retained array costs O(V). -/
theorem R5 (d : Family q J) (grh : ComponentGRH d) (j₀ : Fin J) (k : ℝ → ℝ)
    (hk : ContinuousAt k 0) (hk0 : k 0=1) (hn : ∀ x, 0≤k x) {R C : ℝ} (hr : 0<R) (hC : 0≤C)
    (hcost : ∀ᶠ T : ℝ in atTop, (∑ b ∈ W4Blocks.keptIndices d T R,
      W4Row.pairCost (W4Clusters.slots d j₀ T R b) k (cT T)) ≤ C*V T) :
    Tendsto (fun T : ℝ => (∑ b ∈ lostPlus d T R, ((W4Clusters.slots d j₀ T R b).length:ℝ))/V T)
      atTop (𝓝 0) := by
  exact loss_vanish d j₀ k hk hk0 hn R _ _ (.of_forall fun _ => Finset.sdiff_subset)
    hC hcost (actual_discard_vanish d grh hr)

end W7Filter
