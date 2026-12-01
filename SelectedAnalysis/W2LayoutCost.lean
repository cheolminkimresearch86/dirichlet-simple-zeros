module

public import SelectedAnalysis.W2Completion
public import SelectedAnalysis.W2CostTransfer

@[expose] public section

noncomputable section
open Set Filter Topology W2Blocks W2Completion W2Denominator W2CosineCost
open SelectedEnergy.Finite SelectedEnergy.Analytic SelectedAnalysis SelectedAnalysis.V3Finite
namespace W2LayoutCost
variable {q J : ℕ} [NeZero q]

/-- All hypotheses describe the actual retained geometric data, independently of the
resulting odd count. The kernel is chosen once per fixed bandwidth. -/
structure Window (d : Family q J) (T : ℝ) (K : ℝ → ℝ) where
  bs : Layout
  ord : ℕ → ℕ → ℝ
  winner : ℕ → Fin J
  small : SelectedEnergy.RealTransfer.gaps (fun b r => W2Coeff.cT T * ord b r) (tau T) 0 bs
  left : Fin (internal bs) → ℝ
  right : Fin (internal bs) → ℝ
  ordered : ∀ i, left i < right i
  inside : ∀ i, T ≤ left i ∧ right i ≤ 2*T
  disjoint : Pairwise fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))
  listed : ∀ i, ∀ z ∈ clusterZeros bs ord i, z ∈ Ioo (left i) (right i)
  complete : ∀ i t, t ∈ Ioo (left i) (right i) →
    ((DirichletCharacter.differentiable_LFunction (d.nonprincipal (winner (tag bs i).block))).analyticAt (crit t)).order =
      (CarrierParity.multiplicity t (clusterZeros bs ord i) : ℕ∞)
  dominance : ∀ i, ∀ t ∈ ({left i,right i} : Set ℝ),
    (∑ j ∈ Finset.univ.erase (winner (tag bs i).block), ‖component d j (crit t)‖) <
      ‖component d (winner (tag bs i).block) (crit t)‖

def pairEnergy {d : Family q J} {T : ℝ} {K : ℝ→ℝ} (w : Window d T K) :=
  SelectedEnergy.RealTransfer.energy (fun b i j => K (W2Coeff.cT T*w.ord b i-W2Coeff.cT T*w.ord b j)) 0 w.bs

theorem finite_cost {d : Family q J} {T c ε : ℝ} {K : ℝ→ℝ} (w : Window d T K)
    (hT : 0≤T) (h0 : K 0=1) (hnn : ∀t, 0≤K t) (hc : Continuous K)
    (hn : (1-ε)*scale T ≤ (n w.bs : ℝ)) (he : pairEnergy w ≤ (c+ε)*scale T)
    (hb : (w.bs.length:ℝ) ≤ ε*scale T) (hp : 2*(P w.bs:ℝ)*kernelErr K (tau T) ≤ ε*scale T) :
    (2-c-6*ε)*scale T ≤ (oddCount d (2*T):ℝ)-(oddCount d T:ℝ) := by
  have h := dyadic_with_completion d T hT w.bs w.ord w.winner K h0 hnn hc w.small
    w.left w.right w.ordered w.inside w.disjoint w.listed w.complete w.dominance
  change 2*(n w.bs:ℝ)-pairEnergy w-2*(w.bs.length:ℝ)-2*(P w.bs:ℝ)*kernelErr K (tau T) ≤ _ at h
  linarith only [h,hn,he,hb,hp]

/-- Reduction of the original asymptotic ratio to one set of explicit, same-layout
geometric and arithmetic obligations per fixed bandwidth, plus the denominator bound. -/
theorem family_from_layouts (d : Family q J) (l r : ℝ) (hl : l<1/2) (hr : 1/2<r)
    (supply : ∀ a ∈ Ioo (0:ℝ) 1, ∃ K : ℝ → ℝ, K 0=1 ∧ (∀t, 0≤K t) ∧ Continuous K ∧
      ∀ ε>0, ∀ᶠ T : ℝ in atTop, ∃ w : Window d T K,
        (1-ε)*scale T ≤ (n w.bs:ℝ) ∧ pairEnergy w ≤ (A a+B a+ε)*scale T ∧
        (w.bs.length:ℝ) ≤ ε*scale T ∧ 2*(P w.bs:ℝ)*kernelErr K (tau T) ≤ ε*scale T)
    (hupper : ∀ z>1, ∀ᶠ H : ℝ in atTop, (wholeCount d l r H:ℝ)/scale H < z) :
    (∀ᶠ H : ℝ in atTop, 0 < wholeCount d l r H) ∧ bStar ≤ liminf (oddProportion d l r) atTop := by
  apply W2CostTransfer.from_fixed_band_counts d l r hl hr _ hupper
  intro a ha y hy
  rcases supply a ha with ⟨K,h0,hnn,hc,h⟩
  let ε := (2-(A a+B a)-y)/7
  have hε : 0<ε := by dsimp [ε]; linarith
  filter_upwards [h ε hε,scale_eventually_pos,eventually_ge_atTop (0:ℝ)] with T hw hV hT
  rcases hw with ⟨w,hn,he,hb,hp⟩
  apply (lt_div_iff₀ hV).mpr
  exact (mul_lt_mul_of_pos_right (show y < 2-(A a+B a)-6*ε by dsimp [ε]; linarith) hV).trans_le
    (finite_cost w hT h0 hnn hc hn he hb hp)
end W2LayoutCost
