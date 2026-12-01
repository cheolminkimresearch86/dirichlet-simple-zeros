module

public import SelectedAnalysis.W2MomentsSquare

public section
noncomputable section
namespace W2Moments
theorem avg_six (T : ℝ) (d : ℂ) (f g h k : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    avg T T (fun t => d^2*f t - 2*d*g t - 2*d*star (g t) + h t + star (h t) + 2*k t) =
    d^2*avg T T f - 2*d*avg T T g - 2*d*star (avg T T g) + avg T T h + star (avg T T h) + 2*avg T T k := by
  let a := fun t => d^2*f t
  let b := fun t => 2*d*g t
  let c := fun t => 2*d*star (g t)
  let e := fun t => star (h t)
  let v := fun t => 2*k t
  have ha : Continuous a := continuous_const.mul hf
  have hb : Continuous b := continuous_const.mul hg
  have hc : Continuous c := continuous_const.mul hg.star
  have he : Continuous e := hh.star
  have hv : Continuous v := continuous_const.mul hk
  have h₁ := avg_sub T T ha hb
  have h₂ := avg_sub T T (ha.sub hb) hc
  have h₃ := avg_add T T ((ha.sub hb).sub hc) hh
  have h₄ := avg_add T T (((ha.sub hb).sub hc).add hh) he
  have h₅ := avg_add T T ((((ha.sub hb).sub hc).add hh).add he) hv
  calc
    _ = _ := h₅
    _ = _ := congrArg (fun x => x + avg T T v) h₄
    _ = _ := congrArg (fun x => x + avg T T e + avg T T v) h₃
    _ = _ := congrArg (fun x => x + avg T T h + avg T T e + avg T T v) h₂
    _ = _ := congrArg (fun x => x - avg T T c + avg T T h + avg T T e + avg T T v) h₁
    _ = _ := by dsimp only [a,b,c,e,v]; simp only [avg_mul_const,avg_star]
end W2Moments
