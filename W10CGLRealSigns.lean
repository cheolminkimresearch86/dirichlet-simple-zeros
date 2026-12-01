module

public import W10CGLPencil
public import W10CGLSignQL
public import W10CGLSignQU
public import W10CGLSignP

public section

noncomputable section
open W8Bernstein Real MeasureTheory
namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem P_pos (x : ℝ) (hx : 0 ≤ x) : 0 < P x :=
  div_pos (P_positive x hx) (by norm_num [PDen])

theorem Q_pos (x : ℝ) (hx : 0 ≤ x) : 0 < Q x := by
  have hL : QLpoint ≤ cutoff := by
    rw [QLvalue]; unfold cutoff
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [W8Cost.pi_machin_lower]
  have hU : cutoff ≤ QUpoint := by
    rw [QUvalue]; unfold cutoff
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [piUpper]
  by_cases hq : 0 ≤ Qp x
  · have hp := div_pos (QL_positive x hx) (show 0 < (QLDen : ℝ) by norm_num [QLDen])
    rw [QLspec] at hp
    exact lt_of_lt_of_le hp (sub_le_sub_right (mul_le_mul_of_nonneg_right hL hq) _)
  · have hp := div_pos (QU_positive x hx) (show 0 < (QUDen : ℝ) by norm_num [QUDen])
    rw [QUspec] at hp
    exact lt_of_lt_of_le hp (sub_le_sub_right (mul_le_mul_of_nonpos_right hU (le_of_not_ge hq)) _)

end W10CGL
