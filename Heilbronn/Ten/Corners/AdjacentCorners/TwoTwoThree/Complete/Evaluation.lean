module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Bounds
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Tables

/-!
# Evaluating the final rows on the actual labels
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Cert Cert.Expr Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

/-- The five coordinates that vary across the nine boxes. -/
structure BoxBounds {Q : Fin 10 → Point} (W : Witness Q) (i : Fin 9) : Prop where
  left : W.l ≤ (box i 1).2
  contact : W.F.2 ≤ (box i 5).2
  right : (box i 8).1 ≤ W.X.1
  horizontal : (box i 10).1 ≤ W.Y.1 ∧ W.Y.1 ≤ (box i 10).2
  vertical : (box i 11).1 ≤ W.Y.2 ∧ W.Y.2 ≤ (box i 11).2

namespace Witness

variable {Q : Fin 10 → Point} (W : Witness Q)

def raw : Fin 12 → ℝ :=
  ![W.b, W.l, W.H.1, W.H.2, W.F.1, W.F.2, W.P.1, W.P.2, W.X.1, W.X.2, W.Y.1, W.Y.2]

theorem box_A : BoxBounds W 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Complete.box]; linarith only [W.box.left.2]
  · norm_num [Complete.box]; linarith only [W.box.f_y.2]
  · norm_num [Complete.box]; exact W.placement.horizontal.le
  · norm_num [Complete.box]; exact ⟨W.central_box.1, W.central_box.2.1⟩
  · norm_num [Complete.box]; exact W.central_box.2.2

theorem raw_bounds {i : Fin 9} (h : BoxBounds W i) :
    ∀ j : Fin 12, (Complete.box i j).1 ≤ W.raw j ∧ W.raw j ≤ (Complete.box i j).2 := by
  intro j
  fin_cases j
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact W.box.bottom
  · refine ⟨?_, h.left⟩
    norm_num [raw, Complete.box]
    linarith only [W.box.left.1]
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact ⟨by linarith only [W.box.h_x.1], by linarith only [W.box.h_x.2]⟩
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact W.box.h_y
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact W.box.f_x
  · refine ⟨?_, h.contact⟩
    norm_num [raw, Complete.box]
    linarith only [W.box.f_y.1]
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact ⟨W.box.p_x.1, by linarith only [W.box.p_x.2]⟩
  · norm_num [raw, Complete.box, TwoTwoThree.box, Fin.ofNat]
    exact W.box.p_y
  · refine ⟨h.right, ?_⟩
    norm_num [raw, Complete.box]
    exact W.box.x_x.2
  · norm_num [raw, Complete.box]
    exact ⟨W.placement.height.le, W.box.x_y.2⟩
  · exact h.horizontal
  · exact h.vertical

private theorem box_width (region : Fin 9) (i : Fin 12) : (Complete.box region i).1 < (Complete.box region i).2 := by
  fin_cases region <;> fin_cases i <;> decide +kernel

/-- Evaluating an affine coordinate on the rescaled actual configuration. -/
def unitCoordinates (region : Fin 9) (i : ℕ) : ℝ :=
  if h : i < 12 then
    let j : Fin 12 := ⟨i, h⟩
    (W.raw j - (Complete.box region j).1) / ((Complete.box region j).2 - (Complete.box region j).1 : ℝ)
  else 0

theorem unit_mem {region : Fin 9} (h : BoxBounds W region) :
    ∀ i, 0 ≤ W.unitCoordinates region i ∧ W.unitCoordinates region i ≤ 1 := by
  intro i
  unfold unitCoordinates
  split
  · rename_i hi
    let j : Fin 12 := ⟨i, hi⟩
    have hb : 0 < ((Complete.box region j).2 : ℝ) - (Complete.box region j).1 :=
      sub_pos.mpr (by exact_mod_cast box_width region j)
    have hz := W.raw_bounds h j
    exact ⟨div_nonneg (sub_nonneg.mpr hz.1) hb.le, (div_le_iff₀ hb).mpr (by linarith only [hz.2])⟩
  · norm_num

@[simp] theorem eval_coord (region : Fin 9) (i : Fin 12) :
    (Complete.coord region i).eval (W.unitCoordinates region) = W.raw i := by
  have hd : (((Complete.box region i).2 : ℝ) - (Complete.box region i).1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast box_width region i)).ne'
  simp only [Complete.coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

private theorem eval_point (region : Fin 9) (i : Fin 9) :
    ((point region i).1.eval (W.unitCoordinates region),
      (point region i).2.eval (W.unitCoordinates region)) = W.vertex i := by
  fin_cases i <;> ext <;>
    simp [Complete.point, raw, W.v0, W.v1, W.v2, W.v3, W.v4, W.v5, W.v6, W.v7, W.v8, E, B,
      ptB, ptC, ptD, ptE]

theorem eval_tri (region : Fin 9) (i j k : Fin 9) :
    (tri region i j k).eval (W.unitCoordinates region) = sarea (W.vertex i) (W.vertex j) (W.vertex k) := by
  simp only [tri, eval_esarea, eval_point]

/-- The actual signed clearance asserted by a table factor. -/
def validTriangle (positive : Bool) (i j k : Fin 9) (s : ℚ) : Prop :=
  (s : ℝ) * σ ≤ if positive then sarea (W.vertex i) (W.vertex j) (W.vertex k)
    else -sarea (W.vertex i) (W.vertex j) (W.vertex k)

theorem valid_pos (i j k : Fin 9) (h : 0 < sarea (W.vertex i) (W.vertex j) (W.vertex k)) :
    W.validTriangle true i j k 1 := by
  simpa only [validTriangle, Rat.cast_one, one_mul, ite_true] using W.triangle_floor i j k h

theorem valid_neg (i j k : Fin 9) (h : sarea (W.vertex i) (W.vertex j) (W.vertex k) < 0) :
    W.validTriangle false i j k 1 := by
  have hp := W.valid_pos j i k (by rw [sarea_swap₁₂]; exact neg_pos.mpr h)
  simp only [validTriangle, Rat.cast_one, one_mul, ite_true, Bool.false_eq_true, ite_false] at hp ⊢
  rw [sarea_swap₁₂ (W.vertex i) (W.vertex j)] at hp
  exact hp

theorem eval_tri_nonneg (r : Fin 9) (s : Bool) (i j k : Fin 9) (q : ℚ)
    (h : W.validTriangle s i j k q) :
    0 ≤ (triFactor r s i j k q).eval (W.unitCoordinates r) := by
  cases s <;> simp only [triFactor, validTriangle, Bool.false_eq_true, ↓reduceIte, eval_minus, eval_zero,
    eval_k, eval_tri, zero_sub, Rat.cast_mul] at h ⊢ <;>
    norm_num [threshold] <;> exact h

theorem affine_nonneg {region : Fin 9} (h : BoxBounds W region)
    (i : ℕ) (g : i = 37 → 2 * σ ≤ W.Y.2 - W.X.2) :
    0 ≤ (affineFactor region i).eval (W.unitCoordinates region) := by
  have hb := W.raw_bounds h
  by_cases hi : i < 24
  · by_cases par : i % 2 = 0
    · simp only [affineFactor, dite_eq_left hi, ite_eq_left par, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (hb _).1
    · simp only [affineFactor, dite_eq_left hi, ite_eq_right par, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (hb _).2
  · rw [not_lt] at hi
    rcases lt_or_ge i 38 with hlt | hge
    · interval_cases i <;> norm_num [affineFactor, threshold, raw]
      all_goals first
        | linarith only [W.box.left.2, W.box.h_y.2, W.box.f_y.2, W.box.p_y.2, W.box.x_y.2,
            W.placement.gap, W.box.p_diagonal, W.box.h_edge, W.box.h_gap, W.box.f_gap, W.box.x_gap,
            W.top_clearance]
        | linarith only [g rfl]
    · have e : affineFactor region i = 0 := by
        unfold affineFactor
        split
        · omega
        split <;> first | omega | rfl
      rw [e, eval_zero]

end Witness

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
