module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.LineGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Factors

/-!
# Evaluating the core factors on actual points
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert Cert.Expr Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

private theorem box_width (i : Fin 10) : (box i).1 < (box i).2 := by
  fin_cases i <;> norm_num [box]

/-- Coordinates of the actual core in manuscript order. -/
def raw (b l : ℝ) (H F P X : Point) : Fin 10 → ℝ :=
  ![b, l, H.1, H.2, F.1, F.2, P.1, P.2, X.1, X.2]

/-- Affine rescaling onto the checker’s unit cube. -/
def unitCoordinates (w : Fin 10 → ℝ) (i : ℕ) : ℝ :=
  if h : i < 10 then
    let j : Fin 10 := ⟨i, h⟩
    (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ)
  else 0

theorem unitCoordinates_bounds (w : Fin 10 → ℝ)
    (h : ∀ j, (box j).1 ≤ w j ∧ w j ≤ (box j).2) :
    ∀ i, 0 ≤ unitCoordinates w i ∧ unitCoordinates w i ≤ 1 := by
  intro i
  unfold unitCoordinates
  split
  · rename_i hi
    let j : Fin 10 := ⟨i, hi⟩
    have hb : 0 < ((box j).2 : ℝ) - (box j).1 := sub_pos.mpr (by exact_mod_cast box_width j)
    have hP := h j
    change 0 ≤ (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ∧
      (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr hP.1) hb.le, (div_le_iff₀ hb).mpr (by linarith only [hP.2])⟩
  · norm_num

@[simp] theorem eval_coord (w : Fin 10 → ℝ) (i : Fin 10) :
    (coord i).eval (unitCoordinates w) = w i := by
  have hd : (((box i).2 : ℝ) - (box i).1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast box_width i)).ne'
  simp only [coord, shifted, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

/-- Actual vertices in order D, E, B, H, F, C, P, X. -/
def vertices (b l : ℝ) (H F P X : Point) : Fin 8 → Point :=
  ![ptD, ptE l, ptB b, H, F, ptC, P, X]

private theorem eval_point (b l : ℝ) (H F P X : Point) (i : Fin 8) :
    ((point i).1.eval (unitCoordinates (raw b l H F P X)),
      (point i).2.eval (unitCoordinates (raw b l H F P X))) = vertices b l H F P X i := by
  fin_cases i <;> ext <;> simp [point, raw, vertices, ptD, ptE, ptB, ptC]

theorem eval_tri (b l : ℝ) (H F P X : Point) (i j m : Fin 8) :
    (tri i j m).eval (unitCoordinates (raw b l H F P X)) =
      sarea (vertices b l H F P X i) (vertices b l H F P X j) (vertices b l H F P X m) := by
  simp only [tri, eval_esarea, eval_point]

/-- The signed factor evaluates to actual doubled area minus its floor. -/
theorem eval_triFactor (b l : ℝ) (H F P X : Point) (forward : Bool) (i j m : Fin 8) (s : ℚ) :
    (triFactor forward i j m s).eval (unitCoordinates (raw b l H F P X)) =
      (if forward then sarea (vertices b l H F P X i) (vertices b l H F P X j) (vertices b l H F P X m)
      else -sarea (vertices b l H F P X i) (vertices b l H F P X j) (vertices b l H F P X m)) -
        (s : ℝ) * σ := by
  cases forward <;>
    simp only [triFactor, Bool.false_eq_true, ↓reduceIte, eval_minus, eval_zero, eval_k, eval_tri,
      zero_sub, Rat.cast_mul] <;> norm_num [threshold]

theorem raw_bounds {b l : ℝ} {H F P X : Point} (h : CoreBox b l H F P X) :
    ∀ j : Fin 10, (box j).1 ≤ raw b l H F P X j ∧ raw b l H F P X j ≤ (box j).2 := by
  intro j
  fin_cases j <;> norm_num [raw, box]
  · exact h.bottom
  · simpa only [show (62 : ℝ) / 1000 = 31 / 500 by norm_num,
      show (315 : ℝ) / 1000 = 63 / 200 by norm_num] using h.left
  · simpa only [show (576 : ℝ) / 1000 = 72 / 125 by norm_num,
      show (885 : ℝ) / 1000 = 177 / 200 by norm_num] using h.h_x
  · exact h.h_y
  · exact h.f_x
  · simpa only [show (164 : ℝ) / 1000 = 41 / 250 by norm_num,
      show (604 : ℝ) / 1000 = 151 / 250 by norm_num] using h.f_y
  · simpa only [show (26 : ℝ) / 100 = 13 / 50 by norm_num] using h.p_x
  · exact h.p_y
  · exact h.x_x
  · simpa only [show (158 : ℝ) / 1000 = 79 / 500 by norm_num] using h.x_y

private theorem top_clearance {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    (F : CaseData P b l p r) (i : Fin 10) (h : (P i).2 < 1) : σ ≤ 1 - (P i).2 := by
  have he : sarea (P 1) (P 0) (P i) = 1 - (P i).2 := by
    rw [F.c_eq, F.d_eq]
    unfold ptC ptD sarea
    ring
  exact he ▸ positive_clearance F.floor 1 0 i (by rw [he]; exact sub_pos.mpr h)

theorem affine_factors {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    let w := unitCoordinates (raw b l (P (r j)) (P (r k)) (P p) (P (r x)))
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ i, 0 ≤ (affineFactor i).eval w) := by
  let w := unitCoordinates (raw b l (P (r j)) (P (r k)) (P p) (P (r x)))
  have h := core_box F S
  have hb := raw_bounds h
  have E := top_clearance F 2 (by rw [F.e_eq]; exact F.left_lt)
  rw [F.e_eq] at E
  change σ ≤ 1 - l at E
  have H := top_clearance F (r j) (right_below_top F j)
  have K := top_clearance F (r k) (right_below_top F k)
  have L := top_clearance F p (by linarith only [h.p_y.2])
  have X := top_clearance F (r x) (right_below_top F x)
  refine ⟨unitCoordinates_bounds _ hb, ?_⟩
  intro i
  change 0 ≤ (affineFactor i).eval w
  by_cases hi : i < 20
  · by_cases hpar : i % 2 = 0
    · simp only [affineFactor, dite_eq_left hi, ite_eq_left hpar, eval_minus, eval_k, w, eval_coord]
      exact sub_nonneg.mpr (hb _).1
    · simp only [affineFactor, dite_eq_left hi, ite_eq_right hpar, eval_minus, eval_k, w, eval_coord]
      exact sub_nonneg.mpr (hb _).2
  · rw [not_lt] at hi
    rcases lt_or_ge i 31 with hlt | hge
    · interval_cases i <;> norm_num [affineFactor, threshold, w, raw, ptE] <;>
        linarith only [E, H, K, L, X, h.p_diagonal, h.h_edge, h.h_gap, h.f_gap, h.x_gap]
    · have e : affineFactor i = 0 := by
        unfold affineFactor
        split
        · omega
        split <;> first | omega | rfl
      rw [e, eval_zero]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
