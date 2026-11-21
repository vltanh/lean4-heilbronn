module

public import Heilbronn.Ten.Corners.U3ThreeSide.Bounds

/-!
# Evaluating the coefficient factors on actual points
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open Cert Cert.Expr ThreeCorners U3

local notation "σ" => ((93 : ℝ) / 1000)

private theorem box_width (i : Fin 12) : (box i).1 < (box i).2 := by
  fin_cases i <;> norm_num [box]

/-- Coordinates of the six noncorner vertices, in manuscript order. -/
def raw (Y Z X L M R : Point) : Fin 12 → ℝ :=
  ![Y.1, 1 - Y.2, Z.1, Z.2, X.1, 1 - X.2, L.1, L.2, M.1, M.2, R.1, R.2]

/-- Rescaled coordinates for the unit-cube polynomial checker. -/
def unitCoordinates (w : Fin 12 → ℝ) (i : ℕ) : ℝ :=
  if h : i < 12 then
    let j : Fin 12 := ⟨i, h⟩
    (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ)
  else 0

theorem unitCoordinates_bounds (w : Fin 12 → ℝ)
    (h : ∀ j, (box j).1 ≤ w j ∧ w j ≤ (box j).2) :
    ∀ i, 0 ≤ unitCoordinates w i ∧ unitCoordinates w i ≤ 1 := by
  intro i
  unfold unitCoordinates
  split
  · rename_i hi
    let j : Fin 12 := ⟨i, hi⟩
    have hb : 0 < ((box j).2 : ℝ) - (box j).1 := sub_pos.mpr (by exact_mod_cast box_width j)
    have hP := h j
    change 0 ≤ (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ∧
      (w j - (box j).1) / ((box j).2 - (box j).1 : ℝ) ≤ 1
    exact ⟨div_nonneg (sub_nonneg.mpr hP.1) hb.le, (div_le_iff₀ hb).mpr (by linarith only [hP.2])⟩
  · norm_num

@[simp] theorem eval_coord (w : Fin 12 → ℝ) (i : Fin 12) :
    (coord i).eval (unitCoordinates w) = w i := by
  have hd : (((box i).2 : ℝ) - (box i).1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast box_width i)).ne'
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

/-- Physical vertices in order A, B, C, Y, Z, X, P, Q, R. -/
def vertices (Y Z X L M R : Point) : Fin 9 → Point :=
  ![(0, 0), (0, 1), (1, 1), Y, Z, X, L, M, R]

private theorem eval_point (Y Z X L M R : Point) (i : Fin 9) :
    ((point i).1.eval (unitCoordinates (raw Y Z X L M R)),
      (point i).2.eval (unitCoordinates (raw Y Z X L M R))) = vertices Y Z X L M R i := by
  fin_cases i <;> ext <;> simp [point, raw, vertices]

/-- The signed polynomial evaluates to actual doubled area minus the threshold. -/
theorem eval_triFactor (Y Z X L M R : Point) (forward : Bool) (i j k : Fin 9) :
    (triFactor forward i j k).eval (unitCoordinates (raw Y Z X L M R)) =
      (if forward then sarea (vertices Y Z X L M R i) (vertices Y Z X L M R j) (vertices Y Z X L M R k)
      else -sarea (vertices Y Z X L M R i) (vertices Y Z X L M R j) (vertices Y Z X L M R k)) - σ := by
  cases forward <;>
    simp only [triFactor, Bool.false_eq_true, ↓reduceIte, eval_minus, eval_zero, eval_k, eval_esarea,
      eval_point, zero_sub] <;> norm_num [threshold]

theorem raw_bounds {Y Z X L M R : Point} (hU : UpperBox Y Z X) (hL : LowerBox L M R) :
    ∀ j : Fin 12, (box j).1 ≤ raw Y Z X L M R j ∧ raw Y Z X L M R j ≤ (box j).2 := by
  intro j
  fin_cases j <;> norm_num [raw, box]
  exacts [hU.horizontalY, by simpa only [sub_le_iff_le_add] using hU.verticalY,
    hU.horizontalZ, hU.verticalZ, hU.horizontalX,
    by simpa only [sub_le_iff_le_add] using hU.verticalX,
    hL.horizontalL, hL.verticalL, hL.horizontalM, hL.verticalM,
    hL.horizontalR, hL.verticalR]

/-- Actual data meet every unconditional affine and quadratic factor. -/
theorem scalar_factors {P : Fin 10 → Point} {x y z p q c : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hc : c ∈ lowerC P y)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    let w := unitCoordinates (raw (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
      (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex c)))
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ i, 0 ≤ (affineFactor i).eval w) ∧
      (∀ i, 0 ≤ (quadraticFactor i).eval w) := by
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let R := P (freeIndex c)
  let w := unitCoordinates (raw Y Z X L M R)
  have hU := upper_box F hoff
  have hL := lower_box F H hc hoff
  have hb := raw_bounds hU hL
  have cl := lower_clearances F H.p_side.1
  have cm := lower_clearances F H.q_side.1
  have cr := lower_clearances F hc.1
  refine ⟨unitCoordinates_bounds _ hb, ?_, ?_⟩
  · intro i
    change 0 ≤ (affineFactor i).eval w
    by_cases hi : i < 24
    · by_cases hpar : i % 2 = 0
      · simp only [affineFactor, dite_eq_left hi, ite_eq_left hpar, eval_minus, eval_k, w, eval_coord]
        exact sub_nonneg.mpr (hb _).1
      · simp only [affineFactor, dite_eq_left hi, ite_eq_right hpar, eval_minus, eval_k, w, eval_coord]
        exact sub_nonneg.mpr (hb _).2
    · rw [not_lt] at hi
      rcases lt_or_ge i 46 with h | h
      · interval_cases i <;>
          norm_num [affineFactor, threshold, w, raw] <;>
          linarith only [hoff, hU.yDiagonal, hU.yzHorizontal, hU.yxVertical, hU.yzDiagonal,
            hU.yxDiagonal, hU.horizontalY.1, hU.verticalY.1, hU.horizontalZ.1, hU.verticalZ.1,
            hU.verticalX.1, hU.horizontalX.1, hU.yzDiagonal, hU.yxDiagonal,
            hL.gapLM, hL.sumR, hL.verticalL.2, hL.verticalM.2, cl.1, cl.2, cm.1, cm.2, cr.1, cr.2]
      · have e : affineFactor i = 0 := by
          unfold affineFactor
          split
          · omega
          split <;> first | omega | rfl
        rw [e, eval_zero]
  · intro i
    change 0 ≤ (quadraticFactor i).eval w
    rcases lt_or_ge i 6 with h | h
    · interval_cases i <;> norm_num [quadraticFactor, threshold, w, raw] <;>
        linarith only [H.p_gap, H.q_gap, H.p_ray, H.q_ray, hL.fifthFactor]
    · have e : quadraticFactor i = 0 := by
        unfold quadraticFactor
        split <;> first | omega | rfl
      rw [e, eval_zero]

end Heilbronn.Ten.Corners.U3ThreeSide
