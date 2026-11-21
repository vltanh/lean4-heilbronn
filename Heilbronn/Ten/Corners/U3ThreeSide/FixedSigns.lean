module

public import Heilbronn.Ten.Corners.U3ThreeSide.SignCoverage
public import Heilbronn.Ten.Corners.U3ThreeSide.LastSigns

/-!
# Fixed triangle signs of the nine-point configuration
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

/-- Actual configuration labels in manuscript order A, B, C, Y, Z, X, P, Q, R. -/
def labels (x y z p q r : Fin 7) : Fin 9 → Fin 10 :=
  ![0, 1, 2, freeIndex y, freeIndex z, freeIndex x, freeIndex p, freeIndex q, freeIndex r]

/-- The strict determinant sign in the prescribed direction. -/
def strictSign (dir : Bool) (d : ℝ) : Prop := if dir then 0 < d else d < 0

/-- The determinant of a triple indexed in nine-point manuscript order. -/
def modelArea (P : Fin 10 → Point) (x y z p q r : Fin 7) (i j k : Fin 9) : ℝ :=
  sarea (P (labels x y z p q r i)) (P (labels x y z p q r j)) (P (labels x y z p q r k))

/-- Every fixed triangle factor has its stated strict sign. -/
theorem fixed_model_sign {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    {dir : Bool} {i j k : Fin 9} (hf : .triangle dir i j k ∈ fixedSigns) :
    strictSign dir (modelArea P x y z p q r i j k) := by
  let A := P 0
  let B := P 1
  let C := P 2
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let R := P (freeIndex r)
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  obtain ⟨CBX, BAZ, ACY, CXY, BZX, AYZ, XZY, CXZ, BZY, AYX, CZY, BYX, AXZ⟩ :=
    mesh_ccw (inTri_pos (inTri_rot F.outerY)) (full_upper_mesh F)
  have a_neg {i j : Fin 7} (hi : i ∈ upperPoints P) (hj : j ∈ lowerPoints P) :
      sarea A (P (freeIndex i)) (P (freeIndex j)) < 0 := by
    unfold A
    rw [F.anchorA, sarea_swap₂₃ (0, 0) (P (freeIndex j)) (P (freeIndex i))]
    exact neg_neg_of_pos (upper_on_A_ray (F.square _) (F.square _) hi hj)
  have c_pos {i j : Fin 7} (hi : i ∈ upperPoints P) (hj : j ∈ lowerPoints P) :
      0 < sarea C (P (freeIndex i)) (P (freeIndex j)) := by
    unfold C
    rw [F.anchorC, sarea_cycle (P (freeIndex j)) (1, 1) (P (freeIndex i))]
    exact upper_right_vertex hi hj ((show (P (freeIndex i)).1 < (P (freeIndex i)).2 from hi).trans_le
      (F.square _).2.2.2) (F.square _).2.1
  simp only [fixedSigns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
  all_goals cases hf
  all_goals simp only [strictSign, modelArea, labels, Matrix.cons_val_zero,
    Bool.false_eq_true, ↓reduceIte]
  · exact AYZ
  · exact AYX
  · change sarea A Z X < 0
    rw [sarea_swap₂₃ A X Z]; exact neg_neg_of_pos AXZ
  · change sarea B Y Z < 0
    rw [sarea_swap₂₃ B Z Y]; exact neg_neg_of_pos BZY
  · exact BYX
  · exact BZX
  · change sarea C Y Z < 0
    rw [sarea_swap₂₃ C Z Y]; exact neg_neg_of_pos CZY
  · change sarea C Y X < 0
    rw [sarea_swap₂₃ C X Y]; exact neg_neg_of_pos CXY
  · change sarea C Z X < 0
    rw [sarea_swap₂₃ C X Z]; exact neg_neg_of_pos CXZ
  · change sarea Y Z X < 0
    rw [sarea_swap₁₃ X Z Y]; exact neg_neg_of_pos XZY
  · exact H.p_side.2
  · exact H.q_side.2
  · exact hr.2
  · exact bzr_positive F hr
  · change sarea B X L < 0
    rw [sarea_swap₂₃ B L X]; exact neg_neg_of_pos (left_of_X F H.p_side)
  · change sarea B X M < 0
    rw [sarea_swap₂₃ B M X]; exact neg_neg_of_pos (left_of_X F H.q_side)
  · change 0 < sarea B L M
    rw [show B = (0, 1) from F.anchorB]; linarith only [H.pair_order.atB]
  · exact mixed_bray F H.p_side hr
  · exact mixed_bray F H.q_side hr
  · change sarea A L M < 0
    rw [show A = (0, 0) from F.anchorA]; linarith only [H.a_sign]
  · exact lt_of_lt_of_le (by norm_num) (rightmost_orientation F H hr)
  · change 0 < sarea C L M
    rw [show C = (1, 1) from F.anchorC]; linarith only [H.pair_order.atC]
  · exact (upper_inside_same_side_positive F H).1
  · exact (upper_inside_same_side_positive F H).2
  · exact mixed_Y_positive F H.p_side hr
  · exact mixed_Y_positive F H.q_side hr
  · exact mixed_X_positive F H.p_side hr
  · exact mixed_X_positive F H.q_side hr
  · exact mixed_Z_positive F H.p_side hr
  · exact mixed_Z_positive F H.q_side hr
  · exact upper_chord_negative F H.p_side.1
  · exact upper_chord_negative F H.q_side.1
  · exact upper_chord_negative F hr.1
  · exact a_neg hy H.p_side.1
  · exact a_neg hy H.q_side.1
  · exact a_neg hy hr.1
  · exact a_neg hz H.p_side.1
  · exact a_neg hz H.q_side.1
  · exact a_neg hz hr.1
  · exact a_neg hx H.p_side.1
  · exact a_neg hx H.q_side.1
  · exact a_neg hx hr.1
  · exact c_pos hy H.p_side.1
  · exact c_pos hy H.q_side.1
  · exact c_pos hy hr.1
  · exact c_pos hz H.p_side.1
  · exact c_pos hz H.q_side.1
  · exact c_pos hz hr.1
  · exact c_pos hx H.p_side.1
  · exact c_pos hx H.q_side.1
  · exact c_pos hx hr.1

end Heilbronn.Ten.Corners.U3ThreeSide
