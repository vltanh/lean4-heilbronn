module

public import Heilbronn.Ten.Corners.U3TwoSide.SignCoverage
public import Heilbronn.Ten.Corners.U3TwoSide.ConditionalGeometry
public import Heilbronn.Ten.Corners.U3ThreeSide.FixedSigns

/-!
# Fixed triangle signs of the nine-point configuration
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners U3ThreeSide Nine.CornerFamilies

/-- Every fixed triangle factor has its stated strict sign. -/
theorem fixed_model_sign {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    {dir : Bool} {i j k : Fin 9} (hf : .triangle dir i j k ∈ fixedSigns) :
    strictSign dir (modelArea P x y z p r s i j k) := by
  let A := P 0
  let B := P 1
  let C := P 2
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  let L := P (freeIndex p)
  let R := P (freeIndex r)
  let S := P (freeIndex s)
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
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
  all_goals cases hf
  all_goals simp only [strictSign, modelArea, labels, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
  · change sarea A B C < 0
    rw [show A = (0, 0) from F.anchorA, show B = (0, 1) from F.anchorB, show C = (1, 1) from F.anchorC]
    norm_num [sarea]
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
  · exact hP.side.2
  · exact H.r_side.2
  · exact H.s_side.2
  · exact bzr_positive F H.r_side
  · exact bzr_positive F H.s_side
  · change sarea B X L < 0
    rw [sarea_swap₂₃ B L X]; exact neg_neg_of_pos (left_of_X F hP.side)
  · change sarea B X R < 0
    rw [sarea_swap₂₃ B R X]; exact neg_neg_of_pos H.x_inside.2.1
  · exact mixed_bray F hP.side H.r_side
  · exact mixed_bray F hP.side H.s_side
  · exact H.s_inside.2.1
  · exact lt_of_lt_of_le (by norm_num) (c_pair_bounds F H).1
  · exact lt_of_lt_of_le (by norm_num) (preceding_contact F H hP.side).1
  · change sarea C R S < 0
    rw [sarea_swap₁₂ R C S]; exact neg_neg_of_pos H.s_inside.2.2
  · exact H.s_x.2.1
  · exact H.s_y.2.1
  · exact a_neg hy hP.side.1
  · exact a_neg hy H.r_side.1
  · exact a_neg hy H.s_side.1
  · exact a_neg hz hP.side.1
  · exact a_neg hz H.r_side.1
  · exact a_neg hz H.s_side.1
  · exact a_neg hx hP.side.1
  · exact a_neg hx H.r_side.1
  · exact a_neg hx H.s_side.1
  · exact c_pos hy hP.side.1
  · exact c_pos hy H.r_side.1
  · exact c_pos hy H.s_side.1
  · exact c_pos hz hP.side.1
  · exact c_pos hz H.r_side.1
  · exact c_pos hz H.s_side.1
  · exact c_pos hx hP.side.1
  · exact c_pos hx H.r_side.1
  · exact c_pos hx H.s_side.1

end Heilbronn.Ten.Corners.U3TwoSide
