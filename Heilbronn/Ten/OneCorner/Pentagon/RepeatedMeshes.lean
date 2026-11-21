module

public import Heilbronn.Ten.OneCorner.Pentagon.RayExclusions
public import Heilbronn.Ten.OneCorner.Pentagon.Normalize
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Repeated seven-face meshes in the two endpoint triangles and the straddling cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (Distributed MeshLabelled meshLabelled_of_distributed meshLabelled_reverse inTri_rot)
open Nine.SixBoundary (transpose)
open SidePairOppositeCentral (anchorSigns lower_extra_signs)

local notation "O" => ((0,0) : Point)

theorem distributed_in_square {A B C X Y Z : Point}
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare) (hC : C ∈ unitSquare)
    (hx : InTriangle X A B C) (hy : InTriangle Y A B C) (hz : InTriangle Z A B C)
    (hm : 93 / 2000 ≤ minTriangleArea ![A,B,C,X,Y,Z]) :
    Distributed A B C X Y Z := by
  by_contra hn
  have h := ClusteredTriangle.minTriangleArea_lt_of_clustered
    (Or.inl hx) (Or.inl hy) (Or.inl hz) hn
  linarith only [h,hm,Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare _ _ _ hA hB hC]

theorem mesh_in_square {A B C X Y Z : Point}
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare) (hC : C ∈ unitSquare)
    (hx : InTriangle X A B C) (hy : InTriangle Y A B C) (hz : InTriangle Z A B C)
    (hx' : InTriangle X B C Y) (hz' : InTriangle Z A B Y)
    (hm : 93 / 2000 ≤ minTriangleArea ![A,B,C,X,Y,Z]) :
    MeshLabelled A B C X Y Z :=
  meshLabelled_of_distributed _ _ _ _ _ _ (inTri_pos hy)
    (distributed_in_square hA hB hC hx hy hz hm)
    ((by norm_num : (0 : ℝ) < 93/2000).trans_le hm) (Or.inl hz') (Or.inl hx')

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

theorem LowerCore.mesh_left (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hx : sarea O X (V (upperIndex r)) < 0) (hy : sarea O Y (V (upperIndex r)) < 0)
    (hz : sarea O Z (V (upperIndex r)) < 0) :
    MeshLabelled H O (V (upperIndex r)) X Y Z := by
  let R := V (upperIndex r)
  have hR := S.square (upperIndex r)
  have hHC := S.above_hc r
  have m := S.lowerMesh
  have hX := in_upper_ray_left S.anchors m.x_in hR hHC hx
  have hY := in_upper_ray_left S.anchors m.y_in hR hHC hy
  have hZ := in_upper_ray_left S.anchors m.z_in hR hHC hz
  have xfan : InTriangle X O R Y := by
    refine ⟨hX.2.1,?_,m.x_in_ocy.2.2⟩
    rw [← sarea_cycle R Y X]
    exact ((S.upper_rays r).2 hy).2
  apply mesh_in_square (S.square 4) (S.square 0) hR hX hY hZ xfan m.z_in_ohy
  fin_cases r
  · exact min_sub S.clearance _ ![4,0,8,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  · exact min_sub S.clearance _ ![4,0,9,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

theorem LowerCore.mesh_right (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hx : 0 < sarea O X (V (upperIndex r))) (hy : 0 < sarea O Y (V (upperIndex r)))
    (hz : 0 < sarea O Z (V (upperIndex r))) :
    MeshLabelled C O (V (upperIndex r)) Z Y X := by
  let R := V (upperIndex r)
  have hR := S.square (upperIndex r)
  have hHC := S.above_hc r
  have m := S.lowerMesh
  have hX := in_upper_ray_right S.anchors m.x_in hR hHC hx
  have hY := in_upper_ray_right S.anchors m.y_in hR hHC hy
  have hZ := in_upper_ray_right S.anchors m.z_in hR hHC hz
  have zfan : InTriangle Z R O Y := by
    refine ⟨hZ.2.2,S.ray_order.2,?_⟩
    rw [sarea_swap₂₃ Y Z R,neg_pos]
    exact ((S.upper_rays r).1 hy).2
  apply meshLabelled_reverse
  apply mesh_in_square hR (S.square 0) (S.square 1) (inTri_rot (inTri_rot hX))
    (inTri_rot (inTri_rot hY)) (inTri_rot (inTri_rot hZ)) m.x_in_ocy zfan
  fin_cases r
  · exact min_sub S.clearance _ ![8,0,1,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  · exact min_sub S.clearance _ ![9,0,1,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

/-- If the Q-ray is just above OY and the P-ray below it, the upper point Q is
the middle point of the repeated mesh in HOP. -/
theorem LowerCore.mesh_straddle_left (S : LowerCore h c d f X Y Z P Q)
    (hop : 0 < sarea O P Q) (hyp : sarea O Y P < 0) (hyq : 0 < sarea O Y Q) :
    MeshLabelled H O P Y Q Z ∧ 0 < sarea O X P ∧ sarea O Z Q < 0 := by
  have m := S.lowerMesh
  have hP : P ∈ unitSquare := S.square 8
  have hQ : Q ∈ unitSquare := S.square 9
  have hcp := S.upperP
  have hcq := S.upperQ
  have hHCO : sarea H C O < 0 := by rw [sarea_cycle]; exact (anchorSigns S.anchors).ohc
  have hPZ := ((S.upper_rays 0).2 hyp).1
  have YP := in_upper_ray_left S.anchors m.y_in hP hcp hyp
  have ZP := in_upper_ray_left S.anchors m.z_in hP hcp hPZ
  have QP : InTriangle Q H O P := ⟨by rw [sarea_swap₁₂ O H Q,neg_pos]; exact (S.corner_legs 4).1,
    hop,by rw [sarea_swap₁₂ H P Q,neg_pos]; exact S.upper_order⟩
  have YQ : InTriangle Y O P Q := between_inside hHCO hcp hcq
    (lower_extra_signs S.anchors m.y_in).1 hop
    (by rw [sarea_swap₂₃ O Y P,neg_pos]; exact hyp) hyq
  have hzq : sarea O Z Q < 0 := by
    rcases lt_or_gt_of_ne (S.actual_nonzero (i := 0) (j := 7) (k := 9) (by decide) (by decide) (by decide)) with hn | hn
    · exact hn
    · have ZQ : InTriangle Z O P Q := between_inside hHCO hcp hcq
        (lower_extra_signs S.anchors m.z_in).1 hop (by rw [sarea_swap₂₃ O Z P,neg_pos]; exact hPZ) hn
      apply False.elim
      apply nested_clustered_false (S.square 0) hP (S.square 4) (inTri_rot QP) YQ ZQ
      exact min_sub S.clearance _ ![0,8,4,9,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hxP : 0 < sarea O X P := by
    rcases lt_or_gt_of_ne (S.actual_nonzero (i := 0) (j := 5) (k := 8) (by decide) (by decide) (by decide)) with hn | hn
    · have XP := in_upper_ray_left S.anchors m.x_in hP hcp hn
      exact (S.no_four (i := 4) (j := 0) (k := 8) (a := 5) (b := 6) (c' := 7) (d' := 9)
        (by decide) XP YP ZP QP).elim
    · exact hn
  have ZQ := in_upper_ray_left S.anchors m.z_in hQ hcq hzq
  refine ⟨?_,hxP,hzq⟩
  apply mesh_in_square (S.square 4) (S.square 0) hP YP QP ZP YQ ZQ
  exact min_sub S.clearance _ ![4,0,8,6,9,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

theorem LowerCore.mesh_straddle_right (S : LowerCore h c d f X Y Z P Q)
    (hop : sarea O P Q < 0) (hcp : 0 < sarea C P Q)
    (hyp : 0 < sarea O Y P) (hyq : sarea O Y Q < 0) :
    MeshLabelled C O P Y Q X ∧ sarea O Z P < 0 ∧ 0 < sarea O X Q := by
  have m := S.lowerMesh
  have hP : P ∈ unitSquare := S.square 8
  have hQ : Q ∈ unitSquare := S.square 9
  have hHCp := S.upperP
  have hHCq := S.upperQ
  have ho : 0 < sarea O Q P := by rw [sarea_swap₂₃ O P Q,neg_pos]; exact hop
  have hHCO : sarea H C O < 0 := by rw [sarea_cycle]; exact (anchorSigns S.anchors).ohc
  have qin : InTriangle Q P O C := by
    refine ⟨?_,(S.corner_legs 4).2,?_⟩
    · rw [← sarea_cycle P O Q]
      exact ho
    · exact hcp
  have hxp := ((S.upper_rays 0).1 hyp).1
  have yp := in_upper_ray_right S.anchors m.y_in hP hHCp hyp
  have xp := in_upper_ray_right S.anchors m.x_in hP hHCp hxp
  have inside {T : Point} (ht : InTriangle T O C H) (htp : 0 < sarea O T P) (htq : sarea O T Q < 0) :
      InTriangle T P O Q :=
    inTri_rot (inTri_rot (between_inside hHCO hHCq hHCp (lower_extra_signs S.anchors ht).1 ho
      (by rw [sarea_swap₂₃ O T Q,neg_pos]; exact htq) htp))
  have yq := inside m.y_in hyp hyq
  have hxq : 0 < sarea O X Q := by
    rcases lt_or_gt_of_ne (S.actual_nonzero (i := 0) (j := 5) (k := 9) (by decide) (by decide) (by decide)) with hn | hn
    · exact (nested_clustered_false hP (S.square 0) (S.square 1) qin (inside m.x_in hxp hn) yq
        (min_sub S.clearance _ ![8,0,1,9,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))).elim
    · exact hn
  have hzp : sarea O Z P < 0 := by
    rcases lt_or_gt_of_ne (S.actual_nonzero (i := 0) (j := 7) (k := 8) (by decide) (by decide) (by decide)) with hn | hn
    · exact hn
    · have zp := in_upper_ray_right S.anchors m.z_in hP hHCp hn
      exact (S.no_four (i := 8) (j := 0) (k := 1) (a := 5) (b := 6) (c' := 7) (d' := 9)
        (by decide) (inTri_rot (inTri_rot xp)) (inTri_rot (inTri_rot yp)) (inTri_rot (inTri_rot zp)) qin).elim
  refine ⟨meshLabelled_reverse ?_,hzp,hxq⟩
  apply mesh_in_square hP (S.square 0) (S.square 1)
    (inTri_rot (inTri_rot xp)) qin (inTri_rot (inTri_rot yp))
    (in_upper_ray_right S.anchors m.x_in hQ hHCq hxq) yq
  exact min_sub S.clearance _ ![8,0,1,5,9,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

theorem LowerCore.mesh_between (S : LowerCore h c d f X Y Z P Q)
    (hop : sarea O P Q < 0)
    (hxp : 0 < sarea O X P) (hyp : 0 < sarea O Y P) (hzp : 0 < sarea O Z P)
    (hxq : sarea O X Q < 0) (hyq : sarea O Y Q < 0) (hzq : sarea O Z Q < 0) :
    MeshLabelled P O Q X Y Z := by
  have m := S.lowerMesh
  have hcp := S.upperP
  have hcq := S.upperQ
  have hHCO : sarea H C O < 0 := by rw [sarea_cycle]; exact (anchorSigns S.anchors).ohc
  have ho : 0 < sarea O Q P := by rw [sarea_swap₂₃ O P Q,neg_pos]; exact hop
  have ain {L : Point} (hL : InTriangle L O C H) (hlq : sarea O L Q < 0) (hlp : 0 < sarea O L P) :
      InTriangle L P O Q :=
    inTri_rot (inTri_rot (between_inside hHCO hcq hcp (lower_extra_signs S.anchors hL).1 ho
      (by rw [sarea_swap₂₃ O L Q,neg_pos]; exact hlq) hlp))
  have xfan : InTriangle X O Q Y := by
    refine ⟨by rw [sarea_swap₂₃ O X Q,neg_pos]; exact hxq,?_,m.x_in_ocy.2.2⟩
    rw [← sarea_cycle Q Y X]
    exact ((S.upper_rays 1).2 hyq).2
  have zfan : InTriangle Z P O Y := by
    refine ⟨?_,S.ray_order.2,?_⟩
    · rw [← sarea_cycle P O Z]
      exact hzp
    · rw [sarea_swap₂₃ Y Z P,neg_pos]
      exact ((S.upper_rays 0).1 hyp).2
  apply mesh_in_square (S.square 8) (S.square 0) (S.square 9)
    (ain m.x_in hxq hxp) (ain m.y_in hyq hyp) (ain m.z_in hzq hzp) xfan zfan
  exact min_sub S.clearance _ ![8,0,9,5,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)

theorem Core.mesh_left (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hx : sarea O X (V (upperIndex r)) < 0) (hy : sarea O Y (V (upperIndex r)) < 0)
    (hz : sarea O Z (V (upperIndex r)) < 0) :
    MeshLabelled H O (V (upperIndex r)) X Y Z :=
  S.lowerCore.mesh_left r hx hy hz

theorem Core.mesh_right (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hx : 0 < sarea O X (V (upperIndex r))) (hy : 0 < sarea O Y (V (upperIndex r)))
    (hz : 0 < sarea O Z (V (upperIndex r))) :
    MeshLabelled C O (V (upperIndex r)) Z Y X :=
  S.lowerCore.mesh_right r hx hy hz

theorem Core.mesh_straddle_left (S : Core h c d f X Y Z P Q)
    (hop : 0 < sarea O P Q) (hyp : sarea O Y P < 0) (hyq : 0 < sarea O Y Q) :
    MeshLabelled H O P Y Q Z ∧ 0 < sarea O X P ∧ sarea O Z Q < 0 :=
  S.lowerCore.mesh_straddle_left hop hyp hyq

theorem Core.mesh_straddle_right (S : Core h c d f X Y Z P Q)
    (hop : sarea O P Q < 0) (hcp : 0 < sarea C P Q)
    (hyp : 0 < sarea O Y P) (hyq : sarea O Y Q < 0) :
    MeshLabelled C O P Y Q X ∧ sarea O Z P < 0 ∧ 0 < sarea O X Q :=
  S.lowerCore.mesh_straddle_right hop hcp hyp hyq

theorem Core.mesh_between (S : Core h c d f X Y Z P Q)
    (hop : sarea O P Q < 0)
    (hxp : 0 < sarea O X P) (hyp : 0 < sarea O Y P) (hzp : 0 < sarea O Z P)
    (hxq : sarea O X Q < 0) (hyq : sarea O Y Q < 0) (hzq : sarea O Z Q < 0) :
    MeshLabelled P O Q X Y Z :=
  S.lowerCore.mesh_between hop hxp hyp hzp hxq hyq hzq


end

end Heilbronn.Ten.OneCorner.Pentagon
