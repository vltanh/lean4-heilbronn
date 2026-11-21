module

public import Heilbronn.Ten.OneCorner.Pentagon.Rays
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The endpoint no-cluster implications and the two four-point cuts. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Nine.CornerFamilies (Distributed inTri_trans triangleArea_le_half_of_mem_unitSquare)
open Nine.QuadrilateralHull (InQuad)
open SidePairOppositeCentral (lower_extra_signs)

local notation "s" => (93 / 1000 : ℝ)
local notation "O" => ((0,0) : Point)

/-- A clustered triple with both inner points in one fan triangle is impossible in the square. -/
theorem clustered_false {A B C R X Y : Point} (hA : A ∈ unitSquare) (hB : B ∈ unitSquare)
    (hC : C ∈ unitSquare) (hR : InsideTriangle R A B C)
    (hX : InsideTriangle X A B C) (hY : InsideTriangle Y A B C)
    (hx : InsideTriangle X A B R) (hy : InsideTriangle Y A B R)
    (hm : 93 / 2000 ≤ minTriangleArea ![A,B,C,R,X,Y]) : False := by
  have h := ClusteredTriangle.minTriangleArea_lt_of_clustered hR hX hY
    (fun hd : Distributed A B C R X Y => hd.2.2.2.1.1 ⟨hx,hy⟩)
  linarith only [h,hm,triangleArea_le_half_of_mem_unitSquare A B C hA hB hC]

theorem nested_clustered_false {A B C R X Y : Point} (hA : A ∈ unitSquare) (hB : B ∈ unitSquare)
    (hC : C ∈ unitSquare) (hR : InTriangle R A B C) (hx : InTriangle X A B R)
    (hy : InTriangle Y A B R) (hm : 93 / 2000 ≤ minTriangleArea ![A,B,C,R,X,Y]) : False :=
  clustered_false hA hB hC (Or.inl hR) (Or.inl (inTri_trans hx hR)) (Or.inl (inTri_trans hy hR))
    (Or.inl hx) (Or.inl hy) hm

/-- The manuscript's upper-point labels, whose configuration indices are eight and nine. -/
abbrev upperIndex (i : Fin 2) : Fin 10 := Fin.natAdd 8 i

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "V" => config h c d f ![X,Y,Z,P,Q]
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.upper_quad (S : Core h c d f X Y Z P Q) (r : Fin 2) :
    InQuad (V (upperIndex r)) H C D F := by
  fin_cases r
  · exact S.upper_left
  · exact S.upper_right

theorem LowerCore.above_hc (S : LowerCore h c d f X Y Z P Q) (r : Fin 2) :
    0 < sarea H C (V (upperIndex r)) := by
  fin_cases r
  · exact S.upperP
  · exact S.upperQ

theorem LowerCore.actual_nonzero (S : LowerCore h c d f X Y Z P Q) {i j k : Fin 10}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 :=
  sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93/2000).trans_le S.clearance) _ _ _ hij hjk hik

theorem LowerCore.upper_nonzero (S : LowerCore h c d f X Y Z P Q) {i j : Fin 10}
    (hij : i ≠ j) (hi : i.val < 8) (hj : j.val < 8) (r : Fin 2) :
    sarea (V i) (V j) (V (upperIndex r)) ≠ 0 := by
  apply S.actual_nonzero hij
  · intro e
    rw [e] at hj
    change 8 + r.val < 8 at hj
    omega
  · intro e
    rw [e] at hi
    change 8 + r.val < 8 at hi
    omega

theorem LowerCore.no_four (S : LowerCore h c d f X Y Z P Q)
    {i j k a b c' d' : Fin 10} (hd : Function.Injective (![a,b,c',d'] : Fin 4 → Fin 10))
    (h₁ : InTriangle (V a) (V i) (V j) (V k)) (h₂ : InTriangle (V b) (V i) (V j) (V k))
    (h₃ : InTriangle (V c') (V i) (V j) (V k)) (h₄ : InTriangle (V d') (V i) (V j) (V k)) : False := by
  have hs : 3 < Set.ncard {m | InTriangle (V m) (V i) (V j) (V k)} := by
    rw [Set.three_lt_ncard_iff]
    exact ⟨a,b,c',d',h₁,h₂,h₃,h₄,hd.ne (by decide : (0 : Fin 4) ≠ 1),
      hd.ne (by decide : (0 : Fin 4) ≠ 2),hd.ne (by decide : (0 : Fin 4) ≠ 3),
      hd.ne (by decide : (1 : Fin 4) ≠ 2),hd.ne (by decide : (1 : Fin 4) ≠ 3),
      hd.ne (by decide : (2 : Fin 4) ≠ 3)⟩
  exact (not_lt_of_ge (TriangleOccupancy.ncard_inside_le_three S.square S.clearance (inTri_pos h₁))) hs

theorem LowerCore.upper_rays (S : LowerCore h c d f X Y Z P Q) (r : Fin 2) :
    let R := V (upperIndex r)
    (0 < sarea O Y R → 0 < sarea O X R ∧ sarea Y Z R < 0) ∧
    (sarea O Y R < 0 → sarea O Z R < 0 ∧ 0 < sarea Y X R) := by
  dsimp only
  let R := V (upperIndex r)
  have hR : R ∈ unitSquare := S.square _
  have hY : Y ∈ unitSquare := S.square 6
  have hZ : Z ∈ unitSquare := S.square 7
  have hh := S.anchors.1.trans_le S.anchors.2.1
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hx₀ : 0 < X.1 := lt_of_lt_of_le (by norm_num : 0 < s) (S.free_coords 0).1
  have hy₀ : 0 < Y.1 := lt_of_lt_of_le (by norm_num : 0 < s) (S.free_coords 1).1
  have hv₀ : 0 < Y.2 := lt_of_lt_of_le (by norm_num : 0 < s) (S.free_coords 1).2.2.1
  have hr₀ : 0 < R.1 := by
    fin_cases r
    · exact lt_of_lt_of_le (by norm_num : 0 < s) (S.free_coords 3).1
    · exact lt_of_lt_of_le (by norm_num : 0 < s) (S.free_coords 4).1
  have hHC := S.above_hc r
  have hYHC := (lower_extra_signs S.anchors S.lowerMesh.y_in).1
  have ⟨hXY,hYZ⟩ := S.ray_order
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.lowerMesh.z_in_ohy.2.2
  have hCYX := S.lowerMesh.x_in_ocy.2.1
  constructor
  · intro hr
    exact ⟨ray_trans hx₀ hY.1 hR.1 hXY hr, beyond_above hh hc hy₀ hR.1 hYHC hHC hYZ hHYZ hr⟩
  · intro hr
    have hr' : 0 < sarea O R Y := by rw [sarea_swap₂₃ O Y R,neg_pos]; exact hr
    have hz : sarea O Z R < 0 := by
      rw [sarea_swap₂₃ O R Z,neg_lt_zero]
      exact ray_trans hr₀ hY.1 hZ.1 hr' hYZ
    have hYX : sarea O Y X < 0 := by rw [sarea_swap₂₃ O X Y,neg_lt_zero]; exact hXY
    exact ⟨hz,beyond_below hh hc hv₀ hR.2.2.1 hYHC hHC hYX hCYX hr⟩

theorem LowerCore.cluster_right (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : 0 < sarea O Y (V (upperIndex r))) :
    let R := V (upperIndex r)
    (0 < sarea C D R → 0 < sarea O D R) ∧ (0 < sarea C F R → 0 < sarea O F R) := by
  dsimp only
  let R := V (upperIndex r)
  have hHC := S.above_hc r
  have hR := S.square (upperIndex r)
  have hOC : 0 < sarea O C R := by
    fin_cases r
    · exact (S.corner_legs 3).2
    · exact (S.corner_legs 4).2
  have hx := in_upper_ray_right S.anchors S.lowerMesh.x_in hR hHC ((S.upper_rays r).1 hr).1
  have hy := in_upper_ray_right S.anchors S.lowerMesh.y_in hR hHC hr
  have contradict {w : Fin 10} (hw : w = 2 ∨ w = 3)
      (hh : InTriangle R O C (V w)) : False := by
    apply nested_clustered_false (S.square 0) (S.square 1) (S.square w) hh hx hy
    rcases hw with rfl | rfl <;> fin_cases r
    · exact min_sub S.clearance _ ![0,1,2,8,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![0,1,2,9,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![0,1,3,8,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![0,1,3,9,5,6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  constructor
  · intro hCD
    rcases lt_or_gt_of_ne (S.upper_nonzero (i := 0) (j := 2) (by decide) (by decide) (by decide) r)
      with hd | hd
    · exact (contradict (w := 2) (Or.inl rfl) ⟨hOC,hCD,
        by change 0 < sarea D O R; rw [sarea_swap₁₂ O D R,neg_pos]; exact hd⟩).elim
    · exact hd
  · intro hf
    rcases lt_or_gt_of_ne (S.upper_nonzero (i := 0) (j := 3) (by decide) (by decide) (by decide) r)
      with h | h
    · exact (contradict (w := 3) (Or.inr rfl) ⟨hOC,hf,
        by change 0 < sarea F O R; rw [sarea_swap₁₂ O F R,neg_pos]; exact h⟩).elim
    · exact h

theorem LowerCore.cluster_left (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hr : sarea O Y (V (upperIndex r)) < 0) :
    let R := V (upperIndex r)
    (0 < sarea F H R → sarea O F R < 0) ∧ (sarea H D R < 0 → sarea O D R < 0) := by
  dsimp only
  let R := V (upperIndex r)
  have hHC := S.above_hc r
  have hR := S.square (upperIndex r)
  have hHO : 0 < sarea H O R := by
    rw [sarea_swap₁₂ O H R,neg_pos]
    fin_cases r
    · exact (S.corner_legs 3).1
    · exact (S.corner_legs 4).1
  have hy := in_upper_ray_left S.anchors S.lowerMesh.y_in hR hHC hr
  have hz := in_upper_ray_left S.anchors S.lowerMesh.z_in hR hHC ((S.upper_rays r).2 hr).1
  have contradict {w : Fin 10} (hw : w = 2 ∨ w = 3)
      (hh : InTriangle R H O (V w)) : False := by
    apply nested_clustered_false (S.square 4) (S.square 0) (S.square w) hh hy hz
    rcases hw with rfl | rfl <;> fin_cases r
    · exact min_sub S.clearance _ ![4,0,2,8,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![4,0,2,9,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![4,0,3,8,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact min_sub S.clearance _ ![4,0,3,9,6,7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  constructor
  · intro hFH
    rcases lt_or_gt_of_ne (S.upper_nonzero (i := 0) (j := 3) (by decide) (by decide) (by decide) r)
      with hf | hf
    · exact hf
    · exact (contradict (w := 3) (Or.inr rfl) ⟨hHO,hf,hFH⟩).elim
  · intro hd
    rcases lt_or_gt_of_ne (S.upper_nonzero (i := 0) (j := 2) (by decide) (by decide) (by decide) r)
      with h | h
    · exact h
    · exact (contradict (w := 2) (Or.inl rfl) ⟨hHO,h,
        by change 0 < sarea D H R; rw [sarea_swap₁₂ H D R,neg_pos]; exact hd⟩).elim

theorem LowerCore.cut_d (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hx : 0 < sarea O D X) (hy : 0 < sarea O D Y) (hz : 0 < sarea O D Z) :
    let R := V (upperIndex r)
    0 < sarea O D R ↔ 0 < sarea H D R := by
  dsimp only
  let R := V (upperIndex r)
  have hH : 0 < h := S.anchors.1.trans_le S.anchors.2.1
  have hR := S.square (upperIndex r)
  have hdif : sarea H D R = sarea O D R - h*(1-R.1) := by simp only [sarea]; ring
  have hb : sarea H D R ≤ sarea O D R := by
    rw [hdif]
    exact sub_le_self _ (mul_nonneg hH.le (sub_nonneg.mpr hR.2.1))
  refine ⟨?_,fun hr => hr.trans_le hb⟩
  intro hr
  by_contra! hh
  have hneg := lt_of_le_of_ne hh
    (S.upper_nonzero (i := 4) (j := 2) (by decide) (by decide) (by decide) r)
  have make {L : Point} (hL : InTriangle L O C H) (hOD : 0 < sarea O D L) : InTriangle L H O D := by
    have hHD := (lower_extra_signs S.anchors hL).2.2.2.2.1
    exact ⟨hL.2.2,hOD,by rw [sarea_swap₁₂ H D L,neg_pos]; exact hHD⟩
  have hHO : 0 < sarea H O R := by
    rw [sarea_swap₁₂ O H R,neg_pos]
    fin_cases r
    · exact (S.corner_legs 3).1
    · exact (S.corner_legs 4).1
  have hinj : Function.Injective (![5,6,7,upperIndex r] : Fin 4 → Fin 10) := by
    fin_cases r <;> decide
  exact S.no_four (i := 4) (j := 0) (k := 2) hinj
    (make S.lowerMesh.x_in hx) (make S.lowerMesh.y_in hy) (make S.lowerMesh.z_in hz)
    ⟨hHO,hr,by change 0 < sarea D H R; rw [sarea_swap₁₂ H D R,neg_pos]; exact hneg⟩

theorem LowerCore.cut_f (S : LowerCore h c d f X Y Z P Q) (r : Fin 2)
    (hx : sarea O F X < 0) (hy : sarea O F Y < 0) (hz : sarea O F Z < 0) :
    let R := V (upperIndex r)
    0 < sarea O F R ↔ 0 < sarea C F R := by
  dsimp only
  let R := V (upperIndex r)
  have hC : 0 < c := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hR := S.square (upperIndex r)
  have hdif : sarea C F R = sarea O F R + c*(1-R.2) := by simp only [sarea]; ring
  have hb : sarea O F R ≤ sarea C F R := by
    rw [hdif]
    exact le_add_of_nonneg_right (mul_nonneg hC.le (sub_nonneg.mpr hR.2.2.2))
  refine ⟨fun hr => hr.trans_le hb, ?_⟩
  intro hr
  by_contra! hh
  have hneg := lt_of_le_of_ne hh
    (S.upper_nonzero (i := 0) (j := 3) (by decide) (by decide) (by decide) r)
  have make {L : Point} (hL : InTriangle L O C H) (hOF : sarea O F L < 0) : InTriangle L O C F := by
    have hCF := (lower_extra_signs S.anchors hL).2.2.2.2.2
    exact ⟨hL.1,hCF,by rw [sarea_swap₁₂ O F L,neg_pos]; exact hOF⟩
  have hOC : 0 < sarea O C R := by
    fin_cases r
    · exact (S.corner_legs 3).2
    · exact (S.corner_legs 4).2
  have hinj : Function.Injective (![5,6,7,upperIndex r] : Fin 4 → Fin 10) := by
    fin_cases r <;> decide
  exact S.no_four (i := 0) (j := 1) (k := 3) hinj
    (make S.lowerMesh.x_in hx) (make S.lowerMesh.y_in hy) (make S.lowerMesh.z_in hz)
    ⟨hOC,hr,by change 0 < sarea F O R; rw [sarea_swap₁₂ O F R,neg_pos]; exact hneg⟩

theorem Core.actual_nonzero (S : Core h c d f X Y Z P Q) {i j k : Fin 10}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (V i) (V j) (V k) ≠ 0 :=
  S.lowerCore.actual_nonzero hij hjk hik

theorem Core.upper_nonzero (S : Core h c d f X Y Z P Q) {i j : Fin 10}
    (hij : i ≠ j) (hi : i.val < 8) (hj : j.val < 8) (r : Fin 2) :
    sarea (V i) (V j) (V (upperIndex r)) ≠ 0 :=
  S.lowerCore.upper_nonzero hij hi hj r

theorem Core.no_four (S : Core h c d f X Y Z P Q)
    {i j k a b c' d' : Fin 10} (hd : Function.Injective (![a,b,c',d'] : Fin 4 → Fin 10))
    (h₁ : InTriangle (V a) (V i) (V j) (V k)) (h₂ : InTriangle (V b) (V i) (V j) (V k))
    (h₃ : InTriangle (V c') (V i) (V j) (V k)) (h₄ : InTriangle (V d') (V i) (V j) (V k)) : False :=
  S.lowerCore.no_four hd h₁ h₂ h₃ h₄

theorem Core.upper_rays (S : Core h c d f X Y Z P Q) (r : Fin 2) :
    let R := V (upperIndex r)
    (0 < sarea O Y R → 0 < sarea O X R ∧ sarea Y Z R < 0) ∧
    (sarea O Y R < 0 → sarea O Z R < 0 ∧ 0 < sarea Y X R) :=
  S.lowerCore.upper_rays r

theorem Core.cluster_right (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hr : 0 < sarea O Y (V (upperIndex r))) :
    let R := V (upperIndex r)
    0 < sarea O D R ∧ (0 < sarea C F R → 0 < sarea O F R) :=
  ⟨(S.lowerCore.cluster_right r hr).1 (S.upper_quad r).2.1, (S.lowerCore.cluster_right r hr).2⟩

theorem Core.cluster_left (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hr : sarea O Y (V (upperIndex r)) < 0) :
    let R := V (upperIndex r)
    sarea O F R < 0 ∧ (sarea H D R < 0 → sarea O D R < 0) :=
  ⟨(S.lowerCore.cluster_left r hr).1 (S.upper_quad r).2.2.2, (S.lowerCore.cluster_left r hr).2⟩

theorem Core.cut_d (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hx : 0 < sarea O D X) (hy : 0 < sarea O D Y) (hz : 0 < sarea O D Z) :
    let R := V (upperIndex r)
    0 < sarea O D R ↔ 0 < sarea H D R :=
  S.lowerCore.cut_d r hx hy hz

theorem Core.cut_f (S : Core h c d f X Y Z P Q) (r : Fin 2)
    (hx : sarea O F X < 0) (hy : sarea O F Y < 0) (hz : sarea O F Z < 0) :
    let R := V (upperIndex r)
    0 < sarea O F R ↔ 0 < sarea C F R :=
  S.lowerCore.cut_f r hx hy hz


end

end Heilbronn.Ten.OneCorner.Pentagon
