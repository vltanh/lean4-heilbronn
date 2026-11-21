module

public import Heilbronn.Ten.OneCorner.Pentagon.RepeatedMeshes
public import Heilbronn.Ten.SignTrace.Interpolation
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.RowGeometry
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The signs of X, Y and Z across the upper pair in the straddling cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open SignTrace Cover
open Nine.CornerFamilies (mesh_ccw)
open SidePairOppositeCentral (pair_triangle_cost anchorSigns lower_extra_signs)

local notation "O" => ((0,0) : Point)

private theorem inner_positive {X Y Z P Q : Point}
    (hop : 0 < sarea O P Q) (hY : InTriangle Y O P Q)
    (hxp : 0 < sarea O X P) (hxq : 0 < sarea O X Q)
    (hzp : sarea O Z P < 0) (hzq : sarea O Z Q < 0)
    (hcapP : 0 < sarea Z X P) (hcapQ : 0 < sarea Z X Q) (hZX : 0 < sarea Z X Y)
    (nX : sarea X P Q ≠ 0) (nZ : sarea Z P Q ≠ 0)
    (capP : InTriangle Y Z X P → InTriangle Q Z X P → False)
    (capQ : InTriangle Y Z X Q → InTriangle P Z X Q → False) :
    0 < sarea X P Q ∧ 0 < sarea Y P Q ∧ 0 < sarea Z P Q := by
  have carry {A B : Point} (hO : 0 < sarea A B O) (hP : 0 ≤ sarea A B P)
      (hQ : 0 ≤ sarea A B Q) : 0 < sarea A B Y :=
    interpolate (sg := true) hY hO.le hP hQ (Or.inl hO)
  have czp : 0 < sarea O P Z := by
    rw [sarea_swap₂₃ O Z P,neg_pos]
    exact hzp
  have czq : 0 < sarea O Q Z := by
    rw [sarea_swap₂₃ O Z Q,neg_pos]
    exact hzq
  have hXO : 0 < sarea X P O := by rwa [sarea_cycle O X P]
  have hQO : 0 < sarea X Q O := by rwa [sarea_cycle O X Q]
  have hzPO : 0 < sarea P Z O := by rwa [sarea_cycle O P Z]
  have hzQO : 0 < sarea Q Z O := by rwa [sarea_cycle O Q Z]
  have hYpq : 0 < sarea Y P Q := by rw [← sarea_cycle Y P Q]; exact hY.2.1
  rcases lt_or_gt_of_ne nX with hx | hx <;> rcases lt_or_gt_of_ne nZ with hz | hz
  · exfalso
    let k := sarea O X Z
    let a := sarea O P Z
    let b := sarea O X P
    have hk : k-a-b < 0 := by
      have e : k-a-b = -sarea Z X P := by dsimp [k,a,b,sarea]; ring
      rw [e]
      exact neg_lt_zero.mpr hcapP
    have e : k*sarea P Q P = a*sarea P Q X + b*sarea P Q Z + (k-a-b)*sarea P Q O := by
      dsimp [k,a,b,sarea]
      ring
    rw [sarea_self₁₃,mul_zero,sarea_cycle X P Q,sarea_cycle Z P Q,sarea_cycle O P Q] at e
    linarith only [e,mul_neg_of_pos_of_neg czp hx,mul_neg_of_pos_of_neg hxp hz,mul_neg_of_neg_of_pos hk hop]
  · have hp : InTriangle P Z X Q := ⟨hcapP,by rw [sarea_swap₂₃ X P Q,neg_pos]; exact hx,
      by rw [← sarea_cycle Q Z P]; exact hz⟩
    have yq : InTriangle Y Z X Q := ⟨hZX,
      carry hQO hp.2.1.le (by simp [sarea_self₂₃]),
      carry hzQO hp.2.2.le (by simp [sarea_self₁₃])⟩
    exact (capQ yq hp).elim
  · have hq : InTriangle Q Z X P := ⟨hcapQ,hx,by rw [sarea_swap₁₂ Z P Q,neg_pos]; exact hz⟩
    have yp : InTriangle Y Z X P := ⟨hZX,
      carry hXO (by simp [sarea_self₂₃]) hq.2.1.le,
      carry hzPO (by simp [sarea_self₁₃]) hq.2.2.le⟩
    exact (capP yp hq).elim
  · exact ⟨hx,hYpq,hz⟩

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "g" => coordinates h c d f X Y Z P Q

/-- In the two interior ray intervals, the lower mesh is on the corner side of PQ. -/
theorem LowerCore.inner_between (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (hxp : 0 < sarea O X P) (hxq : 0 < sarea O X Q)
    (hzp : sarea O Z P < 0) (hzq : sarea O Z Q < 0)
    (hy : (0 < sarea O Y P ∧ sarea O Y Q < 0) ∨ (sarea O Y P < 0 ∧ 0 < sarea O Y Q))
    (sg : Bool) (hop : OrientHolds sg (sarea O P Q)) :
    OrientHolds sg (sarea X P Q) ∧ OrientHolds sg (sarea Y P Q) ∧ OrientHolds sg (sarea Z P Q) := by
  have m := S.lowerMesh
  have hb := (S.box_affine huv).1
  have hHC := anchorSigns S.anchors
  have hHCO : sarea H C O < 0 := by rw [sarea_cycle]; exact hHC.ohc
  have hHCY := (lower_extra_signs S.anchors m.y_in).1
  have pp : P ∈ unitSquare := S.square 8
  have pq : Q ∈ unitSquare := S.square 9
  have hp₀ : 0 < P.1 := (by norm_num : (0 : ℝ) < 93/1000).trans_le (S.free_coords 3).1
  have hq₀ : 0 < Q.1 := (by norm_num : (0 : ℝ) < 93/1000).trans_le (S.free_coords 4).1
  have hy₀ : 0 ≤ Y.1 := (by norm_num : (0 : ℝ) ≤ 93/1000).trans (S.free_coords 1).1
  have ⟨hP,hPu⟩ := S.lower_upper_zx (R := P) hb pp S.upperP
  have ⟨hQ,hQu⟩ := S.lower_upper_zx (R := Q) hb pq S.upperQ
  have hho : 0 < sarea H O C := by
    rw [sarea_swap₁₂ O H C, neg_pos]
    exact hHC.ohc
  obtain ⟨_,_,_,_,_,_,hZX,_,_,_,_,_,_⟩ := mesh_ccw hho S.lower_mesh
  have noP : InTriangle Y Z X P → InTriangle Q Z X P → False := by
    intro h₁ h₂
    have h := pair_triangle_cost h₁ h₂
      (min_sub S.clearance _ ![7,5,8,6,9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    linarith only [h,hPu]
  have noQ : InTriangle Y Z X Q → InTriangle P Z X Q → False := by
    intro h₁ h₂
    have h := pair_triangle_cost h₁ h₂
      (min_sub S.clearance _ ![7,5,9,6,8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
    linarith only [h,hQu]
  have nx : sarea X P Q ≠ 0 := S.actual_nonzero (i := 5) (j := 8) (k := 9) (by decide) (by decide) (by decide)
  have nz : sarea Z P Q ≠ 0 := S.actual_nonzero (i := 7) (j := 8) (k := 9) (by decide) (by decide) (by decide)
  have nh {L : Point} (h : sarea L P Q ≠ 0) : sarea L Q P ≠ 0 := by
    rwa [sarea_swap₂₃ L P Q, neg_ne_zero]
  have upright {A B : Point} (hA₀ : 0 < A.1) (hB₀ : 0 < B.1)
      (hHC₁ : 0 < sarea H C A) (hHC₂ : 0 < sarea H C B)
      (ho : 0 < sarea O A B)
      (hy' : (0 < sarea O Y A ∧ sarea O Y B < 0) ∨ (sarea O Y A < 0 ∧ 0 < sarea O Y B)) :
      InTriangle Y O A B := by
    rcases hy' with ⟨hya,hyb⟩ | ⟨hya,hyb⟩
    · have hby : 0 < sarea O B Y := by rw [sarea_swap₂₃ O Y B,neg_pos]; exact hyb
      have hba := ray_trans hB₀ hy₀ hA₀.le hby hya
      rw [sarea_swap₂₃ O A B,neg_pos] at hba
      exact (not_lt_of_ge ho.le hba).elim
    · exact between_inside hHCO hHC₁ hHC₂ hHCY ho (by rw [sarea_swap₂₃ O Y A,neg_pos]; exact hya) hyb
  cases sg
  · have hO : 0 < sarea O Q P := by
      rw [sarea_swap₂₃ O P Q,neg_pos]
      exact hop
    have hy' : (0 < sarea O Y Q ∧ sarea O Y P < 0) ∨
        (sarea O Y Q < 0 ∧ 0 < sarea O Y P) :=
      hy.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
    have hzY := upright hq₀ hp₀ S.upperQ S.upperP hO hy'
    have out := inner_positive hO hzY hxq hxp hzq hzp hQ hP hZX (nh nx) (nh nz) noQ noP
    simpa only [OrientHolds, Bool.false_eq_true, ite_false, sarea_swap₂₃ X P Q,
      sarea_swap₂₃ Y P Q, sarea_swap₂₃ Z P Q, neg_pos] using out
  · exact inner_positive hop (upright hp₀ hq₀ S.upperP S.upperQ hop hy)
      hxp hxq hzp hzq hP hQ hZX nx nz noP noQ

/-- When the line also misses the lower anchor triangle, all lower points
are on its negative side by interpolation. -/
theorem LowerCore.inner_corner (S : LowerCore h c d f X Y Z P Q)
    (hcp : sarea C P Q < 0) (hyp : 0 < sarea O Y P) (hyq : sarea O Y Q < 0) :
    sarea X P Q < 0 ∧ sarea Y P Q < 0 ∧ sarea Z P Q < 0 := by
  have q₀ : 0 < Q.1 := (by norm_num : (0 : ℝ) < 93/1000).trans_le (S.free_coords 4).1
  have y₀ : 0 ≤ Y.1 := (by norm_num : (0 : ℝ) ≤ 93/1000).trans (S.free_coords 1).1
  have p₀ : 0 ≤ P.1 := (by norm_num : (0 : ℝ) ≤ 93/1000).trans (S.free_coords 3).1
  have hqy : 0 < sarea O Q Y := by rw [sarea_swap₂₃ O Y Q,neg_pos]; exact hyq
  have hO := ray_trans q₀ y₀ p₀ hqy hyp
  rw [sarea_swap₂₃ O P Q,neg_pos] at hO
  have carry {L : Point} (hm : InTriangle L O C H) : sarea L P Q < 0 := by
    rw [← sarea_cycle L P Q]
    apply interpolate (sg := false) hm
    · rw [sarea_cycle O P Q]; exact neg_nonneg.mpr hO.le
    · rw [sarea_cycle C P Q]; exact neg_nonneg.mpr hcp.le
    · rw [sarea_cycle H P Q]; exact neg_nonneg.mpr S.upper_order.le
    · left
      rw [sarea_cycle O P Q]
      exact neg_pos.mpr hO
  exact ⟨carry S.lowerMesh.x_in,carry S.lowerMesh.y_in,carry S.lowerMesh.z_in⟩

theorem Core.inner_between (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (hxp : 0 < sarea O X P) (hxq : 0 < sarea O X Q)
    (hzp : sarea O Z P < 0) (hzq : sarea O Z Q < 0)
    (hy : (0 < sarea O Y P ∧ sarea O Y Q < 0) ∨ (sarea O Y P < 0 ∧ 0 < sarea O Y Q))
    (sg : Bool) (hop : OrientHolds sg (sarea O P Q)) :
    OrientHolds sg (sarea X P Q) ∧ OrientHolds sg (sarea Y P Q) ∧ OrientHolds sg (sarea Z P Q) :=
  S.lowerCore.inner_between huv hxp hxq hzp hzq hy sg hop

theorem Core.inner_corner (S : Core h c d f X Y Z P Q)
    (hcp : sarea C P Q < 0) (hyp : 0 < sarea O Y P) (hyq : sarea O Y Q < 0) :
    sarea X P Q < 0 ∧ sarea Y P Q < 0 ∧ sarea Z P Q < 0 :=
  S.lowerCore.inner_corner hcp hyp hyq

end

end Heilbronn.Ten.OneCorner.Pentagon
