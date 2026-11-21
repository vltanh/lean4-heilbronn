module

public import Heilbronn.Ten.OneCorner.Pentagon.LineRoots
public import Heilbronn.Ten.EightBoundary.LineCatalogue
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Ray order, containment, and isolated-vertex implications for the sign ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)
open SidePairOppositeCentral (anchorSigns)

private theorem ray_trans {A B C : Point} (hA : 0 ≤ A.1) (hB : 0 < B.1) (hC : 0 ≤ C.1)
    (hapos : 0 < A.1 ∨ 0 < C.1) (hab : 0 < sarea (0,0) A B) (hbc : 0 < sarea (0,0) B C) :
    0 < sarea (0,0) A C := by
  have eq : B.1 * sarea (0,0) A C =
       A.1 * sarea (0,0) B C + C.1 * sarea (0,0) A B := by unfold sarea; ring
  have hpos : 0 < B.1 * sarea (0,0) A C := by
    rw [eq]
    rcases hapos with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hbc) (mul_nonneg hC hab.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hA hbc.le) (mul_pos h hab)
  exact pos_of_mul_pos_right hpos hB.le

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "A" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

/-- An upper ray beyond Y is also beyond the appropriate outer lower ray. -/
theorem Core.ray_positive (S : Core h c d f X Y Z P Q) {R : Point} (hR : 0 ≤ R.1)
    (hy : 0 < sarea A Y R) : 0 < sarea A X R := by
  have m := S.lowerMesh
  have hh : 0 < h := S.anchors.1.trans_le S.anchors.2.1
  have xpos : 0 < X.1 := by
    apply pos_of_mul_pos_right _ hh.le
    simpa [sarea] using m.x_in.2.2
  have ypos : 0 < Y.1 := by
    apply pos_of_mul_pos_right _ hh.le
    simpa [sarea] using m.y_in.2.2
  have hXY : 0 < sarea A X Y := by
    rw [sarea_cycle Y A X]
    exact m.x_in_ocy.2.2
  exact ray_trans xpos.le ypos hR (Or.inl xpos) hXY hy

theorem Core.ray_negative (S : Core h c d f X Y Z P Q) {R : Point} (hR : 0 ≤ R.1)
    (hy : sarea A Y R < 0) : sarea A Z R < 0 := by
  have m := S.lowerMesh
  have hh : 0 < h := S.anchors.1.trans_le S.anchors.2.1
  have zpos : 0 < Z.1 := by
    apply pos_of_mul_pos_right _ hh.le
    simpa [sarea] using m.z_in.2.2
  have ypos : 0 < Y.1 := by
    apply pos_of_mul_pos_right _ hh.le
    simpa [sarea] using m.y_in.2.2
  have hRY : 0 < sarea A R Y := by rw [sarea_swap₂₃]; exact neg_pos.mpr hy
  have hYZ : 0 < sarea A Y Z := m.z_in_ohy.2.1
  have hrz := ray_trans hR ypos zpos.le (Or.inr zpos) hRY hYZ
  rwa [sarea_swap₂₃, neg_pos] at hrz

/-- The three lower points share the negative side whenever the lower triangle does. -/
theorem LowerCore.lower_side (S : LowerCore h c d f X Y Z P Q)
    (hO : sarea A P Q < 0) (hC : sarea C P Q < 0) {L : Point} (hL : InTriangle L A C H) :
    sarea L P Q < 0 := by
  have hn {R : Point} (hn : sarea R P Q < 0) : 0 < sgArea false (sarea P Q R) := by
    rw [sarea_cycle]
    exact neg_pos.mpr hn
  have ho := hn hO
  have hc := hn hC
  have hh := hn S.upper_order
  have h := interpolate hL ho.le hc.le hh.le (Or.inl ho)
  rwa [sarea_cycle] at h

theorem Core.lower_side (S : Core h c d f X Y Z P Q)
    (hO : sarea A P Q < 0) (hC : sarea C P Q < 0) {L : Point} (hL : InTriangle L A C H) :
    sarea L P Q < 0 :=
  S.lowerCore.lower_side hO hC hL

/-- The two right-hand containments give the same HD side. -/
theorem Core.containD (S : Core h c d f X Y Z P Q) {R : Point}
    (hR : InQuad R H C D F) (hOC : 0 < sarea A C R) (hCY : sarea C Y R < 0)
    (hDY : 0 < sarea D Y R ∨ sarea A D R < 0)
    (hHDY : sarea H D Y < 0) : sarea H D R < 0 := by
  have a := anchorSigns S.anchors
  have hc : 0 < sgArea false (sarea H D C) := by
    change 0 < -sarea H D C
    rw [sarea_swap₂₃,neg_neg]
    exact a.hcd
  have hd : 0 ≤ sgArea false (sarea H D D) := by rw [sarea_self₂₃]; simp [sgArea]
  have ho : 0 < sgArea false (sarea H D A) := by
    rw [sarea_cycle]
    exact neg_pos.mpr a.ohd
  rcases hDY with hy | hoD
  · have hT : InTriangle R C D Y := ⟨hR.2.1,hy,by rw [sarea_swap₁₂]; exact neg_pos.mpr hCY⟩
    exact interpolate hT hc.le hd (neg_pos.mpr hHDY).le (Or.inl hc)
  · have hT : InTriangle R A C D := ⟨hOC,hR.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hoD⟩
    exact interpolate hT ho.le hc.le hd (Or.inl ho)

/-- The two left-hand containments give the same CF side. -/
theorem Core.containF (S : Core h c d f X Y Z P Q) {R : Point}
    (hR : InQuad R H C D F) (hOH : sarea A H R < 0) (hHY : 0 < sarea H Y R)
    (hFY : sarea F Y R < 0 ∨ 0 < sarea A F R)
    (hCFY : 0 < sarea C F Y) : 0 < sarea C F R := by
  have a := anchorSigns S.anchors
  have hh : 0 < sgArea true (sarea C F H) := by rw [sarea_cycle]; exact a.hcf
  have hf : 0 ≤ sgArea true (sarea C F F) := by rw [sarea_self₂₃]; simp [sgArea]
  have ho : 0 < sgArea true (sarea C F A) := by rw [sarea_cycle]; exact a.ocf
  rcases hFY with hy | hoF
  · have hT : InTriangle R H Y F := ⟨hHY,by rw [sarea_swap₁₂]; exact neg_pos.mpr hy,hR.2.2.2⟩
    exact interpolate hT hh.le hCFY.le hf (Or.inl hh)
  · have hT : InTriangle R A F H := ⟨hoF,hR.2.2.2,by rw [sarea_swap₁₂]; exact neg_pos.mpr hOH⟩
    exact interpolate hT ho.le hf hh.le (Or.inl ho)

end
end Heilbronn.Ten.OneCorner.Pentagon
