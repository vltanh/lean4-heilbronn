module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ContactBounds
public import Heilbronn.Nine.C1.OneLower.EightHull

/-! The actual octagon and its two central occupants. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Nine.C1OneLowerEightHull (octagonOneEach octOne_edges_lo octOne_edges_hi)
open Nine.SixBoundary (transpose)
open Nine.QuadrilateralHull (InQuad)
open TwoLowerSideTop (coordinates physicalPoint)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "W" => (![Y,Z,P,Q,R] : Fin 5 → Point)

theorem Core.hull_convex (S : Core h c d f Y Z P Q R) :
    IsConvexPolygon (octagonOneEach h c d f P Q R) := by
  have ph := (right_point_coordinates S.anchors (S.square 2) S.rightP).1
  have rh := (right_point_coordinates (anchors_transpose S.anchors)
    (unitSquare_transpose (S.square 4)) (inCell_transpose S.leftR)).1
  change R.1 < f at rh
  obtain ⟨qx,qy⟩ := TopPair.top_position S.anchors (S.square 3) S.topQ
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hh := S.anchors.1.trans_le S.anchors.2.1
  have px : 0 < P.1-c := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 93/1000).trans_le S.right_support.1)
    (mul_nonneg hc.le S.anchors.1.le)
  have ry : 0 < R.2-h := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 93/1000).trans_le S.left_support.1)
    (mul_nonneg hh.le S.anchors.2.2.2.1.le)
  have ⟨hp,hq⟩ := TopPair.competing_nonneg (S.square 2) (S.square 3) (S.square 4) ph.le rh.le qx.le qy.le
  have n₁ : 0 < sarea P D Q :=
    lt_of_le_of_ne hp (Ne.symm (S.domain.nonzero (a := 7) (b := 3) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  have n₂ : 0 < sarea Q F R :=
    lt_of_le_of_ne hq (Ne.symm (S.domain.nonzero (a := 8) (b := 4) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
  have hPxy := (S.coordinate_lowers 2).2
  change 31/288 ≤ P.2 at hPxy
  have hRxy := (S.coordinate_lowers 4).1
  change 31/288 ≤ R.1 at hRxy
  have hp' : 0 < P.2 := by linarith only [hPxy]
  have hr' : 0 < R.1 := by linarith only [hRxy]
  refine Nine.C1OneLowerTopCap.convex_of_edges (by decide) fun i k hi hk => ?_
  rcases lt_or_ge i.val 4 with h | h
  · exact octOne_edges_lo S.anchors S.rightP (S.square 2).2.1 hp' S.topQ (S.square 3).2.1 (S.square 3).2.2.2
      S.leftR hr' (S.square 4).2.2.2 n₁ n₂ px (sub_pos.mpr ph) (sub_pos.mpr qx) (sub_pos.mpr qy)
      (sub_pos.mpr rh) ry i k h hi hk
  · exact octOne_edges_hi S.anchors S.rightP (S.square 2).2.1 hp' S.topQ (S.square 3).2.1 (S.square 3).2.2.2
      S.leftR hr' (S.square 4).2.2.2 n₁ n₂ px (sub_pos.mpr ph) (sub_pos.mpr qx) (sub_pos.mpr qy)
      (sub_pos.mpr rh) ry i k h hi hk

private theorem inserted {x y G E inner T : ℝ}
    (hG : 0 < G) (hx : 0 ≤ x) (hy : 0 < y) (hE : 0 < E) (hF : 0 ≤ inner)
    (he : G*T = x*inner+y*E) : 0 < T :=
  pos_of_mul_pos_right (he.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg hx hF) (mul_pos hy hE)) hG.le

theorem Core.central_edges (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (hT : InCell h c d f (W i) .central) :
    let T := W i
    0 < sarea O C T ∧ 0 < sarea C P T ∧ 0 < sarea P D T ∧ 0 < sarea D Q T ∧
    0 < sarea Q F T ∧ 0 < sarea F R T ∧ 0 < sarea R H T ∧ 0 < sarea H O T := by
  let T := W i
  change InQuad T H C D F at hT
  obtain ⟨tx,ty⟩ := S.coordinate_lowers i
  obtain ⟨tx',ty'⟩ := S.central_upper i hi hT
  have p : P ∈ unitSquare := S.square 2
  have q : Q ∈ unitSquare := S.square 3
  have r : R ∈ unitSquare := S.square 4
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hd₁ := sub_pos.mpr (hdh.trans_lt hh)
  have hf₁ := sub_pos.mpr (hfc.trans_lt hc)
  have px : 0 < T.1 := by linarith only [tx]
  have py : 0 < T.2 := by linarith only [ty]
  have px₁ : 0 < 1-T.1 := by linarith only [tx']
  have py₁ : 0 < 1-T.2 := by linarith only [ty']
  have signed {A B X : Point} (g : sarea A B X < 0) : 0 < sarea B A X := by
    rw [sarea_swap₁₂,neg_pos]
    exact g
  have pr := signed S.rightP
  have qt := signed S.topQ
  have rl := signed S.leftR
  have ha : 0 < sarea O C T := by simp [sarea,mul_pos (hf.trans_le hfc) py]
  have hb : 0 < sarea H O T := by simp [sarea,mul_pos (hd.trans_le hdh) px]
  refine ⟨ha,?_,?_,?_,?_,?_,?_,hb⟩
  · apply inserted hd p.2.2.1 py pr hT.2.1.le
    simp only [sarea,T]
    ring
  · apply inserted (sub_pos.mpr hc) (sub_nonneg.mpr p.2.1) px₁ pr hT.2.1.le
    simp only [sarea,T]
    ring
  · apply inserted hf₁ (sub_nonneg.mpr q.2.1) px₁ qt hT.2.2.1.le
    simp only [sarea,T]
    ring
  · apply inserted hd₁ (sub_nonneg.mpr q.2.2.2) py₁ qt hT.2.2.1.le
    simp only [sarea,T]
    ring
  · apply inserted (sub_pos.mpr hh) (sub_nonneg.mpr r.2.2.2) py₁ rl hT.2.2.2.le
    simp only [sarea,T]
    ring
  · apply inserted hf r.1 px rl hT.2.2.2.le
    simp only [sarea,T]
    ring

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
