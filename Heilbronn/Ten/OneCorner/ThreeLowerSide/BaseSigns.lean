module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Bounds

/-! The starting sign table for each mixed pair of upper placements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon Cover SignTrace
open Nine.SixBoundary (transpose sarea_transpose)

def Location.hfSign (p : Location) : Bool := decide (p = .left)
def Location.cdSign (p : Location) : Bool := decide (p ≠ .right)
def Location.dfSign (p : Location) : Bool := decide (p ≠ .top)

def edgeWord (p q : Location) : EdgeWord :=
  ⟨p.hfSign,p.cdSign,p.dfSign,q.hfSign,q.cdSign,q.dfSign⟩

def capSigns (i : ℕ) : Location → List SFact
  | .central => []
  | .right => [
    orient 0 3 i false, orient 0 4 i false, orient 1 3 i false, orient 2 4 i false,
    orient 4 5 i true, orient 3 5 i true, orient 0 5 i false]
  | .top => [
    orient 0 3 i true, orient 0 4 i false, orient 1 3 i true, orient 2 4 i false,
    orient 4 5 i true, orient 3 5 i false]
  | .left => [
    orient 0 3 i true, orient 0 4 i true, orient 1 3 i true, orient 2 4 i true,
    orient 4 5 i false, orient 3 5 i false, orient 0 5 i true]

def startSigns (p q : Location) : List SFact :=
  placementSigns (edgeWord p q) ++ (capSigns 8 p ++ capSigns 9 q)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem cap_signs_at (S : LowerCore h c d f X Y Z P Q) (r : Fin 2) (p : Location)
    (hp : InCell h c d f (W (upperIndex r)) p.cell) :
    OrientHolds p.hfSign (sarea H F (W (upperIndex r))) ∧
    OrientHolds p.cdSign (sarea C D (W (upperIndex r))) ∧
    OrientHolds p.dfSign (sarea D F (W (upperIndex r))) ∧
    AllHold (SFact.Holds V) (capSigns (8+r.val) p) := by
  let R := W (upperIndex r)
  let i := 8+r.val
  have e : V i = R := by fin_cases r <;> rfl
  have mk {a b : ℕ} {sg : Bool} (h : OrientHolds sg (sarea (V a) (V b) R)) :
      SFact.Holds V (orient a b i sg) := by
    apply Bracket.fact_intro (a,b,i) sg
    change OrientHolds sg (sarea (V a) (V b) (V i))
    rwa [e]
  have ha := S.anchors
  have hs := S.square (upperIndex r)
  have hy := S.lowerMesh.y_in
  cases p
  · have he : Nine.QuadrilateralHull.InQuad R H C D F := hp
    have hf : sarea H F R < 0 := by rw [sarea_swap₁₂ F H R,neg_lt_zero]; exact he.2.2.2
    exact ⟨hf,he.2.1,he.2.2.1,by simp [capSigns,AllHold]⟩
  · have he := right_edges ha hs hp
    have ⟨fy,dy⟩ := right_through_y ha hy hs he
    have oy := ray_right_at S r hp
    simp only [capSigns,AllHold,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨he.hf,he.cd,he.df,mk (a := 0) (b := 3) (sg := false) he.od,
      mk (a := 0) (b := 4) (sg := false) he.of_line,mk (a := 1) (b := 3) (sg := false) he.hd,
      mk (a := 2) (b := 4) (sg := false) he.cf,mk (a := 4) (b := 5) (sg := true) fy,
      mk (a := 3) (b := 5) (sg := true) dy,mk (a := 0) (b := 5) (sg := false) oy⟩
  · have he := ThreeLowerTwoTop.top_edges ha hs hp
    have ⟨fy,dy⟩ := ThreeLowerTwoTop.top_through_y ha hy hs he
    have hf : sarea H F R < 0 := by rw [sarea_swap₁₂ F H R,neg_lt_zero]; exact he.fh
    simp only [capSigns,AllHold,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hf,he.cd,he.df,mk (a := 0) (b := 3) (sg := true) he.od,
      mk (a := 0) (b := 4) (sg := false) he.of_line,mk (a := 1) (b := 3) (sg := true) he.hd,
      mk (a := 2) (b := 4) (sg := false) he.cf,mk (a := 4) (b := 5) (sg := true) fy,
      mk (a := 3) (b := 5) (sg := false) dy⟩
  · have he := left_as_right ha hs hp
    have hy' : InTriangle (transpose Y) (0,0) (h,0) (0,c) :=
      inCell_transpose (k := .lower) (d := d) (f := f) hy
    have ⟨fy,dy⟩ := right_through_y (anchors_transpose ha) hy' (unitSquare_transpose hs) he
    have oy := ray_left_at S r hp
    have hf := he.cd
    have cd := he.hf
    have df := he.df
    have od := he.of_line
    have of' := he.od
    have hd := he.cf
    have cf := he.hd
    simp only [sarea,transpose] at hf cd df od of' hd cf fy dy
    have hf' : 0 < sarea H F R := by simp only [sarea]; linarith only [hf]
    have cd' : 0 < sarea C D R := by simp only [sarea]; linarith only [cd]
    have df' : 0 < sarea D F R := by simp only [sarea]; linarith only [df]
    have od' : 0 < sarea O D R := by simp only [sarea]; linarith only [od]
    have of'' : 0 < sarea O F R := by simp only [sarea]; linarith only [of']
    have hd' : 0 < sarea H D R := by simp only [sarea]; linarith only [hd]
    have cf' : 0 < sarea C F R := by simp only [sarea]; linarith only [cf]
    have fy' : sarea F Y R < 0 := by simp only [sarea]; linarith only [dy]
    have dy' : sarea D Y R < 0 := by simp only [sarea]; linarith only [fy]
    simp only [capSigns,AllHold,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hf',cd',df',mk (a := 0) (b := 3) (sg := true) od',
      mk (a := 0) (b := 4) (sg := true) of'',mk (a := 1) (b := 3) (sg := true) hd',
      mk (a := 2) (b := 4) (sg := true) cf',mk (a := 4) (b := 5) (sg := false) fy',
      mk (a := 3) (b := 5) (sg := false) dy',mk (a := 0) (b := 5) (sg := true) oy⟩

theorem Frame.base_signs {p q : Location} (S : Frame h c d f X Y Z P Q p q) (huv : Y.2 ≤ Y.1) :
    AllHold (SFact.Holds V) (startSigns p q) := by
  have ⟨hFP,hCP,hDP,hP⟩ := cap_signs_at S.lower 0 p S.locP
  have ⟨hFQ,hCQ,hDQ,hQ⟩ := cap_signs_at S.lower 1 q S.locQ
  exact (S.lower.placement_signs huv (word := edgeWord p q) hFP hCP hDP hFQ hCQ hDQ).append (hP.append hQ)

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
