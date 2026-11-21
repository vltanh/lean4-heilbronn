module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Setting
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Area costs and positional bounds of the two lower points and upper pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Nine.SixBoundary (transpose)
open Nine.OppositeCorners (three_le_of_inTriangle)
open SidePairOppositeCentral (lower_extra_signs)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "U" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "W" => config h c d f U
local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

def orderedIndices : Fin 10 → Fin 10 := ![0,4,1,2,3,5,6,7,8,9]

theorem physical_eq (i : Fin 10) : V i.val = W (orderedIndices i) := by
  fin_cases i <;> rfl

theorem LowerFrame.min_physical (S : LowerFrame h c d f Y Z P Q R) :
    93/2000 ≤ minTriangleArea (fun i : Fin 10 => V i.val) :=
  min_sub S.clearance _ orderedIndices (by decide) (by decide) physical_eq

theorem LowerFrame.square_physical (S : LowerFrame h c d f Y Z P Q R)
    (i : Fin 10) : V i.val ∈ unitSquare := by
  rw [physical_eq]
  exact config_mem S.anchors S.square (orderedIndices i)

theorem LowerFrame.nonzero (S : LowerFrame h c d f Y Z P Q R) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (V i) (V j) (V k) ≠ 0 :=
  sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le S.min_physical)
    ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun e => hij (congrArg Fin.val e))
    (fun e => hjk (congrArg Fin.val e)) (fun e => hik (congrArg Fin.val e))

theorem LowerFrame.lower_product (S : LowerFrame h c d f Y Z P Q R) : ρ < h*c := by
  have hlo := lower_pair_area S.anchors S.clearance (i := 0) (j := 1) (by decide) S.lowerY S.lowerZ
  have hroot : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hlo,hroot]

structure LowerSlacks (h c : ℝ) (Y Z : Point) : Prop where
  fan : 3*s ≤ h*Y.1
  ray_gap : 2*s ≤ h*(Y.1-Z.1)
  roomYx : 2*s ≤ h*(c-Y.1)
  roomYy : 4*s ≤ c*(h-Y.2)
  Yy : s ≤ c*Y.2
  Zx : s ≤ h*Z.1
  Zy : s ≤ c*Z.2
  roomZx : 2*s ≤ h*(c-Z.1)
  roomZy : 2*s ≤ c*(h-Z.2)
  sumY : Y.1+Y.2 ≤ 1-s
  sumZ : Z.1+Z.2 ≤ 1-s

theorem LowerFrame.lower_slacks (S : LowerFrame h c d f Y Z P Q R) :
    LowerSlacks h c Y Z := by
  have h₁ : s ≤ sarea H O Z := signed_clearance S.clearance 4 0 6 (by decide) (by decide) (by decide) S.fan.1
  have h₂ : s ≤ sarea O Y Z := signed_clearance S.clearance 0 5 6 (by decide) (by decide) (by decide) S.fan.2.1
  have h₃ : s ≤ sarea Y H Z := signed_clearance S.clearance 5 4 6 (by decide) (by decide) (by decide) S.fan.2.2
  have hCY : s ≤ sarea C H Y := signed_clearance S.clearance 1 4 5 (by decide) (by decide) (by decide) S.lowerY.2.1
  have hCZ : s ≤ sarea C H Z := signed_clearance S.clearance 1 4 6 (by decide) (by decide) (by decide) S.lowerZ.2.1
  have hY := (coord_clearance S.anchors S.square S.clearance 0).2
  have hZ := (coord_clearance S.anchors S.square S.clearance 1).2
  change s ≤ c*Y.2 at hY
  change s ≤ c*Z.2 at hZ
  simp only [sarea] at h₁ h₂ h₃ hCY hCZ
  have fan : 3*s ≤ h*Y.1 := by nlinarith only [h₁,h₂,h₃]
  have e (T : Point) (hT : T ∈ unitSquare) (hlo : s ≤ h*c-h*T.1-c*T.2) :
      T.1+T.2 ≤ 1-s := by
    have ha := S.anchors
    have hh := ha.1.trans_le ha.2.1
    have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
    have hp₁ : h*c ≤ 1 := by
      simpa using mul_le_mul ha.2.2.1.le ha.2.2.2.2.2.le hc.le (by norm_num : (0:ℝ) ≤ 1)
    have hg : s ≤ (h*c)*(1-T.1-T.2) := by
      nlinarith only [hlo,mul_nonneg (mul_nonneg hh.le hT.1) (sub_nonneg.mpr ha.2.2.2.2.2.le),
        mul_nonneg (mul_nonneg hc.le hT.2.2.1) (sub_nonneg.mpr ha.2.2.1.le)]
    have hgap : 0 ≤ 1-T.1-T.2 := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hg) (mul_pos hh hc)
    nlinarith only [hg,mul_nonneg (sub_nonneg.mpr hp₁) hgap]
  exact ⟨fan,by nlinarith only [h₂,h₃],by nlinarith only [hCY,hY],by nlinarith only [hCY,fan],
    hY,by nlinarith only [h₁],hZ,by nlinarith only [hCZ,hZ],by nlinarith only [hCZ,h₁],
    e Y (S.square 0) (by nlinarith only [hCY]),e Z (S.square 1) (by nlinarith only [hCZ])⟩

theorem Frame.min_physical {side : Bool} (S : Frame h c d f Y Z P Q R side) :
    93/2000 ≤ minTriangleArea (fun i : Fin 10 => V i.val) :=
  S.toLowerFrame.min_physical

theorem Frame.square_physical {side : Bool} (S : Frame h c d f Y Z P Q R side)
    (i : Fin 10) : V i.val ∈ unitSquare :=
  S.toLowerFrame.square_physical i

theorem Frame.nonzero {side : Bool} (S : Frame h c d f Y Z P Q R side) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (V i) (V j) (V k) ≠ 0 :=
  S.toLowerFrame.nonzero hi hj hk hij hjk hik

theorem Frame.lower_product {side : Bool} (S : Frame h c d f Y Z P Q R side) : ρ < h*c :=
  S.toLowerFrame.lower_product

theorem Frame.lower_slacks {side : Bool} (S : Frame h c d f Y Z P Q R side) :
    LowerSlacks h c Y Z :=
  S.toLowerFrame.lower_slacks

structure RowFrame (h c d f : ℝ) (Y Z P Q R : Point) (r : Row) : Prop where
  frame : Frame h c d f Y Z P Q R r.right
  sideBox : if r.right then SideBox h c d f else SideBox c h f d
  capCost : 3*s ≤ (1-d)*(1-f)
  nested : Nested d f
    (physicalPoint (coordinates h c d f Y Z P Q R) r.inner)
    (physicalPoint (coordinates h c d f Y Z P Q R) r.outer)

theorem Frame.choose_row {side : Bool} (S : Frame h c d f Y Z P Q R side) :
    ∃ r : Row, RowFrame h c d f Y Z P Q R r := by
  cases side
  · have hm : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ U)) := by
      rw [minTriangleArea_transpose]
      exact S.clearance
    have ⟨hp,hq,hr⟩ := S.caps
    have ht := triangular_cap (anchors_transpose S.anchors)
      (fun i => unitSquare_transpose (S.square i)) hm (by simpa [mul_comm] using S.lower_product)
      (p := 4) (q := 2) (r := 3) (by decide)
      (inCell_transpose (k := .left) hr) (inCell_transpose (k := .top) hp) (inCell_transpose (k := .top) hq)
    obtain ⟨hb,hcost,hcase⟩ := ht
    have hcost' : 3*s ≤ (1-d)*(1-f) := by simpa [mul_comm] using hcost
    rcases hcase with m | p
    · exact ⟨.TTLm,⟨S,hb,hcost',m.transpose⟩⟩
    · exact ⟨.TTLp,⟨S,hb,hcost',p.transpose⟩⟩
  · have ⟨hp,hq,hr⟩ := S.caps
    obtain ⟨hb,hcost,hcase⟩ := triangular_cap S.anchors S.square S.clearance S.lower_product
      (p := 2) (q := 3) (r := 4) (by decide) hp hq hr
    rcases hcase with m | p
    · exact ⟨.RTTm,⟨S,hb,hcost,m⟩⟩
    · exact ⟨.RTTp,⟨S,hb,hcost,p⟩⟩

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
