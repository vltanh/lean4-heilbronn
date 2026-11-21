module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.ContactBounds
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialGeometry

/-! The fixed signs of the actual anchor and cap arrangement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint left_through_lower)
open Nine.SixBoundary (transpose)
open Pentagon (ray_trans lower_upper_signs)
open SidePairOppositeCentral (anchorSigns rightSigns leftSigns lower_extra_signs)
open ThreeLowerTwoTop (top_edges top_through_y)
open ThreeLowerSide (right_edges right_through_y)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "W" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.legs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (W i) < 0 ∧ 0 < sarea O C (W i) := by
  have ⟨a,b⟩ := coord_clearance S.anchors S.square S.clearance i
  simp only [sarea]
  constructor <;> linarith only [a,b]

theorem Core.side_coordinates (S : Core h c d f Y Z P Q R) :
    c < P.1 ∧ P.2 < d ∧ R.1 < f ∧ h < R.2 := by
  have hp : 0 < P.1-c := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 93/1000).trans_le S.right_support.1)
    (mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le S.anchors.1.le)
  have hr : 0 < R.2-h := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 93/1000).trans_le S.left_support.1)
    (mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le S.anchors.2.2.2.1.le)
  exact ⟨sub_pos.mp hp,(right_point_coordinates S.anchors (S.square 2) S.rightP).1,
    (right_point_coordinates (anchors_transpose S.anchors) (unitSquare_transpose (S.square 4))
      (inCell_transpose S.leftR)).1,sub_pos.mp hr⟩

private theorem Core.cap_pairs (S : Core h c d f Y Z P Q R) :
    sarea D P Q < 0 ∧ sarea F Q R < 0 ∧ sarea D P R < 0 ∧ sarea F P R < 0 ∧
      0 < sarea C P R ∧ 0 < sarea H P R := by
  obtain ⟨px,py,rx,ry⟩ := S.side_coordinates
  have sP : P ∈ unitSquare := S.square 2
  have sQ : Q ∈ unitSquare := S.square 3
  have sR : R ∈ unitSquare := S.square 4
  have t := top_edges S.anchors sQ S.topQ
  have h (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      sarea (V i.val) (V j.val) (V k.val) ≠ 0 :=
    S.domain.nonzero i.isLt j.isLt k.isLt
      (fun e => hij (Fin.ext e)) (fun e => hjk (Fin.ext e)) (fun e => hik (Fin.ext e))
  have h₀ : sarea D P Q ≠ 0 := h 3 7 8 (by decide) (by decide) (by decide)
  have h₁ : sarea F Q R ≠ 0 := h 4 8 9 (by decide) (by decide) (by decide)
  have h₂ : sarea D P R ≠ 0 := h 3 7 9 (by decide) (by decide) (by decide)
  have h₃ : sarea F P R ≠ 0 := h 4 7 9 (by decide) (by decide) (by decide)
  have h₄ : sarea C P R ≠ 0 := h 2 7 9 (by decide) (by decide) (by decide)
  have h₅ : sarea H P R ≠ 0 := h 1 7 9 (by decide) (by decide) (by decide)
  refine ⟨lt_of_le_of_ne ?_ h₀,lt_of_le_of_ne ?_ h₁,lt_of_le_of_ne ?_ h₂,lt_of_le_of_ne ?_ h₃,
    lt_of_le_of_ne ?_ h₄.symm,lt_of_le_of_ne ?_ h₅.symm⟩ <;> unfold sarea
  · nlinarith only [mul_nonneg (sub_nonneg.mpr sP.2.1) (sub_nonneg.mpr t.above_d.le),
      mul_nonneg (sub_nonneg.mpr py.le) (sub_nonneg.mpr sQ.2.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t.beyond_f.le) (sub_nonneg.mpr sR.2.2.2),
      mul_nonneg (sub_nonneg.mpr sQ.2.2.2) (sub_nonneg.mpr rx.le)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr sP.2.1) (sub_nonneg.mpr (S.anchors.2.1.trans ry.le)),
      mul_nonneg (sub_nonneg.mpr py.le) (sub_nonneg.mpr sR.2.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans px.le)) (sub_nonneg.mpr sR.2.2.2),
      mul_nonneg (sub_nonneg.mpr sP.2.2.2) (sub_nonneg.mpr rx.le)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr px.le) sR.2.2.1,
      mul_nonneg sP.2.2.1 (sub_nonneg.mpr (rx.le.trans S.anchors.2.2.2.2.1))]
  · nlinarith only [mul_nonneg sP.1 (sub_nonneg.mpr ry.le),
      mul_nonneg (sub_nonneg.mpr (py.le.trans S.anchors.2.1)) sR.1]

end

def initial : List SFact :=
  [Bracket.fact (0,1,2) false,
   Bracket.fact (0,1,3) false,
   Bracket.fact (0,1,4) false,
   Bracket.fact (0,2,3) true,
   Bracket.fact (0,2,4) true,
   Bracket.fact (0,3,4) true,
   Bracket.fact (1,2,3) true,
   Bracket.fact (1,2,4) true,
   Bracket.fact (1,3,4) true,
   Bracket.fact (2,3,4) true,
   Bracket.fact (0,7,8) true,
   Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) true,
   Bracket.fact (3,7,8) false,
   Bracket.fact (4,8,9) false,
   Bracket.fact (3,7,9) false,
   Bracket.fact (4,7,9) false,
   Bracket.fact (2,7,9) true,
   Bracket.fact (1,7,9) true,
   Bracket.fact (0,1,5) false,
   Bracket.fact (0,2,5) true,
   Bracket.fact (1,2,5) false,
   Bracket.fact (1,4,5) false,
   Bracket.fact (2,3,5) true,
   Bracket.fact (3,4,5) true,
   Bracket.fact (1,3,5) false,
   Bracket.fact (2,4,5) true,
   Bracket.fact (0,1,6) false,
   Bracket.fact (0,2,6) true,
   Bracket.fact (1,2,6) true,
   Bracket.fact (1,4,6) false,
   Bracket.fact (2,3,6) true,
   Bracket.fact (3,4,6) true,
   Bracket.fact (0,1,7) false,
   Bracket.fact (0,2,7) true,
   Bracket.fact (1,2,7) true,
   Bracket.fact (1,4,7) false,
   Bracket.fact (2,3,7) false,
   Bracket.fact (3,4,7) true,
   Bracket.fact (0,3,7) false,
   Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false,
   Bracket.fact (0,1,8) false,
   Bracket.fact (0,2,8) true,
   Bracket.fact (1,2,8) true,
   Bracket.fact (1,4,8) false,
   Bracket.fact (2,3,8) true,
   Bracket.fact (3,4,8) false,
   Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) false,
   Bracket.fact (0,1,9) false,
   Bracket.fact (0,2,9) true,
   Bracket.fact (1,2,9) true,
   Bracket.fact (1,4,9) true,
   Bracket.fact (2,3,9) true,
   Bracket.fact (3,4,9) true,
   Bracket.fact (0,3,9) true,
   Bracket.fact (0,4,9) true,
   Bracket.fact (1,3,9) true,
   Bracket.fact (2,4,9) true,
   Bracket.fact (1,5,6) true,
   Bracket.fact (2,5,6) false,
   Bracket.fact (1,5,7) true,
   Bracket.fact (2,5,7) false,
   Bracket.fact (1,5,8) true,
   Bracket.fact (2,5,8) false,
   Bracket.fact (1,5,9) true,
   Bracket.fact (2,5,9) false,
   Bracket.fact (3,5,7) true,
   Bracket.fact (4,5,7) true,
   Bracket.fact (4,5,8) true,
   Bracket.fact (3,5,8) false,
   Bracket.fact (3,5,9) false,
   Bracket.fact (4,5,9) false]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.initial_signs (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) initial := by
  have a := anchorSigns S.anchors
  have r := rightSigns S.anchors (S.square 2) S.rightP
  have l := leftSigns S.anchors (S.square 4) S.leftR
  have t := top_edges S.anchors (S.square 3) S.topQ
  have sP : P ∈ unitSquare := S.square 2
  have sQ : Q ∈ unitSquare := S.square 3
  have sR : R ∈ unitSquare := S.square 4
  have hpD : 0 < sarea O P D := by rw [sarea_swap₂₃,neg_pos]; exact r.od
  have hqF : 0 < sarea O Q F := by rw [sarea_swap₂₃,neg_pos]; exact t.of_line
  have px : 0 < P.1 := (by norm_num : (0:ℝ) < 31/292).trans_le (S.coordinate_lowers 2).1
  have qx : 0 < Q.1 := (by norm_num : (0:ℝ) < 31/292).trans_le (S.coordinate_lowers 3).1
  have hpq := ray_trans px (by norm_num : 0 ≤ D.1) sQ.1 hpD t.od
  have hqr := ray_trans qx S.anchors.2.2.2.1.le sR.1 hqF l.of_
  have hpr := ray_trans px sQ.1 sR.1 hpq hqr
  obtain ⟨dpq,fqr,dpr,fpr,cpr,hpr₂⟩ := S.cap_pairs
  obtain ⟨yHC,yHF,yCD,yDF,yHD,yCF⟩ := lower_extra_signs S.anchors S.lowerY
  have hzHF : sarea (0,h) F Z < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.centralZ.2.2.2
  have hqHF : sarea (0,h) F Q < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact t.fh
  have legY := S.legs 0
  have legZ := S.legs 1
  have legP := S.legs 2
  have legQ := S.legs 3
  have legR := S.legs 4
  have crossZ := lower_upper_signs S.anchors S.lowerY (S.square 1) S.centralZ.1
  have crossP := lower_upper_signs S.anchors S.lowerY sP r.hc
  have crossQ := lower_upper_signs S.anchors S.lowerY sQ t.hc
  have crossR := lower_upper_signs S.anchors S.lowerY sR l.hc
  obtain ⟨fyp,dyp⟩ := right_through_y S.anchors S.lowerY sP (right_edges S.anchors sP S.rightP)
  obtain ⟨fyq,dyq⟩ := top_through_y S.anchors S.lowerY sQ t
  obtain ⟨fyr,dyr⟩ := left_through_lower S.anchors S.lowerY sR S.leftR
  intro u hu
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro _ _ a.ohc
  · exact Bracket.fact_intro _ _ a.ohd
  · exact Bracket.fact_intro _ _ a.ohf
  · exact Bracket.fact_intro _ _ a.ocd
  · exact Bracket.fact_intro _ _ a.ocf
  · exact Bracket.fact_intro _ _ a.odf
  · exact Bracket.fact_intro _ _ a.hcd
  · exact Bracket.fact_intro _ _ a.hcf
  · exact Bracket.fact_intro _ _ a.hdf
  · exact Bracket.fact_intro _ _ a.cdf
  · exact Bracket.fact_intro _ _ hpq
  · exact Bracket.fact_intro _ _ hpr
  · exact Bracket.fact_intro _ _ hqr
  · exact Bracket.fact_intro _ _ dpq
  · exact Bracket.fact_intro _ _ fqr
  · exact Bracket.fact_intro _ _ dpr
  · exact Bracket.fact_intro _ _ fpr
  · exact Bracket.fact_intro _ _ cpr
  · exact Bracket.fact_intro _ _ hpr₂
  · exact Bracket.fact_intro _ _ legY.1
  · exact Bracket.fact_intro _ _ legY.2
  · exact Bracket.fact_intro _ _ yHC
  · exact Bracket.fact_intro _ _ yHF
  · exact Bracket.fact_intro _ _ yCD
  · exact Bracket.fact_intro _ _ yDF
  · exact Bracket.fact_intro _ _ yHD
  · exact Bracket.fact_intro _ _ yCF
  · exact Bracket.fact_intro _ _ legZ.1
  · exact Bracket.fact_intro _ _ legZ.2
  · exact Bracket.fact_intro _ _ S.centralZ.1
  · exact Bracket.fact_intro _ _ hzHF
  · exact Bracket.fact_intro _ _ S.centralZ.2.1
  · exact Bracket.fact_intro _ _ S.centralZ.2.2.1
  · exact Bracket.fact_intro _ _ legP.1
  · exact Bracket.fact_intro _ _ legP.2
  · exact Bracket.fact_intro _ _ r.hc
  · exact Bracket.fact_intro _ _ r.hf
  · exact Bracket.fact_intro _ _ r.cd
  · exact Bracket.fact_intro _ _ r.df
  · exact Bracket.fact_intro _ _ r.od
  · exact Bracket.fact_intro _ _ r.of_
  · exact Bracket.fact_intro _ _ r.hd
  · exact Bracket.fact_intro _ _ r.cf
  · exact Bracket.fact_intro _ _ legQ.1
  · exact Bracket.fact_intro _ _ legQ.2
  · exact Bracket.fact_intro _ _ t.hc
  · exact Bracket.fact_intro _ _ hqHF
  · exact Bracket.fact_intro _ _ t.cd
  · exact Bracket.fact_intro _ _ t.df
  · exact Bracket.fact_intro _ _ t.od
  · exact Bracket.fact_intro _ _ t.of_line
  · exact Bracket.fact_intro _ _ t.hd
  · exact Bracket.fact_intro _ _ t.cf
  · exact Bracket.fact_intro _ _ legR.1
  · exact Bracket.fact_intro _ _ legR.2
  · exact Bracket.fact_intro _ _ l.hc
  · exact Bracket.fact_intro _ _ l.hf
  · exact Bracket.fact_intro _ _ l.cd
  · exact Bracket.fact_intro _ _ l.df
  · exact Bracket.fact_intro _ _ l.od
  · exact Bracket.fact_intro _ _ l.of_
  · exact Bracket.fact_intro _ _ l.hd
  · exact Bracket.fact_intro _ _ l.cf
  · exact Bracket.fact_intro _ _ crossZ.1
  · exact Bracket.fact_intro _ _ crossZ.2
  · exact Bracket.fact_intro _ _ crossP.1
  · exact Bracket.fact_intro _ _ crossP.2
  · exact Bracket.fact_intro _ _ crossQ.1
  · exact Bracket.fact_intro _ _ crossQ.2
  · exact Bracket.fact_intro _ _ crossR.1
  · exact Bracket.fact_intro _ _ crossR.2
  · exact Bracket.fact_intro _ _ dyp
  · exact Bracket.fact_intro _ _ fyp
  · exact Bracket.fact_intro _ _ fyq
  · exact Bracket.fact_intro _ _ dyq
  · exact Bracket.fact_intro _ _ dyr
  · exact Bracket.fact_intro _ _ fyr

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
