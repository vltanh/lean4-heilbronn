module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.Box
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.InitialSigns
public import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideSigns
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Setting

/-! Initial determinant signs for the ordered right pair and the one lower point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (lower_upper_signs)
open SidePairOppositeCentral (anchorSigns rightSigns lower_extra_signs)
open ThreeLowerTwoTop (top_edges top_through_y)
open ThreeLowerSide (right_edges right_through_y)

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
   Bracket.fact (2,7,8) true,
   Bracket.fact (3,7,9) false,
   Bracket.fact (3,8,9) false,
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
   Bracket.fact (2,3,8) false,
   Bracket.fact (3,4,8) true,
   Bracket.fact (0,3,8) false,
   Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) false,
   Bracket.fact (2,4,8) false,
   Bracket.fact (0,1,9) false,
   Bracket.fact (0,2,9) true,
   Bracket.fact (1,2,9) true,
   Bracket.fact (1,4,9) false,
   Bracket.fact (2,3,9) true,
   Bracket.fact (3,4,9) false,
   Bracket.fact (0,3,9) true,
   Bracket.fact (0,4,9) false,
   Bracket.fact (1,3,9) true,
   Bracket.fact (2,4,9) false,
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
   Bracket.fact (3,5,8) true,
   Bracket.fact (4,5,8) true,
   Bracket.fact (4,5,9) true,
   Bracket.fact (3,5,9) false]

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
  have q := rightSigns S.anchors (S.square 3) S.rightQ
  have t : ThreeLowerTwoTop.TopEdges h c d f R := top_edges S.anchors (S.square 4) S.topR
  have sP : P ∈ unitSquare := S.square 2
  have sQ : Q ∈ unitSquare := S.square 3
  have sR : R ∈ unitSquare := S.square 4
  have right {T : Point} (sq : T ∈ unitSquare) (reg : InCell h c d f T .right)
      (hx : 0 < T.1) (hn : sarea D T R ≠ 0) : 0 < sarea O T R ∧ sarea D T R < 0 := by
    obtain ⟨hy,hRay⟩ := right_point_coordinates S.anchors sq reg
    have e : sarea O T R = T.1*sarea O D R - R.1*sarea O D T := by unfold sarea; ring
    refine ⟨by rw [e]; linarith only [mul_pos hx t.od,mul_nonpos_of_nonneg_of_nonpos sR.1 hRay.le],
      lt_of_le_of_ne ?_ hn⟩
    dsimp [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr sq.2.1) (sub_nonneg.mpr t.above_d.le),
      mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr sR.2.1)]
  have kp : (93/1000 : ℝ) ≤ P.1 := (S.coordinates_lower 2).1
  have pr := right sP S.rightP (by linarith only [kp])
    (S.domain.nonzero (a := 3) (b := 7) (c := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have kq : (93/1000 : ℝ) ≤ Q.1 := (S.coordinates_lower 3).1
  have qr := right sQ S.rightQ (by linarith only [kq])
    (S.domain.nonzero (a := 3) (b := 8) (c := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have dpq : sarea D P Q < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.innerC.2.2
  obtain ⟨yHC,yHF,yCD,yDF,yHD,yCF⟩ := lower_extra_signs S.anchors S.lowerY
  have hzHF : sarea (0,h) F Z < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.centralZ.2.2.2
  have hrHF : sarea (0,h) F R < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact t.fh
  have legY := S.toSideCore.leg_signs 0
  have legZ := S.toSideCore.leg_signs 1
  have legP := S.toSideCore.leg_signs 2
  have legQ := S.toSideCore.leg_signs 3
  have legR := S.toSideCore.leg_signs 4
  have crossZ := lower_upper_signs S.anchors S.lowerY (S.square 1) S.centralZ.1
  have crossP := lower_upper_signs S.anchors S.lowerY sP r.hc
  have crossQ := lower_upper_signs S.anchors S.lowerY sQ q.hc
  have crossR := lower_upper_signs S.anchors S.lowerY sR t.hc
  obtain ⟨fyp,dyp⟩ := right_through_y S.anchors S.lowerY sP (right_edges S.anchors sP S.rightP)
  obtain ⟨fyq,dyq⟩ := right_through_y S.anchors S.lowerY sQ (right_edges S.anchors sQ S.rightQ)
  obtain ⟨fyr,dyr⟩ := top_through_y S.anchors S.lowerY sR t
  intro u hu
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Bracket.fact_intro _ _ S.innerO.2.1
  · exact Bracket.fact_intro _ _ pr.1
  · exact Bracket.fact_intro _ _ qr.1
  · exact Bracket.fact_intro _ _ dpq
  · exact Bracket.fact_intro _ _ S.innerC.2.1
  · exact Bracket.fact_intro _ _ pr.2
  · exact Bracket.fact_intro _ _ qr.2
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
  · exact Bracket.fact_intro _ _ q.hc
  · exact Bracket.fact_intro _ _ q.hf
  · exact Bracket.fact_intro _ _ q.cd
  · exact Bracket.fact_intro _ _ q.df
  · exact Bracket.fact_intro _ _ q.od
  · exact Bracket.fact_intro _ _ q.of_
  · exact Bracket.fact_intro _ _ q.hd
  · exact Bracket.fact_intro _ _ q.cf
  · exact Bracket.fact_intro _ _ legR.1
  · exact Bracket.fact_intro _ _ legR.2
  · exact Bracket.fact_intro _ _ t.hc
  · exact Bracket.fact_intro _ _ hrHF
  · exact Bracket.fact_intro _ _ t.cd
  · exact Bracket.fact_intro _ _ t.df
  · exact Bracket.fact_intro _ _ t.od
  · exact Bracket.fact_intro _ _ t.of_line
  · exact Bracket.fact_intro _ _ t.hd
  · exact Bracket.fact_intro _ _ t.cf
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
  · exact Bracket.fact_intro _ _ dyq
  · exact Bracket.fact_intro _ _ fyq
  · exact Bracket.fact_intro _ _ fyr
  · exact Bracket.fact_intro _ _ dyr

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
