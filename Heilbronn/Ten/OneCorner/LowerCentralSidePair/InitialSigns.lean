module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.CoordinateCaps
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The directed edges of the six outer vertices and the actual initial signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open SidePairOppositeCentral (AnchorSigns anchorSigns rightSigns lower_extra_signs)
open Nine.QuadrilateralHull (InQuad)
open Cover SignTrace

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem corner_legs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (![Y,Z,P,Q,R] i) < 0 ∧ 0 < sarea O C (![Y,Z,P,Q,R] i) := by
  have ⟨hx,hy⟩ := S.coord_clearance i
  norm_num [sarea]
  constructor <;> linarith only [hx,hy]

theorem Core.inserted_edges (S : Core h c d f Y Z P Q R) {T : Point}
    (ht : 0 ≤ sarea C D T) (hy : 0 < T.2) (hx : T.1 < 1) :
    0 < sarea C Q T ∧ 0 < sarea Q D T := by
  have U : 0 < sarea D C Q := by linarith only [S.outerCost]
  have hQ : Q ∈ unitSquare := S.square 3
  have n₁ : d*sarea C Q T = Q.2*sarea C D T+T.2*sarea D C Q := by unfold sarea; ring
  have n₂ : (1-c)*sarea Q D T = (1-Q.1)*sarea C D T+(1-T.1)*sarea D C Q := by
    unfold sarea
    ring
  refine ⟨pos_of_mul_pos_right ?_ S.anchors.1.le,
    pos_of_mul_pos_right ?_ (sub_nonneg.mpr S.anchors.2.2.2.2.2.le)⟩
  · rw [n₁]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hQ.2.2.1 ht) (mul_pos hy U)
  · rw [n₂]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hQ.2.1) ht) (mul_pos (sub_pos.mpr hx) U)

private theorem flip₁ {A B X : Point} (h : 0 < sarea A B X) : sarea B A X < 0 := by
  rw [sarea_swap₁₂,neg_lt_zero]
  exact h

private theorem flip₂ {A B X : Point} (h : 0 < sarea A B X) : sarea A X B < 0 := by
  rw [sarea_swap₂₃,neg_lt_zero]
  exact h

private theorem rotate_pos {A B X : Point} (h : 0 < sarea A B X) : 0 < sarea B X A := by
  rwa [sarea_cycle]

def initial : List SFact :=
  [Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,3) true,
   Bracket.fact (0,2,4) true,
   Bracket.fact (0,1,2) false,
   Bracket.fact (0,3,8) false,
   Bracket.fact (0,4,8) false,
   Bracket.fact (0,1,8) false,
   Bracket.fact (0,3,4) true,
   Bracket.fact (0,1,3) false,
   Bracket.fact (0,1,4) false,
   Bracket.fact (2,3,8) false,
   Bracket.fact (2,4,8) false,
   Bracket.fact (1,2,8) true,
   Bracket.fact (2,3,4) true,
   Bracket.fact (1,2,3) true,
   Bracket.fact (1,2,4) true,
   Bracket.fact (3,4,8) true,
   Bracket.fact (1,3,8) false,
   Bracket.fact (1,4,8) false,
   Bracket.fact (1,3,4) true,
   Bracket.fact (0,2,5) true,
   Bracket.fact (2,5,8) false,
   Bracket.fact (3,5,8) true,
   Bracket.fact (3,4,5) true,
   Bracket.fact (1,4,5) false,
   Bracket.fact (0,1,5) false,
   Bracket.fact (1,2,5) false,
   Bracket.fact (0,2,6) true,
   Bracket.fact (2,6,8) false,
   Bracket.fact (3,6,8) true,
   Bracket.fact (3,4,6) true,
   Bracket.fact (1,4,6) false,
   Bracket.fact (0,1,6) false,
   Bracket.fact (1,2,6) true,
   Bracket.fact (2,3,6) true,
   Bracket.fact (0,2,7) true,
   Bracket.fact (2,7,8) false,
   Bracket.fact (3,7,8) true,
   Bracket.fact (3,4,7) true,
   Bracket.fact (1,4,7) false,
   Bracket.fact (0,1,7) false,
   Bracket.fact (1,2,7) true,
   Bracket.fact (2,3,7) true,
   Bracket.fact (2,3,9) false,
   Bracket.fact (3,8,9) false,
   Bracket.fact (2,8,9) true,
   Bracket.fact (0,3,9) false,
   Bracket.fact (0,8,9) true,
   Bracket.fact (0,2,9) true,
   Bracket.fact (3,4,9) true,
   Bracket.fact (1,4,9) false,
   Bracket.fact (0,1,9) false,
   Bracket.fact (0,6,7) true]

theorem Core.initial_signs (S : Core h c d f Y Z P Q R) :
    AllHold (SFact.Holds V) initial := by
  have a := anchorSigns S.anchors
  have q := rightSigns S.anchors (S.square 3) S.rightQ
  have r := rightSigns S.anchors (S.square 4) S.rightR
  have y := lower_extra_signs S.anchors S.lower
  have zc : InQuad Z H C D F := S.centralZ
  have pc : InQuad P H C D F := S.centralP
  have box := S.base_box
  have yy := S.inserted_edges y.2.2.1.le (show 0 < Y.2 by
    linarith only [S.lower_box.2.2.2.1]) (show Y.1 < 1 by linarith only [S.lower_box.2.2.1])
  have zz := S.inserted_edges zc.2.1.le (show 0 < Z.2 by
    have hh := (box 7).1
    norm_num [bounds,boundsList,coordinates] at hh
    linarith only [hh]) (show Z.1 < 1 by
    have hh := (box 6).2
    norm_num [bounds,boundsList,coordinates] at hh
    linarith only [hh])
  have pp := S.inserted_edges pc.2.1.le (show 0 < P.2 by
    have hh := (box 9).1
    norm_num [bounds,boundsList,coordinates] at hh
    linarith only [hh]) (show P.1 < 1 by
    have hh := (box 8).2
    norm_num [bounds,boundsList,coordinates] at hh
    linarith only [hh])
  intro fact hf
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro (0,2,8) true ((corner_legs S 3).2)
  · exact Bracket.fact_intro (0,2,3) true (a.ocd)
  · exact Bracket.fact_intro (0,2,4) true (a.ocf)
  · exact Bracket.fact_intro (0,1,2) false (a.ohc)
  · exact Bracket.fact_intro (0,3,8) false (q.od)
  · exact Bracket.fact_intro (0,4,8) false (q.of_)
  · exact Bracket.fact_intro (0,1,8) false ((corner_legs S 3).1)
  · exact Bracket.fact_intro (0,3,4) true (a.odf)
  · exact Bracket.fact_intro (0,1,3) false (a.ohd)
  · exact Bracket.fact_intro (0,1,4) false (a.ohf)
  · exact Bracket.fact_intro (2,3,8) false (q.cd)
  · exact Bracket.fact_intro (2,4,8) false (q.cf)
  · exact Bracket.fact_intro (1,2,8) true (q.hc)
  · exact Bracket.fact_intro (2,3,4) true (a.cdf)
  · exact Bracket.fact_intro (1,2,3) true (a.hcd)
  · exact Bracket.fact_intro (1,2,4) true (a.hcf)
  · exact Bracket.fact_intro (3,4,8) true (q.df)
  · exact Bracket.fact_intro (1,3,8) false (q.hd)
  · exact Bracket.fact_intro (1,4,8) false (q.hf)
  · exact Bracket.fact_intro (1,3,4) true (a.hdf)
  · exact Bracket.fact_intro (0,2,5) true ((corner_legs S 0).2)
  · exact Bracket.fact_intro (2,5,8) false (flip₂ yy.1)
  · exact Bracket.fact_intro (3,5,8) true (rotate_pos yy.2)
  · exact Bracket.fact_intro (3,4,5) true (y.2.2.2.1)
  · exact Bracket.fact_intro (1,4,5) false (y.2.1)
  · exact Bracket.fact_intro (0,1,5) false ((corner_legs S 0).1)
  · exact Bracket.fact_intro (1,2,5) false (y.1)
  · exact Bracket.fact_intro (0,2,6) true ((corner_legs S 1).2)
  · exact Bracket.fact_intro (2,6,8) false (flip₂ zz.1)
  · exact Bracket.fact_intro (3,6,8) true (rotate_pos zz.2)
  · exact Bracket.fact_intro (3,4,6) true (zc.2.2.1)
  · exact Bracket.fact_intro (1,4,6) false (flip₁ zc.2.2.2)
  · exact Bracket.fact_intro (0,1,6) false ((corner_legs S 1).1)
  · exact Bracket.fact_intro (1,2,6) true (zc.1)
  · exact Bracket.fact_intro (2,3,6) true (zc.2.1)
  · exact Bracket.fact_intro (0,2,7) true ((corner_legs S 2).2)
  · exact Bracket.fact_intro (2,7,8) false (flip₂ pp.1)
  · exact Bracket.fact_intro (3,7,8) true (rotate_pos pp.2)
  · exact Bracket.fact_intro (3,4,7) true (pc.2.2.1)
  · exact Bracket.fact_intro (1,4,7) false (flip₁ pc.2.2.2)
  · exact Bracket.fact_intro (0,1,7) false ((corner_legs S 2).1)
  · exact Bracket.fact_intro (1,2,7) true (pc.1)
  · exact Bracket.fact_intro (2,3,7) true (pc.2.1)
  · exact Bracket.fact_intro (2,3,9) false (flip₁ S.innerC.1)
  · exact Bracket.fact_intro (3,8,9) false (flip₁ S.innerC.2.2)
  · exact Bracket.fact_intro (2,8,9) true (S.innerC.2.1)
  · exact Bracket.fact_intro (0,3,9) false (flip₁ S.innerO.1)
  · exact Bracket.fact_intro (0,8,9) true (S.innerO.2.1)
  · exact Bracket.fact_intro (0,2,9) true ((corner_legs S 4).2)
  · exact Bracket.fact_intro (3,4,9) true (r.df)
  · exact Bracket.fact_intro (1,4,9) false (r.hf)
  · exact Bracket.fact_intro (0,1,9) false ((corner_legs S 4).1)
  · exact Bracket.fact_intro (0,6,7) true (S.radial)

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
