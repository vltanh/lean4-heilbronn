module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((28043/100000),(907/1000)), ((120139/1000000),(138613/200000)), ((21133/200000),(788577/1000000)), ((398863/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(157/250))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 2 0 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 4 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 2 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 7 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 1 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 1 2 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 4 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 4 1 3 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 1 3 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 1 5 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 3 5 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,3,4,5)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (3,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 0 7 8 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,4,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,4,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 7 1 2 4 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 1 3 2 5 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 4 0 5 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 1 3 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,4,8,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,4,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,3,8) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 4 8 0 1 3 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (4,5,7,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def terms82 : SignedPoly := [((1),[(1,7,8),(0,1,7)]), ((-1023/1000),[(1,7,8)]), ((1023/1000),[(0,7,8)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 8) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation83 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 3 7 1 2 4 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,1,4,5)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (3,5,7) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 4 1 3 7 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 3 7 1 2 8 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 8],⟨areaIndex (3,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 34, 31],⟨areaIndex (3,4,7),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 18],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 36, 17],⟨areaIndex (1,5,7),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 32, 56, 40, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 36, 41, 40, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 34, 37, 36, 8],⟨areaIndex (1,7,9),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 21, 40, 33, 8],⟨areaIndex (2,3,7),true,(93693/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 22, 41, 25, 9],⟨areaIndex (3,4,7),true,(204283/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 30, 37, 31, 12],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 40, 54, 43, 8],⟨areaIndex (0,1,7),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[36, 18, 31, 24, 10],⟨areaIndex (2,5,8),true,(117491/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(117491/1000000)⟩, ⟨areaIndex (0,1,7),true,(19871/200000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(204283/1000000)⟩, ⟨areaIndex (2,3,7),true,(93693/1000000)⟩, ⟨areaIndex (1,7,9),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,5,7),false,(618171/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (3,4,7),false,(104461/200000)⟩, ⟨areaIndex (3,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 33, 54, 48, 12],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 49, 3, 66, 52, 51, 18],⟨areaIndex (1,2,8),true,(1728/15625)⟩⟩,
   .regular ⟨.polynomial 14,[22, 45, 20, 49, 4, 47, 11],⟨areaIndex (4,7,9),true,(23729/200000)⟩⟩, .regular ⟨.polynomial 15,[33, 67, 54, 53, 2, 44, 15],⟨areaIndex (0,2,8),true,(130629/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 35, 58, 53, 11, 39, 16],⟨areaIndex (0,2,7),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 25, 31, 46, 50, 26, 13],⟨areaIndex (3,4,8),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 25, 48, 31, 51, 27, 16],⟨areaIndex (1,5,8),true,(11863/62500)⟩⟩, .regular ⟨.polynomial 19,[8, 67, 52],⟨areaIndex (0,1,3),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 63, 42],⟨areaIndex (0,2,4),true,(316629/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 64, 3],⟨areaIndex (0,3,4),true,(346373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 51, 44],⟨areaIndex (1,2,4),true,(18537/62500)⟩⟩, .regular ⟨.polynomial 23,[25, 56, 14],⟨areaIndex (1,4,7),false,(298511/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(298511/500000)⟩, ⟨areaIndex (1,2,4),true,(18537/62500)⟩, ⟨areaIndex (0,3,4),true,(346373/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(316629/1000000)⟩, ⟨areaIndex (0,1,3),true,(57071/200000)⟩, ⟨areaIndex (1,5,8),true,(11863/62500)⟩,
   ⟨areaIndex (3,4,8),true,(160373/1000000)⟩, ⟨areaIndex (0,2,7),true,(93129/1000000)⟩, ⟨areaIndex (0,2,8),true,(130629/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23729/200000)⟩, ⟨areaIndex (1,2,8),true,(1728/15625)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[26, 53, 6],⟨areaIndex (1,3,8),false,(160233/250000)⟩⟩, .regular ⟨.polynomial 25,[52, 18, 31],⟨areaIndex (1,8,9),true,(287183/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 49, 17],⟨areaIndex (2,3,4),true,(6109/15625)⟩⟩, .regular ⟨.polynomial 27,[19, 47, 39],⟨areaIndex (2,3,8),true,(279693/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 16, 37],⟨areaIndex (2,4,5),true,(303491/1000000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,1,3),false,(653627/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (0,3,4),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 30,[66],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .support 31 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [78, 2] ⟨areaIndex (1,3,9),true,(50369/500000)⟩, .support 32 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [43, 9] ⟨areaIndex (1,4,5),true,(4647/40000)⟩,
   .regular ⟨.polynomial 33,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,5),true,(4647/40000)⟩,
   ⟨areaIndex (1,3,9),true,(50369/500000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(142929/200000)⟩,
   ⟨areaIndex (0,1,3),false,(653627/1000000)⟩, ⟨areaIndex (2,4,5),true,(303491/1000000)⟩, ⟨areaIndex (2,3,8),true,(279693/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(6109/15625)⟩, ⟨areaIndex (1,8,9),true,(287183/1000000)⟩, ⟨areaIndex (1,3,8),false,(160233/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[9],⟨areaIndex (2,4,5),false,(9516/15625)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,3,4),false,(696509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[8, 71, 86, 27, 6, 7],⟨areaIndex (0,4,7),false,(27741/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[0, 47, 80, 82, 81, 24],⟨areaIndex (4,8,9),true,(136217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 25, 80, 84, 93, 17, 76],⟨areaIndex (1,2,7),true,(7157/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[46, 1, 80, 84, 94, 18, 77],⟨areaIndex (1,2,8),true,(157537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[45, 64, 71, 0, 46, 4],⟨areaIndex (2,3,8),false,(612723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[45, 34, 73, 76, 77, 9],⟨areaIndex (1,5,7),true,(228591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, false⟩,[46, 35, 74, 77, 11, 72],⟨areaIndex (1,7,9),true,(103597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[47, 36, 75, 78, 46, 62],⟨areaIndex (3,5,7),false,(568623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[48, 28, 75, 78, 97, 95, 91],⟨areaIndex (0,5,8),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[48, 61, 3, 80, 15, 16, 92],⟨areaIndex (0,4,7),false,(104729/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(104729/200000)⟩, ⟨areaIndex (0,5,8),true,(56171/500000)⟩, ⟨areaIndex (3,5,7),false,(568623/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(103597/1000000)⟩, ⟨areaIndex (1,5,7),true,(228591/1000000)⟩, ⟨areaIndex (2,3,8),false,(612723/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(157537/1000000)⟩, ⟨areaIndex (1,2,7),true,(7157/62500)⟩, ⟨areaIndex (4,8,9),true,(136217/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(27741/50000)⟩, ⟨areaIndex (2,3,4),false,(696509/1000000)⟩, ⟨areaIndex (2,4,5),false,(9516/15625)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[49, 62, 4, 81, 50, 14],⟨areaIndex (1,4,7),false,(54741/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[24, 61, 76, 82, 85, 73, 67],⟨areaIndex (2,7,9),true,(29997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[1, 58, 77, 79, 78, 35],⟨areaIndex (4,8,9),true,(138061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[51, 0, 25, 80, 51],⟨areaIndex (1,8,9),false,(165811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[0, 58, 7, 79, 80, 1],⟨areaIndex (4,7,9),true,(118877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[15, 44, 76, 45, 79, 24],⟨areaIndex (2,5,7),true,(133489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[16, 45, 77, 46, 16],⟨areaIndex (3,4,7),false,(63727/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 46, 78, 47, 18, 19],⟨areaIndex (4,5,7),false,(486639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[21, 69, 44, 28, 109, 36, 107],⟨areaIndex (0,1,8),true,(117917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[14, 69, 77, 49, 110, 37, 0],⟨areaIndex (0,1,7),true,(63003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 65, 70, 71, 38, 109, 0],⟨areaIndex (0,1,8),true,(64929/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 66, 71, 72, 85, 5],⟨areaIndex (2,5,8),true,(67669/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(67669/500000)⟩, ⟨areaIndex (0,1,8),true,(64929/500000)⟩, ⟨areaIndex (0,1,7),true,(63003/500000)⟩,
   ⟨areaIndex (0,1,8),true,(117917/1000000)⟩, ⟨areaIndex (4,5,7),false,(486639/1000000)⟩, ⟨areaIndex (3,4,7),false,(63727/125000)⟩,
   ⟨areaIndex (2,5,7),true,(133489/1000000)⟩, ⟨areaIndex (4,7,9),true,(118877/1000000)⟩, ⟨areaIndex (1,8,9),false,(165811/250000)⟩,
   ⟨areaIndex (4,8,9),true,(138061/1000000)⟩, ⟨areaIndex (2,7,9),true,(29997/250000)⟩, ⟨areaIndex (1,4,7),false,(54741/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 67, 68, 69, 39, 110, 43],⟨areaIndex (0,2,8),true,(135761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[5, 68, 69, 70, 91, 17],⟨areaIndex (1,7,8),true,(24251/250000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 69],⟨areaIndex (1,3,5),true,(348427/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 111, 96],⟨areaIndex (0,1,3),true,(156003/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 107, 86],⟨areaIndex (0,2,4),true,(321761/1000000)⟩⟩, .regular ⟨.polynomial 38,[112, 18, 78],⟨areaIndex (0,3,5),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 95, 88],⟨areaIndex (1,2,4),true,(343537/1000000)⟩⟩, .regular ⟨.polynomial 40,[96, 5, 75],⟨areaIndex (1,4,7),true,(70751/250000)⟩⟩,
   .regular ⟨.polynomial 41,[90, 8, 77],⟨areaIndex (2,4,5),true,(160669/500000)⟩⟩, .regular ⟨.polynomial 42,[92, 19, 16],⟨areaIndex (2,4,9),true,(66373/200000)⟩⟩,
   .regular ⟨.polynomial 43,[90, 20, 76],⟨areaIndex (2,8,9),true,(76497/250000)⟩⟩, .regular ⟨.polynomial 44,[124, 116, 122, 6, 39],⟨areaIndex (0,2,5),true,(63027/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(63027/500000)⟩, ⟨areaIndex (2,8,9),true,(76497/250000)⟩, ⟨areaIndex (2,4,9),true,(66373/200000)⟩,
   ⟨areaIndex (2,4,5),true,(160669/500000)⟩, ⟨areaIndex (1,4,7),true,(70751/250000)⟩, ⟨areaIndex (1,2,4),true,(343537/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(149171/500000)⟩, ⟨areaIndex (0,2,4),true,(321761/1000000)⟩, ⟨areaIndex (0,1,3),true,(156003/500000)⟩,
   ⟨areaIndex (1,3,5),true,(348427/500000)⟩, ⟨areaIndex (1,7,8),true,(24251/250000)⟩, ⟨areaIndex (0,2,8),true,(135761/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[5, 39, 108, 107, 72],⟨areaIndex (1,2,3),true,(110867/1000000)⟩⟩, .regular ⟨.polynomial 45,[99, 96, 65, 4, 35],⟨areaIndex (2,5,7),true,(13589/100000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 89, 109, 98, 36],⟨areaIndex (1,3,9),true,(26867/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 89, 108, 101, 76],⟨areaIndex (2,3,7),true,(96421/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[119, 23, 118, 84, 28],⟨areaIndex (4,8,9),true,(144367/1000000)⟩⟩, .regular ⟨.polynomial 48,[103, 84, 3, 90, 31],⟨areaIndex (2,5,8),true,(135731/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 117, 8, 19, 114, 121, 78],⟨areaIndex (0,2,8),true,(82517/500000)⟩⟩, .regular ⟨.polynomial 14,[87, 4, 85, 114, 2, 112, 54],⟨areaIndex (4,7,9),true,(137241/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 103, 113, 15, 128, 13, 42],⟨areaIndex (0,1,7),true,(32623/250000)⟩⟩, .regular ⟨.polynomial 51,[18, 104, 95, 14, 114, 12, 43],⟨areaIndex (1,5,7),true,(136781/500000)⟩⟩,
   .regular ⟨.polynomial 52,[115, 12, 93, 15, 7, 105, 44],⟨areaIndex (1,7,9),true,(104531/1000000)⟩⟩, .regular ⟨.polynomial 53,[1, 105, 90, 16, 64, 106, 46],⟨areaIndex (1,7,8),true,(123217/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123217/1000000)⟩, ⟨areaIndex (1,7,9),true,(104531/1000000)⟩, ⟨areaIndex (1,5,7),true,(136781/500000)⟩,
   ⟨areaIndex (0,1,7),true,(32623/250000)⟩, ⟨areaIndex (4,7,9),true,(137241/1000000)⟩, ⟨areaIndex (0,2,8),true,(82517/500000)⟩,
   ⟨areaIndex (2,5,8),true,(135731/1000000)⟩, ⟨areaIndex (4,8,9),true,(144367/1000000)⟩, ⟨areaIndex (2,3,7),true,(96421/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(26867/250000)⟩, ⟨areaIndex (2,5,7),true,(13589/100000)⟩, ⟨areaIndex (1,2,3),true,(110867/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[98, 106, 91, 57, 97, 107, 47],⟨areaIndex (3,7,8),true,(29127/250000)⟩⟩, .regular ⟨.polynomial 16,[137, 35, 127, 44, 80, 108, 85],⟨areaIndex (0,2,7),true,(28253/250000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 94, 100, 115, 119, 95, 82],⟨areaIndex (3,4,8),true,(80401/500000)⟩⟩, .regular ⟨.polynomial 18,[122, 94, 19, 100, 120, 96, 32],⟨areaIndex (1,5,8),true,(48797/250000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 136, 121],⟨areaIndex (0,1,3),true,(79123/250000)⟩⟩, .regular ⟨.polynomial 20,[10, 132, 111],⟨areaIndex (0,2,4),true,(175517/500000)⟩⟩,
   .regular ⟨.polynomial 55,[125, 91, 54],⟨areaIndex (1,4,5),false,(602171/1000000)⟩⟩, .regular ⟨.polynomial 24,[93, 120, 4],⟨areaIndex (1,3,8),false,(640503/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[125, 8, 7],⟨areaIndex (1,3,8),true,(13309/40000)⟩⟩, .regular ⟨.polynomial 57,[122, 9, 101],⟨areaIndex (1,4,7),true,(309217/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 11, 100],⟨areaIndex (1,8,9),true,(80187/250000)⟩⟩, .regular ⟨.polynomial 26,[19, 118, 86],⟨areaIndex (2,3,4),true,(49213/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(49213/125000)⟩, ⟨areaIndex (1,8,9),true,(80187/250000)⟩, ⟨areaIndex (1,4,7),true,(309217/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13309/40000)⟩, ⟨areaIndex (1,3,8),false,(640503/1000000)⟩, ⟨areaIndex (1,4,5),false,(602171/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(175517/500000)⟩, ⟨areaIndex (0,1,3),true,(79123/250000)⟩, ⟨areaIndex (1,5,8),true,(48797/250000)⟩,
   ⟨areaIndex (3,4,8),true,(80401/500000)⟩, ⟨areaIndex (0,2,7),true,(28253/250000)⟩, ⟨areaIndex (3,7,8),true,(29127/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[118, 18, 105],⟨areaIndex (2,4,5),true,(321731/1000000)⟩⟩, .regular ⟨.polynomial 58,[110, 12, 104],⟨areaIndex (3,5,7),true,(75627/250000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (0,3,4),false,(170877/250000)⟩⟩, .regular ⟨.polynomial 59,[2],⟨areaIndex (2,4,9),false,(678269/1000000)⟩⟩,
   .support 32 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [110, 51] ⟨areaIndex (1,4,5),true,(64853/500000)⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(75787/125000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(678269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[55, 111, 144, 146, 145, 23],⟨areaIndex (4,8,9),true,(147629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[109, 0, 143, 147, 157, 37, 140],⟨areaIndex (1,2,8),true,(172419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[107, 96, 11, 138, 156, 39, 150],⟨areaIndex (0,5,7),true,(163999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[108, 97, 12, 139, 107, 123],⟨areaIndex (3,5,7),false,(535167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[109, 98, 13, 140, 16, 71],⟨areaIndex (4,5,7),false,(218573/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(218573/500000)⟩, ⟨areaIndex (3,5,7),false,(535167/1000000)⟩, ⟨areaIndex (0,5,7),true,(163999/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(172419/1000000)⟩, ⟨areaIndex (4,8,9),true,(147629/1000000)⟩, ⟨areaIndex (2,3,4),false,(678269/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(75787/125000)⟩, ⟨areaIndex (1,4,5),true,(64853/500000)⟩, ⟨areaIndex (2,4,9),false,(678269/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(170877/250000)⟩, ⟨areaIndex (3,5,7),true,(75627/250000)⟩, ⟨areaIndex (2,4,5),true,(321731/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 21, 137, 15, 159, 42, 153],⟨areaIndex (0,5,8),true,(114353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[110, 11, 27, 142, 77, 10, 154],⟨areaIndex (0,4,7),false,(495243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[111, 12, 28, 143, 112, 9],⟨areaIndex (1,4,7),false,(524907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[112, 13, 29, 144, 112],⟨areaIndex (1,5,7),false,(594663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[113, 14, 30, 145, 39, 138],⟨areaIndex (2,3,7),true,(99053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[114, 15, 31, 146, 148, 130],⟨areaIndex (3,4,7),true,(220759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 29, 30, 147, 150, 138, 43],⟨areaIndex (2,7,9),true,(4957/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 123, 31, 144, 150, 1],⟨areaIndex (3,4,8),true,(162071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[116, 12, 21, 145, 120, 13, 140],⟨areaIndex (2,3,8),false,(606517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[14, 3, 140, 4, 143, 20],⟨areaIndex (2,5,7),true,(142141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[15, 4, 141, 5, 15],⟨areaIndex (3,4,7),false,(60777/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 34, 139, 6, 172, 30, 60],⟨areaIndex (0,1,7),true,(16661/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(16661/125000)⟩, ⟨areaIndex (3,4,7),false,(60777/125000)⟩, ⟨areaIndex (2,5,7),true,(142141/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(606517/1000000)⟩, ⟨areaIndex (3,4,8),true,(162071/1000000)⟩, ⟨areaIndex (2,7,9),true,(4957/40000)⟩,
   ⟨areaIndex (3,4,7),true,(220759/1000000)⟩, ⟨areaIndex (2,3,7),true,(99053/1000000)⟩, ⟨areaIndex (1,5,7),false,(594663/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(524907/1000000)⟩, ⟨areaIndex (0,4,7),false,(495243/1000000)⟩, ⟨areaIndex (0,5,8),true,(114353/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[13, 127, 35, 133, 31, 171, 0],⟨areaIndex (0,1,8),true,(138839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 128, 36, 134, 147, 3],⟨areaIndex (2,5,8),true,(72651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 129, 130, 131, 32, 50, 36],⟨areaIndex (0,2,8),true,(20803/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[15, 130, 131, 132, 167, 17],⟨areaIndex (0,7,8),true,(18849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[16, 131, 132, 133, 159, 61, 157],⟨areaIndex (1,3,8),true,(87331/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[17, 132, 133, 134, 31, 43],⟨areaIndex (1,7,8),true,(61991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[18, 133, 134, 135, 90, 7],⟨areaIndex (3,4,8),false,(344437/1000000)⟩⟩, .regular ⟨.polynomial 0,[42, 135],⟨areaIndex (1,3,4),true,(358179/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 135],⟨areaIndex (1,3,5),true,(90479/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 177, 162],⟨areaIndex (0,1,3),true,(39911/125000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 173, 152],⟨areaIndex (0,2,4),true,(44053/125000)⟩⟩, .regular ⟨.polynomial 38,[178, 22, 144],⟨areaIndex (0,3,5),true,(300353/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(300353/1000000)⟩, ⟨areaIndex (0,2,4),true,(44053/125000)⟩, ⟨areaIndex (0,1,3),true,(39911/125000)⟩,
   ⟨areaIndex (1,3,5),true,(90479/125000)⟩, ⟨areaIndex (1,3,4),true,(358179/500000)⟩, ⟨areaIndex (3,4,8),false,(344437/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61991/500000)⟩, ⟨areaIndex (1,3,8),true,(87331/250000)⟩, ⟨areaIndex (0,7,8),true,(18849/200000)⟩,
   ⟨areaIndex (0,2,8),true,(20803/125000)⟩, ⟨areaIndex (2,5,8),true,(72651/500000)⟩, ⟨areaIndex (0,1,8),true,(138839/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 60,[8, 172, 138],⟨areaIndex (0,8,9),true,(56049/200000)⟩⟩, .regular ⟨.polynomial 39,[28, 162, 155],⟨areaIndex (1,2,4),true,(358419/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[136, 163, 18],⟨areaIndex (1,3,8),false,(319617/500000)⟩⟩, .regular ⟨.polynomial 40,[164, 9, 143],⟨areaIndex (1,4,7),true,(154991/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 159, 22],⟨areaIndex (2,3,4),true,(103203/250000)⟩⟩, .regular ⟨.polynomial 62,[24, 157, 52],⟨areaIndex (2,3,8),true,(308561/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[160, 16, 147],⟨areaIndex (2,4,5),true,(165651/500000)⟩⟩, .regular ⟨.polynomial 42,[162, 24, 59],⟨areaIndex (2,4,9),true,(177083/500000)⟩⟩,
   .regular ⟨.polynomial 43,[160, 25, 146],⟨areaIndex (2,8,9),true,(12397/40000)⟩⟩, .regular ⟨.polynomial 63,[194, 40, 192, 7, 109],⟨areaIndex (1,2,5),true,(148351/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 41, 193, 14, 143],⟨areaIndex (0,1,4),true,(109107/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 68, 179, 15, 143],⟨areaIndex (1,2,3),true,(58783/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(58783/500000)⟩, ⟨areaIndex (0,1,4),true,(109107/1000000)⟩, ⟨areaIndex (1,2,5),true,(148351/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12397/40000)⟩, ⟨areaIndex (2,4,9),true,(177083/500000)⟩, ⟨areaIndex (2,4,5),true,(165651/500000)⟩,
   ⟨areaIndex (2,3,8),true,(308561/1000000)⟩, ⟨areaIndex (2,3,4),true,(103203/250000)⟩, ⟨areaIndex (1,4,7),true,(154991/500000)⟩,
   ⟨areaIndex (1,3,8),false,(319617/500000)⟩, ⟨areaIndex (1,2,4),true,(358419/1000000)⟩, ⟨areaIndex (0,8,9),true,(56049/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[170, 167, 31, 5, 41],⟨areaIndex (2,5,7),true,(143539/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 160, 17, 169, 42],⟨areaIndex (1,3,9),true,(57171/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 48, 179, 172, 147],⟨areaIndex (2,3,7),true,(1011/10000)⟩⟩, .regular ⟨.polynomial 8,[19, 49, 180, 164, 148],⟨areaIndex (3,4,7),true,(22759/100000)⟩⟩,
   .regular ⟨.polynomial 47,[191, 68, 190, 156, 38],⟨areaIndex (4,8,9),true,(31219/200000)⟩⟩, .regular ⟨.polynomial 48,[175, 156, 4, 162, 42],⟨areaIndex (2,5,8),true,(29109/200000)⟩⟩,
   .regular ⟨.polynomial 65,[25, 172, 179, 12, 23],⟨areaIndex (1,2,8),true,(5551/31250)⟩⟩, .regular ⟨.polynomial 49,[17, 18, 11, 30, 187, 194, 151],⟨areaIndex (0,2,8),true,(176971/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[160, 6, 158, 24, 3, 185, 17],⟨areaIndex (4,7,9),true,(28713/200000)⟩⟩, .regular ⟨.polynomial 50,[23, 176, 186, 22, 201, 19, 50],⟨areaIndex (0,1,7),true,(28249/200000)⟩⟩,
   .regular ⟨.polynomial 66,[160, 23, 21, 177, 194, 176, 54],⟨areaIndex (0,7,8),true,(99499/1000000)⟩⟩, .regular ⟨.polynomial 51,[26, 178, 57, 21, 188, 16, 52],⟨areaIndex (1,5,7),true,(19033/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(19033/62500)⟩, ⟨areaIndex (0,7,8),true,(99499/1000000)⟩, ⟨areaIndex (0,1,7),true,(28249/200000)⟩,
   ⟨areaIndex (4,7,9),true,(28713/200000)⟩, ⟨areaIndex (0,2,8),true,(176971/1000000)⟩, ⟨areaIndex (1,2,8),true,(5551/31250)⟩,
   ⟨areaIndex (2,5,8),true,(29109/200000)⟩, ⟨areaIndex (4,8,9),true,(31219/200000)⟩, ⟨areaIndex (3,4,7),true,(22759/100000)⟩,
   ⟨areaIndex (2,3,7),true,(1011/10000)⟩, ⟨areaIndex (1,3,9),true,(57171/500000)⟩, ⟨areaIndex (2,5,7),true,(143539/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 53,[0, 178, 163, 22, 68, 179, 54],⟨areaIndex (1,7,8),true,(131629/1000000)⟩⟩, .regular ⟨.polynomial 54,[59, 179, 164, 20, 170, 180, 55],⟨areaIndex (3,7,8),true,(30997/250000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 166, 60, 187, 191, 167, 46],⟨areaIndex (3,4,8),true,(87527/500000)⟩⟩, .regular ⟨.polynomial 18,[31, 166, 23, 172, 192, 168, 40],⟨areaIndex (1,5,8),true,(214099/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 208, 193],⟨areaIndex (0,1,3),true,(65449/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 204, 183],⟨areaIndex (0,2,4),true,(362971/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[205, 7, 170],⟨areaIndex (0,4,7),true,(285499/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 192, 185],⟨areaIndex (1,2,4),true,(22727/62500)⟩⟩,
   .regular ⟨.polynomial 55,[36, 165, 128],⟨areaIndex (1,4,5),false,(579813/1000000)⟩⟩, .regular ⟨.polynomial 57,[194, 8, 173],⟨areaIndex (1,4,7),true,(317629/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 189, 18],⟨areaIndex (2,3,4),true,(42169/100000)⟩⟩, .regular ⟨.polynomial 28,[189, 17, 176],⟨areaIndex (2,4,5),true,(66309/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(66309/200000)⟩, ⟨areaIndex (2,3,4),true,(42169/100000)⟩, ⟨areaIndex (1,4,7),true,(317629/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(579813/1000000)⟩, ⟨areaIndex (1,2,4),true,(22727/62500)⟩, ⟨areaIndex (0,4,7),true,(285499/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(362971/1000000)⟩, ⟨areaIndex (0,1,3),true,(65449/200000)⟩, ⟨areaIndex (1,5,8),true,(214099/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(87527/500000)⟩, ⟨areaIndex (3,7,8),true,(30997/250000)⟩, ⟨areaIndex (1,7,8),true,(131629/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[181, 10, 175],⟨areaIndex (3,5,7),true,(77497/250000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (0,3,4),false,(134551/200000)⟩⟩,
   .regular ⟨.polynomial 30,[42],⟨areaIndex (0,1,4),false,(141821/500000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (1,3,4),false,(890893/1000000)⟩⟩,
   .support 32 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [182, 61] ⟨areaIndex (1,4,5),true,(135843/1000000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(57831/100000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(133691/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[180, 22, 215, 12, 228, 11, 211],⟨areaIndex (1,2,7),true,(30399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[4, 28, 10, 209, 227, 44, 221],⟨areaIndex (0,5,7),true,(166927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[5, 29, 11, 210, 178, 194],⟨areaIndex (3,5,7),false,(20963/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[6, 30, 12, 211, 13, 142],⟨areaIndex (4,5,7),false,(84333/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[7, 20, 208, 54, 230, 47, 224],⟨areaIndex (0,5,8),true,(22929/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22929/200000)⟩, ⟨areaIndex (4,5,7),false,(84333/200000)⟩, ⟨areaIndex (3,5,7),false,(20963/40000)⟩,
   ⟨areaIndex (0,5,7),true,(166927/1000000)⟩, ⟨areaIndex (1,2,7),true,(30399/250000)⟩, ⟨areaIndex (2,3,4),false,(133691/200000)⟩,
   ⟨areaIndex (2,4,5),false,(57831/100000)⟩, ⟨areaIndex (1,4,5),true,(135843/1000000)⟩, ⟨areaIndex (1,3,4),false,(890893/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(141821/500000)⟩, ⟨areaIndex (0,3,4),false,(134551/200000)⟩, ⟨areaIndex (3,5,7),true,(77497/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[8, 21, 209, 55, 8],⟨areaIndex (1,3,8),false,(622839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[182, 12, 25, 214, 10, 11, 226],⟨areaIndex (0,4,7),false,(59877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[183, 13, 26, 215, 10, 9],⟨areaIndex (1,4,7),false,(515551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[184, 14, 27, 216, 184],⟨areaIndex (1,5,7),false,(587183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[185, 15, 28, 217, 40, 210],⟨areaIndex (2,3,7),true,(25497/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[186, 16, 29, 218, 57, 202],⟨areaIndex (3,4,7),true,(233001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 28, 29, 219, 222, 210, 45],⟨areaIndex (2,7,9),true,(12539/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 1, 210, 2, 213, 19],⟨areaIndex (2,5,7),true,(73569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[13, 2, 211, 3, 13],⟨areaIndex (3,4,7),false,(473467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[11, 196, 31, 202, 28, 240, 35],⟨areaIndex (0,1,8),true,(143129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[12, 197, 32, 203, 216, 2],⟨areaIndex (2,5,8),true,(9329/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[12, 198, 199, 200, 28, 14],⟨areaIndex (0,7,8),true,(12473/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12473/125000)⟩, ⟨areaIndex (2,5,8),true,(9329/62500)⟩, ⟨areaIndex (0,1,8),true,(143129/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(473467/1000000)⟩, ⟨areaIndex (2,5,7),true,(73569/500000)⟩, ⟨areaIndex (2,7,9),true,(12539/100000)⟩,
   ⟨areaIndex (3,4,7),true,(233001/1000000)⟩, ⟨areaIndex (2,3,7),true,(25497/250000)⟩, ⟨areaIndex (1,5,7),false,(587183/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(515551/1000000)⟩, ⟨areaIndex (0,4,7),false,(59877/125000)⟩, ⟨areaIndex (1,3,8),false,(622839/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 199, 200, 201, 28, 50, 16],⟨areaIndex (1,2,8),true,(90439/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[14, 200, 201, 202, 65, 64, 226],⟨areaIndex (1,3,8),true,(23101/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[15, 201, 202, 203, 28, 38],⟨areaIndex (1,7,8),true,(137219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 202, 203, 204, 159, 6],⟨areaIndex (3,4,8),false,(332107/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[38, 204],⟨areaIndex (1,3,4),true,(361919/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 204],⟨areaIndex (1,3,5),true,(737069/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[245, 18, 211],⟨areaIndex (0,3,5),true,(60129/200000)⟩⟩, .regular ⟨.polynomial 68,[242, 7, 207],⟨areaIndex (0,4,7),true,(35723/125000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 240, 206],⟨areaIndex (0,8,9),true,(35723/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 230, 223],⟨areaIndex (1,2,4),true,(183439/500000)⟩⟩,
   .regular ⟨.polynomial 40,[231, 7, 210],⟨areaIndex (1,4,7),true,(323219/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 226, 17],⟨areaIndex (2,3,4),true,(427989/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(427989/1000000)⟩, ⟨areaIndex (1,4,7),true,(323219/1000000)⟩, ⟨areaIndex (1,2,4),true,(183439/500000)⟩,
   ⟨areaIndex (0,8,9),true,(35723/125000)⟩, ⟨areaIndex (0,4,7),true,(35723/125000)⟩, ⟨areaIndex (0,3,5),true,(60129/200000)⟩,
   ⟨areaIndex (1,3,5),true,(737069/1000000)⟩, ⟨areaIndex (1,3,4),true,(361919/500000)⟩, ⟨areaIndex (3,4,8),false,(332107/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(137219/1000000)⟩, ⟨areaIndex (1,3,8),true,(23101/62500)⟩, ⟨areaIndex (1,2,8),true,(90439/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[19, 224, 46],⟨areaIndex (2,3,8),true,(4984/15625)⟩⟩, .regular ⟨.polynomial 41,[227, 14, 214],⟨areaIndex (2,4,5),true,(10477/31250)⟩⟩,
   .regular ⟨.polynomial 42,[229, 19, 53],⟨areaIndex (2,4,9),true,(72391/200000)⟩⟩, .regular ⟨.polynomial 43,[227, 20, 213],⟨areaIndex (2,8,9),true,(31139/100000)⟩⟩,
   .regular ⟨.polynomial 44,[261, 253, 259, 46, 37],⟨areaIndex (0,2,5),true,(74751/500000)⟩⟩, .regular ⟨.polynomial 64,[48, 36, 260, 12, 210],⟨areaIndex (0,1,4),true,(1411/12500)⟩⟩,
   .regular ⟨.polynomial 5,[8, 64, 246, 13, 210],⟨areaIndex (1,2,3),true,(6109/50000)⟩⟩, .regular ⟨.polynomial 45,[237, 234, 26, 5, 36],⟨areaIndex (2,5,7),true,(73853/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 227, 15, 236, 37],⟨areaIndex (1,3,9),true,(117703/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 44, 246, 239, 214],⟨areaIndex (2,3,7),true,(103433/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 45, 247, 231, 215],⟨areaIndex (3,4,7),true,(235343/1000000)⟩⟩, .regular ⟨.polynomial 47,[258, 62, 257, 223, 33],⟨areaIndex (4,8,9),true,(162611/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(162611/1000000)⟩, ⟨areaIndex (3,4,7),true,(235343/1000000)⟩, ⟨areaIndex (2,3,7),true,(103433/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(117703/1000000)⟩, ⟨areaIndex (2,5,7),true,(73853/500000)⟩, ⟨areaIndex (1,2,3),true,(6109/50000)⟩,
   ⟨areaIndex (0,1,4),true,(1411/12500)⟩, ⟨areaIndex (0,2,5),true,(74751/500000)⟩, ⟨areaIndex (2,8,9),true,(31139/100000)⟩,
   ⟨areaIndex (2,4,9),true,(72391/200000)⟩, ⟨areaIndex (2,4,5),true,(10477/31250)⟩, ⟨areaIndex (2,3,8),true,(4984/15625)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[242, 223, 4, 229, 38],⟨areaIndex (2,5,8),true,(29873/200000)⟩⟩, .regular ⟨.polynomial 65,[23, 239, 246, 12, 21],⟨areaIndex (1,2,8),true,(96413/500000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 258, 11, 64, 254, 18, 218],⟨areaIndex (0,2,7),true,(125037/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 18, 12, 29, 255, 262, 219],⟨areaIndex (0,2,8),true,(184839/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[227, 9, 240, 22, 3, 253, 39],⟨areaIndex (2,5,7),true,(75301/500000)⟩⟩, .regular ⟨.polynomial 14,[229, 8, 227, 24, 5, 254, 40],⟨areaIndex (4,7,9),true,(9371/62500)⟩⟩,
   .regular ⟨.polynomial 50,[61, 245, 255, 60, 270, 20, 47],⟨areaIndex (0,1,7),true,(14707/100000)⟩⟩, .regular ⟨.polynomial 71,[46, 245, 230, 61, 43, 246, 49],⟨areaIndex (0,7,8),true,(103651/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 247, 55, 22, 257, 18, 49],⟨areaIndex (1,5,7),true,(12773/40000)⟩⟩, .regular ⟨.polynomial 53,[0, 247, 232, 23, 65, 248, 51],⟨areaIndex (1,7,8),true,(7239/50000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 248, 233, 22, 239, 249, 52],⟨areaIndex (3,7,8),true,(2088/15625)⟩⟩, .regular ⟨.polynomial 17,[29, 235, 58, 256, 260, 236, 43],⟨areaIndex (3,4,8),true,(90283/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(90283/500000)⟩, ⟨areaIndex (3,7,8),true,(2088/15625)⟩, ⟨areaIndex (1,7,8),true,(7239/50000)⟩,
   ⟨areaIndex (1,5,7),true,(12773/40000)⟩, ⟨areaIndex (0,7,8),true,(103651/1000000)⟩, ⟨areaIndex (0,1,7),true,(14707/100000)⟩,
   ⟨areaIndex (4,7,9),true,(9371/62500)⟩, ⟨areaIndex (2,5,7),true,(75301/500000)⟩, ⟨areaIndex (0,2,8),true,(184839/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(125037/1000000)⟩, ⟨areaIndex (1,2,8),true,(96413/500000)⟩, ⟨areaIndex (2,5,8),true,(29873/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[31, 235, 25, 241, 261, 237, 39],⟨areaIndex (1,5,8),true,(223933/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 277, 262],⟨areaIndex (0,1,3),true,(33307/100000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 273, 252],⟨areaIndex (0,2,4),true,(370839/1000000)⟩⟩, .regular ⟨.polynomial 67,[274, 7, 239],⟨areaIndex (0,4,7),true,(289651/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 272, 238],⟨areaIndex (0,8,9),true,(289651/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 262, 255],⟨areaIndex (1,2,4),true,(189413/500000)⟩⟩,
   .regular ⟨.polynomial 55,[37, 235, 198],⟨areaIndex (1,4,5),false,(572333/1000000)⟩⟩, .regular ⟨.polynomial 56,[268, 9, 8],⟨areaIndex (1,3,8),true,(92853/250000)⟩⟩,
   .regular ⟨.polynomial 57,[265, 10, 244],⟨areaIndex (1,4,7),true,(16539/50000)⟩⟩, .regular ⟨.polynomial 26,[23, 260, 22],⟨areaIndex (2,3,4),true,(13493/31250)⟩⟩,
   .regular ⟨.polynomial 28,[260, 21, 247],⟨areaIndex (2,4,5),true,(67073/200000)⟩⟩, .regular ⟨.polynomial 58,[252, 12, 246],⟨areaIndex (3,5,7),true,(19977/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(19977/62500)⟩, ⟨areaIndex (2,4,5),true,(67073/200000)⟩, ⟨areaIndex (2,3,4),true,(13493/31250)⟩,
   ⟨areaIndex (1,4,7),true,(16539/50000)⟩, ⟨areaIndex (1,3,8),true,(92853/250000)⟩, ⟨areaIndex (1,4,5),false,(572333/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(189413/500000)⟩, ⟨areaIndex (0,8,9),true,(289651/1000000)⟩, ⟨areaIndex (0,4,7),true,(289651/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(370839/1000000)⟩, ⟨areaIndex (0,1,3),true,(33307/100000)⟩, ⟨areaIndex (1,5,8),true,(223933/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[10],⟨areaIndex (0,3,4),false,(66693/100000)⟩⟩, .regular ⟨.polynomial 30,[44],⟨areaIndex (0,1,4),false,(138081/500000)⟩⟩,
   .regular ⟨.polynomial 30,[32],⟨areaIndex (1,3,4),false,(11089/12500)⟩⟩, .support 32 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [253, 60] ⟨areaIndex (1,4,5),true,(27679/200000)⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(17757/31250)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(132927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[64, 254, 22, 289, 288, 24],⟨areaIndex (4,8,9),true,(20481/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[4, 32, 10, 280, 298, 48, 292],⟨areaIndex (0,5,7),true,(21303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[5, 33, 11, 281, 5],⟨areaIndex (3,4,7),false,(23167/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[6, 34, 12, 282, 250, 266],⟨areaIndex (3,5,7),false,(253707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[7, 35, 13, 283, 15, 214],⟨areaIndex (4,5,7),false,(206513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[8, 23, 280, 15, 302, 52, 296],⟨areaIndex (0,5,8),true,(7173/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7173/62500)⟩, ⟨areaIndex (4,5,7),false,(206513/500000)⟩, ⟨areaIndex (3,5,7),false,(253707/500000)⟩,
   ⟨areaIndex (3,4,7),false,(23167/50000)⟩, ⟨areaIndex (0,5,7),true,(21303/125000)⟩, ⟨areaIndex (4,8,9),true,(20481/125000)⟩,
   ⟨areaIndex (2,3,4),false,(132927/200000)⟩, ⟨areaIndex (2,4,5),false,(17757/31250)⟩, ⟨areaIndex (1,4,5),true,(27679/200000)⟩,
   ⟨areaIndex (1,3,4),false,(11089/12500)⟩, ⟨areaIndex (0,1,4),false,(138081/500000)⟩, ⟨areaIndex (0,3,4),false,(66693/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[9, 24, 281, 16, 9],⟨areaIndex (1,3,8),false,(306777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[254, 13, 28, 286, 11, 12, 298],⟨areaIndex (0,4,7),false,(234707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[255, 14, 29, 287, 11, 10],⟨areaIndex (1,4,7),false,(252217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[256, 15, 30, 288, 256],⟨areaIndex (1,5,7),false,(577539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[257, 16, 31, 289, 45, 282],⟨areaIndex (2,3,7),true,(104623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[258, 17, 32, 290, 60, 274],⟨areaIndex (3,4,7),true,(242393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 31, 32, 291, 294, 282, 50],⟨areaIndex (2,7,9),true,(63051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 267, 33, 288, 4],⟨areaIndex (1,7,8),false,(159217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[5, 268, 34, 289, 293, 11],⟨areaIndex (3,7,8),false,(275347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[11, 268, 34, 274, 31, 312, 38],⟨areaIndex (0,1,8),true,(14691/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[12, 269, 35, 275, 288, 41],⟨areaIndex (2,5,8),true,(387/2500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[12, 270, 271, 272, 32, 54, 44],⟨areaIndex (0,2,8),true,(46473/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(46473/250000)⟩, ⟨areaIndex (2,5,8),true,(387/2500)⟩, ⟨areaIndex (0,1,8),true,(14691/100000)⟩,
   ⟨areaIndex (3,7,8),false,(275347/1000000)⟩, ⟨areaIndex (1,7,8),false,(159217/500000)⟩, ⟨areaIndex (2,7,9),true,(63051/500000)⟩,
   ⟨areaIndex (3,4,7),true,(242393/1000000)⟩, ⟨areaIndex (2,3,7),true,(104623/1000000)⟩, ⟨areaIndex (1,5,7),false,(577539/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(252217/500000)⟩, ⟨areaIndex (0,4,7),false,(234707/500000)⟩, ⟨areaIndex (1,3,8),false,(306777/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[13, 271, 272, 273, 67, 66, 297],⟨areaIndex (1,3,8),true,(380067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[14, 272, 273, 274, 28, 40],⟨areaIndex (1,7,8),true,(73191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[15, 273, 274, 275, 230, 17],⟨areaIndex (3,4,8),false,(5056/15625)⟩⟩, .regular ⟨.polynomial 0,[40, 275],⟨areaIndex (1,3,4),true,(366741/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 275],⟨areaIndex (1,3,5),true,(93279/125000)⟩⟩, .regular ⟨.polynomial 37,[5, 312, 291],⟨areaIndex (0,2,4),true,(92973/250000)⟩⟩,
   .regular ⟨.polynomial 38,[317, 18, 283],⟨areaIndex (0,3,5),true,(9399/31250)⟩⟩, .regular ⟨.polynomial 40,[300, 5, 279],⟨areaIndex (1,4,7),true,(166191/500000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 295, 14],⟨areaIndex (2,3,4),true,(27501/62500)⟩⟩, .regular ⟨.polynomial 62,[16, 293, 46],⟨areaIndex (2,3,8),true,(66251/200000)⟩⟩,
   .regular ⟨.polynomial 41,[296, 11, 283],⟨areaIndex (2,4,5),true,(213/625)⟩⟩, .regular ⟨.polynomial 42,[298, 16, 53],⟨areaIndex (2,4,9),true,(184519/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(184519/500000)⟩, ⟨areaIndex (2,4,5),true,(213/625)⟩, ⟨areaIndex (2,3,8),true,(66251/200000)⟩,
   ⟨areaIndex (2,3,4),true,(27501/62500)⟩, ⟨areaIndex (1,4,7),true,(166191/500000)⟩, ⟨areaIndex (0,3,5),true,(9399/31250)⟩,
   ⟨areaIndex (0,2,4),true,(92973/250000)⟩, ⟨areaIndex (1,3,5),true,(93279/125000)⟩, ⟨areaIndex (1,3,4),true,(366741/500000)⟩,
   ⟨areaIndex (3,4,8),false,(5056/15625)⟩, ⟨areaIndex (1,7,8),true,(73191/500000)⟩, ⟨areaIndex (1,3,8),true,(380067/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[296, 17, 282],⟨areaIndex (2,8,9),true,(156051/500000)⟩⟩, .regular ⟨.polynomial 44,[330, 322, 328, 7, 35],⟨areaIndex (0,2,5),true,(39139/250000)⟩⟩,
   .regular ⟨.polynomial 64,[48, 34, 329, 10, 279],⟨areaIndex (0,1,4),true,(115443/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 66, 315, 11, 279],⟨areaIndex (1,2,3),true,(63067/500000)⟩⟩,
   .regular ⟨.polynomial 45,[306, 303, 23, 5, 34],⟨areaIndex (2,5,7),true,(30151/200000)⟩⟩, .regular ⟨.polynomial 46,[1, 296, 13, 305, 35],⟨areaIndex (1,3,9),true,(60141/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 42, 315, 308, 283],⟨areaIndex (2,3,7),true,(105899/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 43, 316, 300, 284],⟨areaIndex (3,4,7),true,(122753/500000)⟩⟩,
   .regular ⟨.polynomial 73,[5, 37, 326, 313, 284],⟨areaIndex (0,4,8),true,(2333/25000)⟩⟩, .regular ⟨.polynomial 47,[0, 63, 327, 293, 31],⟨areaIndex (4,8,9),true,(83651/500000)⟩⟩,
   .regular ⟨.polynomial 48,[312, 293, 5, 299, 36],⟨areaIndex (2,5,8),true,(38707/250000)⟩⟩, .regular ⟨.polynomial 65,[22, 309, 316, 13, 20],⟨areaIndex (1,2,8),true,(102219/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(102219/500000)⟩, ⟨areaIndex (2,5,8),true,(38707/250000)⟩, ⟨areaIndex (4,8,9),true,(83651/500000)⟩,
   ⟨areaIndex (0,4,8),true,(2333/25000)⟩, ⟨areaIndex (3,4,7),true,(122753/500000)⟩, ⟨areaIndex (2,3,7),true,(105899/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(60141/500000)⟩, ⟨areaIndex (2,5,7),true,(30151/200000)⟩, ⟨areaIndex (1,2,3),true,(63067/500000)⟩,
   ⟨areaIndex (0,1,4),true,(115443/1000000)⟩, ⟨areaIndex (0,2,5),true,(39139/250000)⟩, ⟨areaIndex (2,8,9),true,(156051/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 69,[54, 328, 12, 65, 324, 56, 288],⟨areaIndex (0,2,7),true,(32551/250000)⟩⟩, .regular ⟨.polynomial 49,[55, 56, 13, 27, 325, 4, 289],⟨areaIndex (0,2,8),true,(193023/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[297, 10, 310, 21, 3, 323, 37],⟨areaIndex (2,5,7),true,(155697/1000000)⟩⟩, .regular ⟨.polynomial 14,[299, 9, 297, 23, 5, 324, 38],⟨areaIndex (4,7,9),true,(9673/62500)⟩⟩,
   .regular ⟨.polynomial 50,[62, 315, 325, 22, 340, 58, 46],⟨areaIndex (0,1,7),true,(3033/20000)⟩⟩, .regular ⟨.polynomial 71,[45, 315, 300, 23, 41, 316, 48],⟨areaIndex (0,7,8),true,(107543/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 317, 54, 60, 327, 19, 48],⟨areaIndex (1,5,7),true,(334287/1000000)⟩⟩, .regular ⟨.polynomial 52,[328, 19, 306, 61, 13, 318, 49],⟨areaIndex (1,7,9),true,(30369/250000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 318, 303, 62, 67, 319, 51],⟨areaIndex (1,7,8),true,(38341/250000)⟩⟩, .regular ⟨.polynomial 54,[57, 319, 304, 24, 310, 320, 52],⟨areaIndex (3,7,8),true,(139551/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 306, 58, 327, 331, 307, 42],⟨areaIndex (3,4,8),true,(186609/1000000)⟩⟩, .regular ⟨.polynomial 18,[31, 306, 27, 312, 332, 308, 50],⟨areaIndex (1,5,8),true,(232603/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(232603/1000000)⟩, ⟨areaIndex (3,4,8),true,(186609/1000000)⟩, ⟨areaIndex (3,7,8),true,(139551/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(38341/250000)⟩, ⟨areaIndex (1,7,9),true,(30369/250000)⟩, ⟨areaIndex (1,5,7),true,(334287/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(107543/1000000)⟩, ⟨areaIndex (0,1,7),true,(3033/20000)⟩, ⟨areaIndex (4,7,9),true,(9673/62500)⟩,
   ⟨areaIndex (2,5,7),true,(155697/1000000)⟩, ⟨areaIndex (0,2,8),true,(193023/1000000)⟩, ⟨areaIndex (0,2,7),true,(32551/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 74,[32, 307, 31, 308, 264, 40, 39],⟨areaIndex (1,4,5),true,(72949/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 349, 334],⟨areaIndex (0,1,3),true,(6753/20000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 17, 324],⟨areaIndex (0,2,4),true,(379343/1000000)⟩⟩, .regular ⟨.polynomial 72,[9, 343, 309],⟨areaIndex (0,8,9),true,(293543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 333, 326],⟨areaIndex (1,2,4),true,(195219/500000)⟩⟩, .regular ⟨.polynomial 55,[37, 306, 269],⟨areaIndex (1,4,5),false,(562689/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[339, 11, 66],⟨areaIndex (1,3,5),true,(746919/1000000)⟩⟩, .regular ⟨.polynomial 56,[340, 10, 9],⟨areaIndex (1,3,8),true,(77183/200000)⟩⟩,
   .regular ⟨.polynomial 57,[337, 11, 316],⟨areaIndex (1,4,7),true,(84841/250000)⟩⟩, .regular ⟨.polynomial 25,[12, 13, 315],⟨areaIndex (1,8,9),true,(2299/6250)⟩⟩,
   .regular ⟨.polynomial 26,[27, 333, 26],⟨areaIndex (2,3,4),true,(88881/200000)⟩⟩, .regular ⟨.polynomial 28,[333, 24, 320],⟨areaIndex (2,4,5),true,(85207/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(85207/250000)⟩, ⟨areaIndex (2,3,4),true,(88881/200000)⟩, ⟨areaIndex (1,8,9),true,(2299/6250)⟩,
   ⟨areaIndex (1,4,7),true,(84841/250000)⟩, ⟨areaIndex (1,3,8),true,(77183/200000)⟩, ⟨areaIndex (1,3,5),true,(746919/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(562689/1000000)⟩, ⟨areaIndex (1,2,4),true,(195219/500000)⟩, ⟨areaIndex (0,8,9),true,(293543/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(379343/1000000)⟩, ⟨areaIndex (0,1,3),true,(6753/20000)⟩, ⟨areaIndex (1,4,5),true,(72949/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 58,[325, 14, 319],⟨areaIndex (3,5,7),true,(325551/1000000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (0,3,4),false,(13247/20000)⟩⟩,
   .regular ⟨.polynomial 30,[46],⟨areaIndex (0,1,4),false,(133259/500000)⟩⟩, .regular ⟨.polynomial 30,[36],⟨areaIndex (1,3,4),false,(884557/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(111119/200000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(164793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[64, 326, 24, 33, 360, 26],⟨areaIndex (4,8,9),true,(84131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[3, 35, 10, 352, 370, 48, 364],⟨areaIndex (0,5,7),true,(172711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[4, 36, 11, 353, 4],⟨areaIndex (3,4,7),false,(452193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[5, 37, 12, 354, 322, 338],⟨areaIndex (3,5,7),false,(248203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[6, 38, 13, 355, 16, 286],⟨areaIndex (4,5,7),false,(8101/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[7, 24, 352, 15, 374, 52, 368],⟨areaIndex (0,5,8),true,(28711/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(28711/250000)⟩, ⟨areaIndex (4,5,7),false,(8101/20000)⟩, ⟨areaIndex (3,5,7),false,(248203/500000)⟩,
   ⟨areaIndex (3,4,7),false,(452193/1000000)⟩, ⟨areaIndex (0,5,7),true,(172711/1000000)⟩, ⟨areaIndex (4,8,9),true,(84131/500000)⟩,
   ⟨areaIndex (2,3,4),false,(164793/250000)⟩, ⟨areaIndex (2,4,5),false,(111119/200000)⟩, ⟨areaIndex (1,3,4),false,(884557/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(133259/500000)⟩, ⟨areaIndex (0,3,4),false,(13247/20000)⟩, ⟨areaIndex (3,5,7),true,(325551/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[8, 25, 353, 16, 8],⟨areaIndex (1,3,8),false,(151237/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[326, 12, 30, 358, 10, 11, 370],⟨areaIndex (0,4,7),false,(461263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[327, 13, 31, 359, 10, 25],⟨areaIndex (1,4,7),false,(496947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[328, 14, 32, 360, 328],⟨areaIndex (1,5,7),false,(28581/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[329, 15, 33, 361, 48, 354],⟨areaIndex (2,3,7),true,(106653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[330, 16, 34, 362, 61, 346],⟨areaIndex (3,4,7),true,(249891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 32, 33, 363, 366, 354, 53],⟨areaIndex (2,7,9),true,(126683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 339, 34, 360, 4],⟨areaIndex (1,7,8),false,(310947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[5, 340, 35, 361, 365, 11],⟨areaIndex (3,7,8),false,(13277/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[333, 14, 23, 362, 54, 375],⟨areaIndex (0,4,8),true,(9389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[12, 341, 36, 347, 32, 385, 41],⟨areaIndex (0,1,8),true,(74911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 342, 37, 348, 361, 44],⟨areaIndex (2,5,8),true,(159187/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(159187/1000000)⟩, ⟨areaIndex (0,1,8),true,(74911/500000)⟩, ⟨areaIndex (0,4,8),true,(9389/100000)⟩,
   ⟨areaIndex (3,7,8),false,(13277/50000)⟩, ⟨areaIndex (1,7,8),false,(310947/1000000)⟩, ⟨areaIndex (2,7,9),true,(126683/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(249891/1000000)⟩, ⟨areaIndex (2,3,7),true,(106653/1000000)⟩, ⟨areaIndex (1,5,7),false,(28581/50000)⟩,
   ⟨areaIndex (1,4,7),false,(496947/1000000)⟩, ⟨areaIndex (0,4,7),false,(461263/1000000)⟩, ⟨areaIndex (1,3,8),false,(151237/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 343, 344, 345, 33, 58, 47],⟨areaIndex (0,2,8),true,(193457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[14, 344, 345, 346, 69, 30, 370],⟨areaIndex (1,3,8),true,(97549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[15, 345, 346, 347, 29, 43],⟨areaIndex (1,7,8),true,(154671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[16, 346, 347, 348, 303, 18],⟨areaIndex (3,4,8),false,(314803/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 348],⟨areaIndex (1,3,4),true,(739401/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 348],⟨areaIndex (1,3,5),true,(754521/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 8, 364],⟨areaIndex (0,2,4),true,(380347/1000000)⟩⟩, .regular ⟨.polynomial 38,[390, 19, 356],⟨areaIndex (0,3,5),true,(75211/250000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 50, 352],⟨areaIndex (0,4,7),true,(294433/1000000)⟩⟩, .regular ⟨.polynomial 40,[374, 6, 353],⟨areaIndex (1,4,7),true,(340671/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 369, 16],⟨areaIndex (2,3,4),true,(56193/125000)⟩⟩, .regular ⟨.polynomial 62,[18, 367, 49],⟨areaIndex (2,3,8),true,(84801/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(84801/250000)⟩, ⟨areaIndex (2,3,4),true,(56193/125000)⟩, ⟨areaIndex (1,4,7),true,(340671/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(294433/1000000)⟩, ⟨areaIndex (0,3,5),true,(75211/250000)⟩, ⟨areaIndex (0,2,4),true,(380347/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(754521/1000000)⟩, ⟨areaIndex (1,3,4),true,(739401/1000000)⟩, ⟨areaIndex (3,4,8),false,(314803/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(154671/1000000)⟩, ⟨areaIndex (1,3,8),true,(97549/250000)⟩, ⟨areaIndex (0,2,8),true,(193457/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[370, 12, 357],⟨areaIndex (2,4,5),true,(345187/1000000)⟩⟩, .regular ⟨.polynomial 42,[372, 18, 57],⟨areaIndex (2,4,9),true,(374451/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[370, 19, 356],⟨areaIndex (2,8,9),true,(312683/1000000)⟩⟩, .regular ⟨.polynomial 44,[404, 396, 402, 8, 36],⟨areaIndex (0,2,5),true,(165171/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[50, 51, 403, 11, 353],⟨areaIndex (0,1,4),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 71, 389, 12, 353],⟨areaIndex (1,2,3),true,(32351/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 369, 13, 378, 36],⟨areaIndex (1,3,9),true,(7661/62500)⟩⟩, .regular ⟨.polynomial 7,[1, 42, 388, 381, 356],⟨areaIndex (2,3,7),true,(6733/62500)⟩⟩,
   .regular ⟨.polynomial 8,[15, 43, 389, 373, 357],⟨areaIndex (3,4,7),true,(251837/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 38, 399, 386, 357],⟨areaIndex (0,4,8),true,(23649/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 66, 400, 366, 32],⟨areaIndex (4,8,9),true,(10729/62500)⟩⟩, .regular ⟨.polynomial 65,[21, 381, 388, 11, 19],⟨areaIndex (1,2,8),true,(215481/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(215481/1000000)⟩, ⟨areaIndex (4,8,9),true,(10729/62500)⟩, ⟨areaIndex (0,4,8),true,(23649/250000)⟩,
   ⟨areaIndex (3,4,7),true,(251837/1000000)⟩, ⟨areaIndex (2,3,7),true,(6733/62500)⟩, ⟨areaIndex (1,3,9),true,(7661/62500)⟩,
   ⟨areaIndex (1,2,3),true,(32351/250000)⟩, ⟨areaIndex (0,1,4),true,(59599/500000)⟩, ⟨areaIndex (0,2,5),true,(165171/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(312683/1000000)⟩, ⟨areaIndex (2,4,9),true,(374451/1000000)⟩, ⟨areaIndex (2,4,5),true,(345187/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 76,[61, 367, 373, 368, 27],⟨areaIndex (4,5,8),true,(97927/1000000)⟩⟩, .regular ⟨.polynomial 69,[56, 401, 11, 68, 397, 16, 361],⟨areaIndex (0,2,7),true,(134717/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[57, 58, 12, 27, 398, 4, 362],⟨areaIndex (0,2,8),true,(50181/250000)⟩⟩, .regular ⟨.polynomial 70,[370, 9, 383, 21, 27, 396, 38],⟨areaIndex (2,5,7),true,(160359/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[372, 9, 370, 23, 5, 397, 39],⟨areaIndex (4,7,9),true,(158903/1000000)⟩⟩, .regular ⟨.polynomial 50,[63, 388, 398, 22, 413, 60, 47],⟨areaIndex (0,1,7),true,(4887/31250)⟩⟩,
   .regular ⟨.polynomial 71,[46, 388, 373, 23, 42, 389, 49],⟨areaIndex (0,7,8),true,(55899/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 390, 54, 62, 400, 18, 49],⟨areaIndex (1,5,7),true,(173991/500000)⟩⟩,
   .regular ⟨.polynomial 52,[401, 18, 379, 63, 13, 391, 50],⟨areaIndex (1,7,9),true,(15651/125000)⟩⟩, .regular ⟨.polynomial 53,[1, 391, 376, 64, 69, 392, 52],⟨areaIndex (1,7,8),true,(162537/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 392, 377, 23, 383, 393, 53],⟨areaIndex (3,7,8),true,(36327/250000)⟩⟩, .regular ⟨.polynomial 17,[29, 379, 58, 400, 404, 10, 31],⟨areaIndex (1,5,7),true,(348007/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(348007/1000000)⟩, ⟨areaIndex (3,7,8),true,(36327/250000)⟩, ⟨areaIndex (1,7,8),true,(162537/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(15651/125000)⟩, ⟨areaIndex (1,5,7),true,(173991/500000)⟩, ⟨areaIndex (0,7,8),true,(55899/500000)⟩,
   ⟨areaIndex (0,1,7),true,(4887/31250)⟩, ⟨areaIndex (4,7,9),true,(158903/1000000)⟩, ⟨areaIndex (2,5,7),true,(160359/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(50181/250000)⟩, ⟨areaIndex (0,2,7),true,(134717/1000000)⟩, ⟨areaIndex (4,5,8),true,(97927/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[30, 380, 59, 401, 405, 11, 44],⟨areaIndex (3,4,8),true,(38331/200000)⟩⟩, .regular ⟨.polynomial 18,[32, 380, 27, 386, 406, 12, 52],⟨areaIndex (1,5,8),true,(7571/31250)⟩⟩,
   .regular ⟨.polynomial 74,[33, 381, 32, 382, 338, 42, 41],⟨areaIndex (1,4,5),true,(16489/100000)⟩⟩, .regular ⟨.polynomial 19,[9, 423, 408],⟨areaIndex (0,1,3),true,(21399/62500)⟩⟩,
   .regular ⟨.polynomial 20,[13, 18, 398],⟨areaIndex (0,2,4),true,(2427/6250)⟩⟩, .regular ⟨.polynomial 22,[17, 406, 399],⟨areaIndex (1,2,4),true,(401481/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[37, 379, 342],⟨areaIndex (1,4,5),false,(55677/100000)⟩⟩, .regular ⟨.polynomial 75,[412, 7, 66],⟨areaIndex (1,3,5),true,(383279/500000)⟩⟩,
   .regular ⟨.polynomial 56,[413, 10, 9],⟨areaIndex (1,3,8),true,(80169/200000)⟩⟩, .regular ⟨.polynomial 57,[410, 11, 389],⟨areaIndex (1,4,7),true,(348537/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[411, 382, 23],⟨areaIndex (1,8,9),false,(629641/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 14, 389],⟨areaIndex (1,8,9),true,(76149/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(76149/200000)⟩, ⟨areaIndex (1,8,9),false,(629641/1000000)⟩, ⟨areaIndex (1,4,7),true,(348537/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(80169/200000)⟩, ⟨areaIndex (1,3,5),true,(383279/500000)⟩, ⟨areaIndex (1,4,5),false,(55677/100000)⟩,
   ⟨areaIndex (1,2,4),true,(401481/1000000)⟩, ⟨areaIndex (0,2,4),true,(2427/6250)⟩, ⟨areaIndex (0,1,3),true,(21399/62500)⟩,
   ⟨areaIndex (1,4,5),true,(16489/100000)⟩, ⟨areaIndex (1,5,8),true,(7571/31250)⟩, ⟨areaIndex (3,4,8),true,(38331/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[14, 1, 390],⟨areaIndex (1,7,9),false,(46763/125000)⟩⟩, .regular ⟨.polynomial 26,[29, 408, 28],⟨areaIndex (2,3,4),true,(90513/200000)⟩⟩,
   .regular ⟨.polynomial 28,[408, 50, 25],⟨areaIndex (2,4,5),true,(175057/500000)⟩⟩, .regular ⟨.polynomial 58,[400, 16, 394],⟨areaIndex (3,5,7),true,(82827/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,3,4),false,(41101/62500)⟩⟩, .regular ⟨.polynomial 30,[48],⟨areaIndex (0,1,4),false,(260599/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37],⟨areaIndex (1,3,4),false,(440401/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(109487/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(324943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[67, 401, 26, 35, 435, 28],⟨areaIndex (4,8,9),true,(5391/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[3, 37, 12, 427, 445, 50, 439],⟨areaIndex (0,5,7),true,(43811/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[4, 38, 13, 428, 4],⟨areaIndex (3,4,7),false,(87853/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(87853/200000)⟩, ⟨areaIndex (0,5,7),true,(43811/250000)⟩, ⟨areaIndex (4,8,9),true,(5391/31250)⟩,
   ⟨areaIndex (2,3,4),false,(324943/500000)⟩, ⟨areaIndex (2,4,5),false,(109487/200000)⟩, ⟨areaIndex (1,3,4),false,(440401/500000)⟩,
   ⟨areaIndex (0,1,4),false,(260599/1000000)⟩, ⟨areaIndex (0,3,4),false,(41101/62500)⟩, ⟨areaIndex (3,5,7),true,(82827/250000)⟩,
   ⟨areaIndex (2,4,5),true,(175057/500000)⟩, ⟨areaIndex (2,3,4),true,(90513/200000)⟩, ⟨areaIndex (1,7,9),false,(46763/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[5, 39, 14, 429, 397, 413],⟨areaIndex (3,5,7),false,(483989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[6, 40, 15, 430, 18, 361],⟨areaIndex (4,5,7),false,(398753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[7, 25, 427, 17, 449, 54, 443],⟨areaIndex (0,5,8),true,(22989/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[8, 26, 428, 18, 8],⟨areaIndex (1,3,8),false,(596147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[401, 12, 28, 433, 10, 11, 445],⟨areaIndex (0,4,7),false,(113569/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[402, 13, 29, 434, 10, 26],⟨areaIndex (1,4,7),false,(243937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[403, 14, 30, 435, 403],⟨areaIndex (1,5,7),false,(565863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[404, 15, 31, 436, 49, 429],⟨areaIndex (2,3,7),true,(339/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[405, 16, 32, 437, 63, 421],⟨areaIndex (3,4,7),true,(32017/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 34, 35, 438, 441, 429, 54],⟨areaIndex (2,7,9),true,(12727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 414, 36, 435, 4],⟨areaIndex (1,7,8),false,(150937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[5, 415, 37, 436, 407, 22],⟨areaIndex (1,8,9),false,(156167/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(156167/250000)⟩, ⟨areaIndex (1,7,8),false,(150937/500000)⟩, ⟨areaIndex (2,7,9),true,(12727/100000)⟩,
   ⟨areaIndex (3,4,7),true,(32017/125000)⟩, ⟨areaIndex (2,3,7),true,(339/3125)⟩, ⟨areaIndex (1,5,7),false,(565863/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(243937/500000)⟩, ⟨areaIndex (0,4,7),false,(113569/250000)⟩, ⟨areaIndex (1,3,8),false,(596147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(22989/200000)⟩, ⟨areaIndex (4,5,7),false,(398753/1000000)⟩, ⟨areaIndex (3,5,7),false,(483989/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[6, 416, 38, 437, 441, 12],⟨areaIndex (3,7,8),false,(25407/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[409, 15, 25, 438, 56, 451],⟨areaIndex (0,4,8),true,(95163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 417, 39, 423, 436, 46],⟨areaIndex (2,5,8),true,(164167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 418, 419, 50, 34, 59, 49],⟨areaIndex (0,2,8),true,(100483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[14, 419, 420, 51, 71, 32, 445],⟨areaIndex (1,3,8),true,(8017/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[15, 420, 421, 52, 377, 17],⟨areaIndex (3,4,8),false,(38217/125000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 422],⟨areaIndex (1,3,4),true,(372579/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 5, 437],⟨areaIndex (0,2,4),true,(389129/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[449, 44, 28],⟨areaIndex (1,3,5),true,(154463/200000)⟩⟩, .regular ⟨.polynomial 61,[13, 440, 12],⟨areaIndex (2,3,4),true,(28601/62500)⟩⟩,
   .regular ⟨.polynomial 62,[14, 438, 47],⟨areaIndex (2,3,8),true,(86697/250000)⟩⟩, .regular ⟨.polynomial 41,[441, 8, 58],⟨areaIndex (2,4,5),true,(177547/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(177547/500000)⟩, ⟨areaIndex (2,3,8),true,(86697/250000)⟩, ⟨areaIndex (2,3,4),true,(28601/62500)⟩,
   ⟨areaIndex (1,3,5),true,(154463/200000)⟩, ⟨areaIndex (0,2,4),true,(389129/1000000)⟩, ⟨areaIndex (1,3,4),true,(372579/500000)⟩,
   ⟨areaIndex (3,4,8),false,(38217/125000)⟩, ⟨areaIndex (1,3,8),true,(8017/20000)⟩, ⟨areaIndex (0,2,8),true,(100483/500000)⟩,
   ⟨areaIndex (2,5,8),true,(164167/1000000)⟩, ⟨areaIndex (0,4,8),true,(95163/1000000)⟩, ⟨areaIndex (3,7,8),false,(25407/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[443, 14, 55],⟨areaIndex (2,4,9),true,(379173/1000000)⟩⟩, .regular ⟨.polynomial 43,[441, 15, 427],⟨areaIndex (2,8,9),true,(31327/100000)⟩⟩,
   .regular ⟨.polynomial 64,[46, 47, 473, 7, 423],⟨areaIndex (0,1,4),true,(127003/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 68, 459, 8, 423],⟨areaIndex (1,2,3),true,(66259/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 439, 9, 448, 31],⟨areaIndex (1,3,9),true,(125597/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 37, 458, 451, 426],⟨areaIndex (2,3,7),true,(54761/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 38, 459, 443, 427],⟨areaIndex (3,4,7),true,(129031/500000)⟩⟩, .regular ⟨.polynomial 73,[4, 33, 469, 456, 427],⟨areaIndex (0,4,8),true,(24167/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 63, 470, 436, 27],⟨areaIndex (4,8,9),true,(17589/100000)⟩⟩, .regular ⟨.polynomial 65,[16, 451, 458, 10, 15],⟨areaIndex (1,2,8),true,(227419/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[57, 437, 443, 438, 21],⟨areaIndex (4,5,8),true,(20839/200000)⟩⟩, .regular ⟨.polynomial 70,[438, 7, 451, 14, 20, 464, 31],⟨areaIndex (2,5,7),true,(33353/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(33353/200000)⟩, ⟨areaIndex (4,5,8),true,(20839/200000)⟩, ⟨areaIndex (1,2,8),true,(227419/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(17589/100000)⟩, ⟨areaIndex (0,4,8),true,(24167/250000)⟩, ⟨areaIndex (3,4,7),true,(129031/500000)⟩,
   ⟨areaIndex (2,3,7),true,(54761/500000)⟩, ⟨areaIndex (1,3,9),true,(125597/1000000)⟩, ⟨areaIndex (1,2,3),true,(66259/500000)⟩,
   ⟨areaIndex (0,1,4),true,(127003/1000000)⟩, ⟨areaIndex (2,8,9),true,(31327/100000)⟩, ⟨areaIndex (2,4,9),true,(379173/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 14,[440, 7, 438, 17, 3, 465, 32],⟨areaIndex (4,7,9),true,(81639/500000)⟩⟩, .regular ⟨.polynomial 50,[57, 456, 466, 17, 481, 55, 40],⟨areaIndex (0,1,7),true,(162133/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[39, 456, 441, 18, 35, 457, 42],⟨areaIndex (0,7,8),true,(28851/250000)⟩⟩, .regular ⟨.polynomial 51,[18, 458, 47, 57, 468, 15, 42],⟨areaIndex (1,5,7),true,(366007/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[469, 15, 447, 58, 11, 459, 43],⟨areaIndex (1,7,9),true,(64843/500000)⟩⟩, .regular ⟨.polynomial 53,[1, 459, 444, 59, 63, 460, 45],⟨areaIndex (1,7,8),true,(171541/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 460, 445, 20, 451, 461, 46],⟨areaIndex (3,7,8),true,(2341/15625)⟩⟩, .regular ⟨.polynomial 17,[22, 447, 51, 468, 472, 8, 25],⟨areaIndex (1,5,7),true,(183699/500000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 448, 52, 469, 473, 9, 37],⟨areaIndex (3,4,8),true,(39701/200000)⟩⟩, .regular ⟨.polynomial 18,[26, 448, 59, 454, 474, 10, 45],⟨areaIndex (1,5,8),true,(126807/500000)⟩⟩,
   .regular ⟨.polynomial 74,[27, 449, 25, 450, 406, 35, 33],⟨areaIndex (1,4,5),true,(95941/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 491, 476],⟨areaIndex (0,1,3),true,(348133/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(348133/1000000)⟩, ⟨areaIndex (1,4,5),true,(95941/500000)⟩, ⟨areaIndex (1,5,8),true,(126807/500000)⟩,
   ⟨areaIndex (3,4,8),true,(39701/200000)⟩, ⟨areaIndex (1,5,7),true,(183699/500000)⟩, ⟨areaIndex (3,7,8),true,(2341/15625)⟩,
   ⟨areaIndex (1,7,8),true,(171541/1000000)⟩, ⟨areaIndex (1,7,9),true,(64843/500000)⟩, ⟨areaIndex (1,5,7),true,(366007/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(28851/250000)⟩, ⟨areaIndex (0,1,7),true,(162133/1000000)⟩, ⟨areaIndex (4,7,9),true,(81639/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 78,[54, 486, 444],⟨areaIndex (0,1,9),false,(57613/125000)⟩⟩, .regular ⟨.polynomial 67,[17, 10, 453],⟨areaIndex (0,4,7),true,(19067/62500)⟩⟩,
   .regular ⟨.polynomial 22,[16, 475, 468],⟨areaIndex (1,2,4),true,(413419/1000000)⟩⟩, .regular ⟨.polynomial 55,[32, 448, 411],⟨areaIndex (1,4,5),false,(551013/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[481, 10, 9],⟨areaIndex (1,3,8),true,(82873/200000)⟩⟩, .regular ⟨.polynomial 57,[478, 11, 457],⟨areaIndex (1,4,7),true,(357541/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 42, 456],⟨areaIndex (1,7,9),false,(360127/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 474, 24],⟨areaIndex (2,3,4),true,(57573/125000)⟩⟩,
   .regular ⟨.polynomial 28,[474, 41, 21],⟨areaIndex (2,4,5),true,(180681/500000)⟩⟩, .regular ⟨.polynomial 58,[466, 14, 460],⟨areaIndex (3,5,7),true,(20989/62500)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (0,3,4),false,(651867/1000000)⟩⟩, .regular ⟨.polynomial 30,[40],⟨areaIndex (0,1,4),false,(127421/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(127421/500000)⟩, ⟨areaIndex (0,3,4),false,(651867/1000000)⟩, ⟨areaIndex (3,5,7),true,(20989/62500)⟩,
   ⟨areaIndex (2,4,5),true,(180681/500000)⟩, ⟨areaIndex (2,3,4),true,(57573/125000)⟩, ⟨areaIndex (1,7,9),false,(360127/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(357541/1000000)⟩, ⟨areaIndex (1,3,8),true,(82873/200000)⟩, ⟨areaIndex (1,4,5),false,(551013/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(413419/1000000)⟩, ⟨areaIndex (0,4,7),true,(19067/62500)⟩, ⟨areaIndex (0,1,9),false,(57613/125000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 30,[33],⟨areaIndex (1,3,4),false,(872997/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(67427/125000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(319319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 467, 24, 31, 501, 26],⟨areaIndex (4,8,9),true,(176821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,1, true⟩,[465, 27, 500, 14, 4, 15],⟨areaIndex (0,1,7),false,(353627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[4, 34, 11, 494, 4],⟨areaIndex (3,4,7),false,(52807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[5, 35, 12, 495, 463, 479],⟨areaIndex (3,5,7),false,(469251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[6, 36, 13, 496, 15, 427],⟨areaIndex (4,5,7),false,(12249/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[7, 23, 493, 15, 7],⟨areaIndex (1,3,8),false,(145373/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[466, 11, 25, 498, 9, 10, 510],⟨areaIndex (0,4,7),false,(447253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[467, 12, 26, 499, 9, 23],⟨areaIndex (1,4,7),false,(476897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[468, 13, 27, 500, 468],⟨areaIndex (1,5,7),false,(561347/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(561347/1000000)⟩, ⟨areaIndex (1,4,7),false,(476897/1000000)⟩, ⟨areaIndex (0,4,7),false,(447253/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(145373/250000)⟩, ⟨areaIndex (4,5,7),false,(12249/31250)⟩, ⟨areaIndex (3,5,7),false,(469251/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(52807/125000)⟩, ⟨areaIndex (0,1,7),false,(353627/1000000)⟩, ⟨areaIndex (4,8,9),true,(176821/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(319319/500000)⟩, ⟨areaIndex (2,4,5),false,(67427/125000)⟩, ⟨areaIndex (1,3,4),false,(872997/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[469, 14, 28, 501, 44, 494],⟨areaIndex (2,3,7),true,(110127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[470, 15, 29, 502, 54, 486],⟨areaIndex (3,4,7),true,(261461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 31, 32, 503, 506, 494, 48],⟨areaIndex (2,7,9),true,(32057/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[4, 479, 33, 500, 15, 10],⟨areaIndex (0,1,8),false,(249133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[5, 480, 34, 501, 5],⟨areaIndex (1,7,8),false,(290897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[6, 481, 35, 502, 473, 22],⟨areaIndex (1,8,9),false,(76967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[7, 482, 36, 503, 507, 12],⟨areaIndex (3,7,8),false,(119777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[1, 481, 38, 37, 3, 30],⟨areaIndex (0,1,7),false,(346687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 483, 37, 489, 502, 44],⟨areaIndex (2,5,8),true,(170593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[13, 484, 485, 46, 29, 9],⟨areaIndex (1,5,8),false,(106427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[14, 485, 486, 47, 28, 38],⟨areaIndex (1,7,8),true,(86001/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[15, 486, 487, 48, 443, 17],⟨areaIndex (3,4,8),false,(4603/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(4603/15625)⟩, ⟨areaIndex (1,7,8),true,(86001/500000)⟩, ⟨areaIndex (1,5,8),false,(106427/250000)⟩,
   ⟨areaIndex (2,5,8),true,(170593/1000000)⟩, ⟨areaIndex (0,1,7),false,(346687/1000000)⟩, ⟨areaIndex (3,7,8),false,(119777/500000)⟩,
   ⟨areaIndex (1,8,9),false,(76967/125000)⟩, ⟨areaIndex (1,7,8),false,(290897/1000000)⟩, ⟨areaIndex (0,1,8),false,(249133/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32057/250000)⟩, ⟨areaIndex (3,4,7),true,(261461/1000000)⟩, ⟨areaIndex (2,3,7),true,(110127/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[41, 488],⟨areaIndex (1,3,4),true,(374837/500000)⟩⟩, .regular ⟨.polynomial 3,[514, 41, 27],⟨areaIndex (1,3,5),true,(398111/500000)⟩⟩,
   .regular ⟨.polynomial 79,[515, 3, 43],⟨areaIndex (1,3,8),true,(207413/500000)⟩⟩, .regular ⟨.polynomial 40,[512, 4, 491],⟨areaIndex (1,4,7),true,(179001/500000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 507, 14],⟨areaIndex (2,3,4),true,(116147/250000)⟩⟩, .regular ⟨.polynomial 62,[16, 505, 46],⟨areaIndex (2,3,8),true,(352951/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[508, 9, 55],⟨areaIndex (2,4,5),true,(91947/250000)⟩⟩, .regular ⟨.polynomial 43,[507, 16, 493],⟨areaIndex (2,8,9),true,(78557/250000)⟩⟩,
   .regular ⟨.polynomial 64,[44, 45, 539, 7, 489],⟨areaIndex (0,1,4),true,(1103/8000)⟩⟩, .regular ⟨.polynomial 64,[33, 490, 540, 8, 45],⟨areaIndex (1,4,5),false,(262281/500000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 65, 526, 9, 490],⟨areaIndex (1,2,3),true,(6801/50000)⟩⟩, .regular ⟨.polynomial 46,[0, 506, 10, 515, 32],⟨areaIndex (1,3,9),true,(8061/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(8061/62500)⟩, ⟨areaIndex (1,2,3),true,(6801/50000)⟩, ⟨areaIndex (1,4,5),false,(262281/500000)⟩,
   ⟨areaIndex (0,1,4),true,(1103/8000)⟩, ⟨areaIndex (2,8,9),true,(78557/250000)⟩, ⟨areaIndex (2,4,5),true,(91947/250000)⟩,
   ⟨areaIndex (2,3,8),true,(352951/1000000)⟩, ⟨areaIndex (2,3,4),true,(116147/250000)⟩, ⟨areaIndex (1,4,7),true,(179001/500000)⟩,
   ⟨areaIndex (1,3,8),true,(207413/500000)⟩, ⟨areaIndex (1,3,5),true,(398111/500000)⟩, ⟨areaIndex (1,3,4),true,(374837/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 7,[1, 38, 525, 518, 493],⟨areaIndex (2,3,7),true,(55657/500000)⟩⟩, .regular ⟨.polynomial 73,[4, 33, 535, 522, 493],⟨areaIndex (0,4,8),true,(9943/100000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 61, 536, 502, 28],⟨areaIndex (4,8,9),true,(90303/500000)⟩⟩, .regular ⟨.polynomial 65,[12, 517, 524, 9, 15],⟨areaIndex (1,2,8),true,(12119/50000)⟩⟩,
   .regular ⟨.polynomial 76,[55, 503, 509, 504, 21],⟨areaIndex (4,5,8),true,(7073/62500)⟩⟩, .regular ⟨.polynomial 14,[505, 5, 503, 16, 2, 530, 32],⟨areaIndex (4,7,9),true,(16941/100000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 521, 44, 51, 531, 11, 39],⟨areaIndex (1,5,7),true,(386899/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 521, 506, 52, 57, 522, 41],⟨areaIndex (1,7,8),true,(181707/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[46, 522, 507, 15, 513, 523, 42],⟨areaIndex (3,7,8),true,(154031/1000000)⟩⟩, .regular ⟨.polynomial 80,[57, 509, 534, 7, 549, 530, 21],⟨areaIndex (0,1,7),true,(3413/20000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 510, 48, 531, 535, 5, 22],⟨areaIndex (1,5,7),true,(196551/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 511, 49, 532, 536, 6, 35],⟨areaIndex (3,4,8),true,(103149/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103149/500000)⟩, ⟨areaIndex (1,5,7),true,(196551/500000)⟩, ⟨areaIndex (0,1,7),true,(3413/20000)⟩,
   ⟨areaIndex (3,7,8),true,(154031/1000000)⟩, ⟨areaIndex (1,7,8),true,(181707/1000000)⟩, ⟨areaIndex (1,5,7),true,(386899/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(16941/100000)⟩, ⟨areaIndex (4,5,8),true,(7073/62500)⟩, ⟨areaIndex (1,2,8),true,(12119/50000)⟩,
   ⟨areaIndex (4,8,9),true,(90303/500000)⟩, ⟨areaIndex (0,4,8),true,(9943/100000)⟩, ⟨areaIndex (2,3,7),true,(55657/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 18,[23, 511, 20, 517, 537, 7, 26],⟨areaIndex (3,4,7),true,(53341/200000)⟩⟩, .regular ⟨.polynomial 74,[24, 512, 23, 513, 469, 32, 30],⟨areaIndex (1,4,5),true,(45713/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 554, 539],⟨areaIndex (0,1,3),true,(7133/20000)⟩⟩, .regular ⟨.polynomial 22,[11, 536, 529],⟨areaIndex (1,2,4),true,(21419/50000)⟩⟩,
   .regular ⟨.polynomial 75,[541, 5, 54],⟨areaIndex (1,3,5),true,(410963/500000)⟩⟩, .regular ⟨.polynomial 56,[542, 9, 8],⟨areaIndex (1,3,8),true,(214369/500000)⟩⟩,
   .regular ⟨.polynomial 57,[539, 10, 518],⟨areaIndex (1,4,7),true,(367707/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 37, 517],⟨areaIndex (1,7,9),false,(341029/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 535, 7],⟨areaIndex (2,3,4),true,(471019/1000000)⟩⟩, .regular ⟨.polynomial 58,[526, 12, 520],⟨areaIndex (3,5,7),true,(340031/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 522, 521],⟨areaIndex (4,5,7),true,(9349/31250)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (0,3,4),false,(12867/20000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(12867/20000)⟩, ⟨areaIndex (4,5,7),true,(9349/31250)⟩, ⟨areaIndex (3,5,7),true,(340031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(471019/1000000)⟩, ⟨areaIndex (1,7,9),false,(341029/1000000)⟩, ⟨areaIndex (1,4,7),true,(367707/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(214369/500000)⟩, ⟨areaIndex (1,3,5),true,(410963/500000)⟩, ⟨areaIndex (1,2,4),true,(21419/50000)⟩,
   ⟨areaIndex (0,1,3),true,(7133/20000)⟩, ⟨areaIndex (1,4,5),true,(45713/200000)⟩, ⟨areaIndex (3,4,7),true,(53341/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 30,[35],⟨areaIndex (0,1,4),false,(125163/500000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (1,3,4),false,(6897/8000)⟩⟩,
   .support 82 ⟨areaIndex (1,7,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [18, 42] ⟨areaIndex (0,7,8),true,(120127/1000000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(528981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[54, 528, 1, 26, 562, 22],⟨areaIndex (4,8,9),true,(181969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[3, 16, 10, 554, 3],⟨areaIndex (3,4,7),false,(200709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[4, 17, 11, 555, 32, 486],⟨areaIndex (4,5,7),false,(374757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[5, 19, 552, 13, 5],⟨areaIndex (1,3,8),false,(562827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[525, 10, 21, 557, 7, 8, 569],⟨areaIndex (0,4,7),false,(439223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[526, 11, 22, 558, 7, 19],⟨areaIndex (1,4,7),false,(3709/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[527, 12, 23, 559, 527],⟨areaIndex (1,5,7),false,(27857/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[528, 13, 24, 560, 36, 553],⟨areaIndex (2,3,7),true,(27973/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(27973/250000)⟩, ⟨areaIndex (1,5,7),false,(27857/50000)⟩, ⟨areaIndex (1,4,7),false,(3709/8000)⟩,
   ⟨areaIndex (0,4,7),false,(439223/1000000)⟩, ⟨areaIndex (1,3,8),false,(562827/1000000)⟩, ⟨areaIndex (4,5,7),false,(374757/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(200709/500000)⟩, ⟨areaIndex (4,8,9),true,(181969/1000000)⟩, ⟨areaIndex (2,4,5),false,(528981/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120127/1000000)⟩, ⟨areaIndex (1,3,4),false,(6897/8000)⟩, ⟨areaIndex (0,1,4),false,(125163/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 27, 28, 561, 564, 552, 40],⟨areaIndex (2,7,9),true,(25911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[3, 537, 29, 558, 27, 4],⟨areaIndex (0,7,8),false,(114391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 538, 30, 559, 4],⟨areaIndex (1,7,8),false,(2221/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[5, 539, 31, 560, 531, 19],⟨areaIndex (1,8,9),false,(603931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[6, 540, 32, 561, 565, 10],⟨areaIndex (3,7,8),false,(5543/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[10, 540, 541, 36, 52, 24, 566],⟨areaIndex (1,3,8),true,(436851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[11, 541, 542, 37, 44, 7],⟨areaIndex (1,5,8),false,(102699/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[12, 542, 543, 38, 24, 32],⟨areaIndex (1,7,8),true,(94401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[13, 543, 544, 39, 500, 14],⟨areaIndex (3,4,8),false,(278123/1000000)⟩⟩, .regular ⟨.polynomial 0,[36, 545],⟨areaIndex (1,3,4),true,(753881/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[571, 35, 24],⟨areaIndex (1,3,5),true,(826133/1000000)⟩⟩, .regular ⟨.polynomial 40,[568, 3, 547],⟨areaIndex (1,4,7),true,(187401/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(187401/500000)⟩, ⟨areaIndex (1,3,5),true,(826133/1000000)⟩, ⟨areaIndex (1,3,4),true,(753881/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(278123/1000000)⟩, ⟨areaIndex (1,7,8),true,(94401/500000)⟩, ⟨areaIndex (1,5,8),false,(102699/250000)⟩,
   ⟨areaIndex (1,3,8),true,(436851/1000000)⟩, ⟨areaIndex (3,7,8),false,(5543/25000)⟩, ⟨areaIndex (1,8,9),false,(603931/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(2221/8000)⟩, ⟨areaIndex (0,7,8),false,(114391/500000)⟩, ⟨areaIndex (2,7,9),true,(25911/200000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 61,[12, 563, 35],⟨areaIndex (2,3,4),true,(471597/1000000)⟩⟩, .regular ⟨.polynomial 42,[564, 12, 43],⟨areaIndex (2,4,9),true,(78393/200000)⟩⟩,
   .regular ⟨.polynomial 43,[562, 13, 548],⟨areaIndex (2,8,9),true,(63111/200000)⟩⟩, .regular ⟨.polynomial 64,[36, 37, 594, 5, 544],⟨areaIndex (0,1,4),true,(153133/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 545, 595, 6, 37],⟨areaIndex (1,4,5),false,(498401/1000000)⟩⟩, .regular ⟨.polynomial 73,[1, 24, 587, 574, 545],⟨areaIndex (0,4,8),true,(3229/31250)⟩⟩,
   .regular ⟨.polynomial 83,[594, 552, 586, 45, 16],⟨areaIndex (3,7,9),true,(50209/500000)⟩⟩, .regular ⟨.polynomial 84,[580, 32, 7, 33, 20],⟨areaIndex (3,4,7),true,(55737/200000)⟩⟩,
   .regular ⟨.polynomial 85,[14, 556, 577, 47, 11],⟨areaIndex (1,7,8),true,(197581/1000000)⟩⟩, .regular ⟨.polynomial 76,[45, 556, 562, 557, 16],⟨areaIndex (4,5,8),true,(125539/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[36, 572, 557, 9, 563, 573, 30],⟨areaIndex (3,7,8),true,(79521/500000)⟩⟩, .regular ⟨.polynomial 86,[43, 4, 9, 584, 587, 3, 551],⟨areaIndex (2,3,7),true,(58921/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58921/500000)⟩, ⟨areaIndex (3,7,8),true,(79521/500000)⟩, ⟨areaIndex (4,5,8),true,(125539/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(197581/1000000)⟩, ⟨areaIndex (3,4,7),true,(55737/200000)⟩, ⟨areaIndex (3,7,9),true,(50209/500000)⟩,
   ⟨areaIndex (0,4,8),true,(3229/31250)⟩, ⟨areaIndex (1,4,5),false,(498401/1000000)⟩, ⟨areaIndex (0,1,4),true,(153133/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(63111/200000)⟩, ⟨areaIndex (2,4,9),true,(78393/200000)⟩, ⟨areaIndex (2,3,4),true,(471597/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 80,[45, 560, 585, 6, 600, 581, 15],⟨areaIndex (0,1,7),true,(184907/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 561, 39, 582, 586, 3, 16],⟨areaIndex (1,5,7),true,(17277/40000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 562, 40, 583, 587, 4, 27],⟨areaIndex (3,4,8),true,(3369/15625)⟩⟩, .regular ⟨.polynomial 18,[17, 562, 15, 568, 588, 5, 20],⟨areaIndex (3,4,7),true,(141971/500000)⟩⟩,
   .regular ⟨.polynomial 74,[18, 563, 17, 564, 520, 25, 23],⟨areaIndex (1,4,5),true,(139789/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 605, 590],⟨areaIndex (0,1,3),true,(370907/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[41, 609, 1],⟨areaIndex (0,4,5),true,(30563/250000)⟩⟩, .regular ⟨.polynomial 75,[592, 5, 45],⟨areaIndex (1,3,5),true,(216239/250000)⟩⟩,
   .regular ⟨.polynomial 56,[593, 11, 9],⟨areaIndex (1,3,8),true,(449623/1000000)⟩⟩, .regular ⟨.polynomial 57,[590, 12, 569],⟨areaIndex (1,4,7),true,(383581/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 30, 568],⟨areaIndex (1,7,9),false,(6267/20000)⟩⟩, .regular ⟨.polynomial 26,[11, 586, 7],⟨areaIndex (2,3,4),true,(7731/15625)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7731/15625)⟩, ⟨areaIndex (1,7,9),false,(6267/20000)⟩, ⟨areaIndex (1,4,7),true,(383581/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(449623/1000000)⟩, ⟨areaIndex (1,3,5),true,(216239/250000)⟩, ⟨areaIndex (0,4,5),true,(30563/250000)⟩,
   ⟨areaIndex (0,1,3),true,(370907/1000000)⟩, ⟨areaIndex (1,4,5),true,(139789/500000)⟩, ⟨areaIndex (3,4,7),true,(141971/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3369/15625)⟩, ⟨areaIndex (1,5,7),true,(17277/40000)⟩, ⟨areaIndex (0,1,7),true,(184907/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 58,[577, 13, 571],⟨areaIndex (3,5,7),true,(172521/500000)⟩⟩, .regular ⟨.polynomial 81,[15, 573, 572],⟨areaIndex (4,5,7),true,(311539/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (0,3,4),false,(629093/1000000)⟩⟩, .regular ⟨.polynomial 30,[29],⟨areaIndex (0,1,4),false,(246119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (1,3,4),false,(846867/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(7894/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[1, 14, 8, 603, 1],⟨areaIndex (3,4,7),false,(185143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,4,5, true⟩,[2, 15, 9, 604, 26, 535],⟨areaIndex (4,5,7),false,(178261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[3, 17, 601, 11, 3],⟨areaIndex (1,3,8),false,(538251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,0,4, false⟩,[574, 8, 19, 606, 5, 6, 14],⟨areaIndex (0,4,7),false,(425071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[575, 9, 20, 607, 5, 17],⟨areaIndex (1,4,7),false,(445963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[576, 10, 21, 608, 576],⟨areaIndex (1,5,7),false,(552129/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(552129/1000000)⟩, ⟨areaIndex (1,4,7),false,(445963/1000000)⟩, ⟨areaIndex (0,4,7),false,(425071/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(538251/1000000)⟩, ⟨areaIndex (4,5,7),false,(178261/500000)⟩, ⟨areaIndex (3,4,7),false,(185143/500000)⟩,
   ⟨areaIndex (2,4,5),false,(7894/15625)⟩, ⟨areaIndex (1,3,4),false,(846867/1000000)⟩, ⟨areaIndex (0,1,4),false,(246119/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(629093/1000000)⟩, ⟨areaIndex (4,5,7),true,(311539/1000000)⟩, ⟨areaIndex (3,5,7),true,(172521/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 25, 27, 609, 612, 600, 33],⟨areaIndex (2,7,9),true,(131453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[2, 585, 28, 606, 24, 3],⟨areaIndex (0,7,8),false,(8369/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[3, 586, 29, 607, 3],⟨areaIndex (1,7,8),false,(259963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,9, true⟩,[4, 587, 30, 608, 579, 16],⟨areaIndex (1,8,9),false,(293329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[5, 588, 31, 609, 42, 24],⟨areaIndex (3,4,8),true,(27053/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,7, false⟩,[6, 589, 32, 610, 614, 10],⟨areaIndex (3,7,8),false,(39291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[10, 589, 590, 32, 44, 22, 615],⟨areaIndex (1,3,8),true,(11669/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[11, 590, 591, 33, 21, 29],⟨areaIndex (1,7,8),true,(212727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[12, 591, 592, 34, 548, 13],⟨areaIndex (3,4,8),false,(256927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[13, 592, 593, 35, 29, 20],⟨areaIndex (3,7,8),true,(20509/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[14, 593, 594, 36, 14],⟨areaIndex (4,5,8),false,(85261/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 616, 6],⟨areaIndex (1,3,4),true,(97023/125000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(97023/125000)⟩, ⟨areaIndex (4,5,8),false,(85261/500000)⟩, ⟨areaIndex (3,7,8),true,(20509/125000)⟩,
   ⟨areaIndex (3,4,8),false,(256927/1000000)⟩, ⟨areaIndex (1,7,8),true,(212727/1000000)⟩, ⟨areaIndex (1,3,8),true,(11669/25000)⟩,
   ⟨areaIndex (3,7,8),false,(39291/200000)⟩, ⟨areaIndex (3,4,8),true,(27053/125000)⟩, ⟨areaIndex (1,8,9),false,(293329/500000)⟩,
   ⟨areaIndex (1,7,8),false,(259963/1000000)⟩, ⟨areaIndex (0,7,8),false,(8369/40000)⟩, ⟨areaIndex (2,7,9),true,(131453/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 79,[621, 4, 2],⟨areaIndex (1,3,8),true,(469799/1000000)⟩⟩, .regular ⟨.polynomial 40,[618, 5, 597],⟨areaIndex (1,4,7),true,(398727/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 610, 4],⟨areaIndex (2,3,8),true,(187457/500000)⟩⟩, .regular ⟨.polynomial 43,[611, 14, 597],⟨areaIndex (2,8,9),true,(317453/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[605, 6, 599],⟨areaIndex (3,5,7),true,(43759/125000)⟩⟩, .regular ⟨.polynomial 89,[5, 615, 622, 29, 8],⟨areaIndex (1,2,4),true,(115013/250000)⟩⟩,
   .regular ⟨.polynomial 83,[642, 600, 634, 8, 16],⟨areaIndex (3,7,9),true,(114267/1000000)⟩⟩, .regular ⟨.polynomial 84,[628, 29, 5, 2, 19],⟨areaIndex (3,4,7),true,(76321/250000)⟩⟩,
   .regular ⟨.polynomial 90,[0, 603, 3, 604, 24],⟨areaIndex (3,7,8),true,(170951/1000000)⟩⟩, .regular ⟨.polynomial 65,[8, 619, 626, 6, 12],⟨areaIndex (1,2,8),true,(305761/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[9, 606, 627, 1, 19],⟨areaIndex (3,4,8),true,(229223/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 12, 628, 606, 607],⟨areaIndex (1,5,8),false,(383661/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(383661/1000000)⟩, ⟨areaIndex (3,4,8),true,(229223/1000000)⟩, ⟨areaIndex (1,2,8),true,(305761/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(170951/1000000)⟩, ⟨areaIndex (3,4,7),true,(76321/250000)⟩, ⟨areaIndex (3,7,9),true,(114267/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(115013/250000)⟩, ⟨areaIndex (3,5,7),true,(43759/125000)⟩, ⟨areaIndex (2,8,9),true,(317453/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(187457/500000)⟩, ⟨areaIndex (1,4,7),true,(398727/1000000)⟩, ⟨areaIndex (1,3,8),true,(469799/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 11,[9, 607, 620, 613, 18],⟨areaIndex (2,5,8),true,(110753/500000)⟩⟩, .regular ⟨.polynomial 76,[2, 608, 614, 609, 14],⟨areaIndex (3,7,8),true,(35147/200000)⟩⟩,
   .regular ⟨.polynomial 76,[3, 609, 615, 610, 20],⟨areaIndex (4,5,8),true,(152537/1000000)⟩⟩, .regular ⟨.polynomial 92,[636, 625, 1, 9, 14, 626, 24],⟨areaIndex (2,3,4),true,(128083/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 626, 611, 0, 617, 627, 34],⟨areaIndex (3,7,8),true,(17587/100000)⟩⟩, .regular ⟨.polynomial 93,[7, 10, 13, 638, 641, 0, 25],⟨areaIndex (2,3,7),true,(137759/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 613, 16, 619, 639, 3, 6],⟨areaIndex (3,4,7),true,(12871/40000)⟩⟩, .regular ⟨.polynomial 26,[1, 630, 0],⟨areaIndex (2,3,4),true,(276267/500000)⟩⟩,
   .regular ⟨.polynomial 28,[630, 7, 5],⟨areaIndex (2,4,5),true,(467043/1000000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (2,4,5),false,(223733/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(223733/500000)⟩, ⟨areaIndex (2,4,5),true,(467043/1000000)⟩, ⟨areaIndex (2,3,4),true,(276267/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12871/40000)⟩, ⟨areaIndex (2,3,7),true,(137759/1000000)⟩, ⟨areaIndex (3,7,8),true,(17587/100000)⟩,
   ⟨areaIndex (2,3,4),true,(128083/250000)⟩, ⟨areaIndex (4,5,8),true,(152537/1000000)⟩, ⟨areaIndex (3,7,8),true,(35147/200000)⟩,
   ⟨areaIndex (2,5,8),true,(110753/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (2,4,5)) (low := (467043/1000000))
    (high := (223733/500000)) hb51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppmmStage0
