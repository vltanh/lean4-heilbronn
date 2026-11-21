module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(5907279113/40000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5907279113/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 4 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 0 1 3 4

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 9 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 9 0 2 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 2 3 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 8 9 2 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 0 2 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,4,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,4,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 7 0 1 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 7 0 2 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,4)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 3 1 2 4 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,5,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms62 : SignedPoly := [((1),[(0,2,9),(0,2,7)]), ((-1023/1000),[(0,2,9)]), ((-1023/1000),[(2,7,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 7) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms63 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 1 9 0 2 3 4

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 7 0 1 2 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (1,4,9) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (2,3,4) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (2,8,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 7 8 2 3 4 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,3,4,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,4,7) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (0,4,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (0,8,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 2 3 0 4 5 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 3 4 7 8 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 8 9 0 1 2 4

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,4,5,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (4,5,7,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,8,9) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (4,5,7) 8

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 21],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 40, 21],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 24, 14],⟨areaIndex (2,4,7),false,(322051/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 28, 14],⟨areaIndex (2,8,9),false,(322051/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 34, 53, 38, 9],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 29, 50, 39, 13],⟨areaIndex (1,2,4),true,(11279/100000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 30, 33, 32, 8],⟨areaIndex (2,7,9),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 7,[53, 28, 48, 36, 14],⟨areaIndex (2,3,7),true,(20247/200000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 27, 51, 35, 10],⟨areaIndex (0,3,9),true,(49413/500000)⟩⟩, .regular ⟨.polynomial 9,[58, 38, 52, 3, 13],⟨areaIndex (0,2,4),true,(169549/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 25, 50, 36, 9],⟨areaIndex (2,4,5),true,(11051/100000)⟩⟩, .regular ⟨.polynomial 11,[1, 22, 49, 36, 12],⟨areaIndex (0,4,8),true,(96747/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(96747/1000000)⟩, ⟨areaIndex (2,4,5),true,(11051/100000)⟩, ⟨areaIndex (0,2,4),true,(169549/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49413/500000)⟩, ⟨areaIndex (2,3,7),true,(20247/200000)⟩, ⟨areaIndex (2,7,9),true,(20813/200000)⟩,
   ⟨areaIndex (1,2,4),true,(11279/100000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (2,8,9),false,(322051/500000)⟩,
   ⟨areaIndex (2,4,7),false,(322051/500000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 24, 36, 25, 9],⟨areaIndex (4,8,9),true,(3551/31250)⟩⟩, .regular ⟨.polynomial 13,[8, 37, 51, 47, 16],⟨areaIndex (0,2,9),true,(73277/500000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 23, 7, 1, 10],⟨areaIndex (4,7,9),true,(118563/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 56, 30, 61, 41, 57, 22],⟨areaIndex (2,5,7),true,(179411/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 7, 1, 62, 40, 57, 23],⟨areaIndex (2,7,9),true,(28129/200000)⟩⟩, .regular ⟨.polynomial 17,[30, 8, 26, 60, 4, 58, 15],⟨areaIndex (4,7,9),true,(6359/50000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 44, 36, 8, 59, 7, 20],⟨areaIndex (0,5,7),true,(119473/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 43, 36, 9, 10, 45, 21],⟨areaIndex (0,7,9),true,(31017/250000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 46, 63, 55, 69, 12, 24],⟨areaIndex (0,2,7),true,(32823/250000)⟩⟩, .regular ⟨.polynomial 21,[71, 3, 62, 51, 68, 40, 27],⟨areaIndex (1,3,7),true,(105001/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 4, 63, 46, 1, 41, 28],⟨areaIndex (2,3,7),true,(120441/1000000)⟩⟩, .regular ⟨.polynomial 23,[52, 32, 42, 46, 50, 36, 24],⟨areaIndex (3,7,8),true,(9859/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(9859/100000)⟩, ⟨areaIndex (2,3,7),true,(120441/1000000)⟩, ⟨areaIndex (1,3,7),true,(105001/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(32823/250000)⟩, ⟨areaIndex (0,7,9),true,(31017/250000)⟩, ⟨areaIndex (0,5,7),true,(119473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(6359/50000)⟩, ⟨areaIndex (2,7,9),true,(28129/200000)⟩, ⟨areaIndex (2,5,7),true,(179411/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(118563/1000000)⟩, ⟨areaIndex (0,2,9),true,(73277/500000)⟩, ⟨areaIndex (4,8,9),true,(3551/31250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 33, 50, 40, 1, 11, 20],⟨areaIndex (3,4,7),true,(20217/125000)⟩⟩, .regular ⟨.polynomial 25,[32, 66, 0],⟨areaIndex (0,4,7),false,(118821/200000)⟩⟩,
   .regular ⟨.polynomial 26,[67, 7, 44],⟨areaIndex (0,3,5),true,(305473/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 64, 40],⟨areaIndex (0,4,7),true,(282747/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 8, 37],⟨areaIndex (0,8,9),true,(77517/250000)⟩⟩, .regular ⟨.polynomial 29,[33, 7, 4],⟨areaIndex (1,4,7),false,(39223/62500)⟩⟩,
   .regular ⟨.polynomial 30,[53, 13, 39],⟨areaIndex (2,8,9),true,(65329/200000)⟩⟩, .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [46, 1] ⟨areaIndex (1,4,5),true,(21569/200000)⟩,
   .regular ⟨.polynomial 32,[61],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[40, 8, 5, 74, 28, 65, 63],⟨areaIndex (1,7,9),true,(15939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[41, 9, 6, 75, 20, 61, 58],⟨areaIndex (2,7,9),true,(3381/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[9, 48, 72, 23, 78, 10],⟨areaIndex (3,4,8),true,(5399/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5399/40000)⟩, ⟨areaIndex (2,7,9),true,(3381/20000)⟩, ⟨areaIndex (1,7,9),true,(15939/100000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (1,4,5),true,(21569/200000)⟩, ⟨areaIndex (2,8,9),true,(65329/200000)⟩,
   ⟨areaIndex (1,4,7),false,(39223/62500)⟩, ⟨areaIndex (0,8,9),true,(77517/250000)⟩, ⟨areaIndex (0,4,7),true,(282747/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(305473/1000000)⟩, ⟨areaIndex (0,4,7),false,(118821/200000)⟩, ⟨areaIndex (3,4,7),true,(20217/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[10, 49, 73, 24, 74, 18],⟨areaIndex (4,8,9),true,(129347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[43, 0, 8, 25, 43],⟨areaIndex (0,8,9),false,(654043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 47, 18, 75, 81, 2, 57],⟨areaIndex (3,4,7),true,(9321/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[42, 21, 5, 70, 33, 40],⟨areaIndex (2,4,7),false,(109613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[42, 1, 66, 17, 84, 13, 80],⟨areaIndex (0,5,7),true,(80587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[43, 2, 67, 18, 77, 74, 9],⟨areaIndex (1,5,7),true,(99341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[44, 3, 68, 19, 9, 42],⟨areaIndex (4,5,7),false,(110883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 56, 66, 68, 72, 4],⟨areaIndex (3,4,8),true,(37349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[4, 57, 67, 69, 68, 26],⟨areaIndex (4,8,9),true,(8709/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[46, 0, 14, 70, 91, 52, 36],⟨areaIndex (0,3,8),false,(561569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[47, 1, 15, 71, 32, 52],⟨areaIndex (0,8,9),false,(152297/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[48, 2, 16, 72, 41, 77],⟨areaIndex (1,4,8),true,(19337/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(19337/200000)⟩, ⟨areaIndex (0,8,9),false,(152297/250000)⟩, ⟨areaIndex (0,3,8),false,(561569/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(8709/62500)⟩, ⟨areaIndex (3,4,8),true,(37349/250000)⟩, ⟨areaIndex (4,5,7),false,(110883/250000)⟩,
   ⟨areaIndex (1,5,7),true,(99341/500000)⟩, ⟨areaIndex (0,5,7),true,(80587/500000)⟩, ⟨areaIndex (2,4,7),false,(109613/200000)⟩,
   ⟨areaIndex (3,4,7),true,(9321/50000)⟩, ⟨areaIndex (0,8,9),false,(654043/1000000)⟩, ⟨areaIndex (4,8,9),true,(129347/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[49, 3, 17, 73, 49],⟨areaIndex (2,8,9),false,(298879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 58, 14, 72, 78, 5, 68],⟨areaIndex (3,4,7),true,(202453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 59, 15, 73, 74, 5],⟨areaIndex (4,7,9),true,(7369/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[8, 61, 64, 65, 82, 9],⟨areaIndex (1,7,8),true,(313/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 62, 65, 66, 78, 36],⟨areaIndex (2,7,8),true,(96119/1000000)⟩⟩, .regular ⟨.polynomial 33,[29, 66],⟨areaIndex (0,3,4),true,(17461/25000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 67],⟨areaIndex (2,3,4),true,(17461/25000)⟩⟩, .regular ⟨.polynomial 0,[62, 96, 5],⟨areaIndex (0,4,7),false,(138347/250000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 15, 74],⟨areaIndex (0,3,5),true,(173587/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 5, 70],⟨areaIndex (1,4,7),true,(57969/200000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 5, 71],⟨areaIndex (2,4,7),true,(282119/1000000)⟩⟩, .regular ⟨.polynomial 2,[60, 24, 8],⟨areaIndex (2,4,7),false,(64209/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(64209/125000)⟩, ⟨areaIndex (2,4,7),true,(282119/1000000)⟩, ⟨areaIndex (1,4,7),true,(57969/200000)⟩,
   ⟨areaIndex (0,3,5),true,(173587/500000)⟩, ⟨areaIndex (0,4,7),false,(138347/250000)⟩, ⟨areaIndex (2,3,4),true,(17461/25000)⟩,
   ⟨areaIndex (0,3,4),true,(17461/25000)⟩, ⟨areaIndex (2,7,8),true,(96119/1000000)⟩, ⟨areaIndex (1,7,8),true,(313/3125)⟩,
   ⟨areaIndex (4,7,9),true,(7369/50000)⟩, ⟨areaIndex (3,4,7),true,(202453/1000000)⟩, ⟨areaIndex (2,8,9),false,(298879/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[61, 1, 25],⟨areaIndex (4,7,9),false,(378933/1000000)⟩⟩, .regular ⟨.polynomial 5,[112, 85, 51, 95, 69],⟨areaIndex (1,2,4),true,(2893/25000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 12, 103, 7, 69],⟨areaIndex (2,3,7),true,(131381/1000000)⟩⟩, .regular ⟨.polynomial 8,[109, 82, 9, 90, 65],⟨areaIndex (0,3,9),true,(99301/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[113, 9, 10, 2, 68],⟨areaIndex (0,2,4),true,(86461/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 80, 105, 6, 9],⟨areaIndex (2,4,5),true,(134593/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 33, 106, 7, 81],⟨areaIndex (0,2,4),false,(512903/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 22, 105, 92, 68],⟨areaIndex (0,4,8),true,(106779/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 17, 106, 81, 12],⟨areaIndex (4,8,9),true,(36267/250000)⟩⟩, .regular ⟨.polynomial 39,[7, 0, 99, 94, 70],⟨areaIndex (1,4,8),true,(3919/40000)⟩⟩,
   .regular ⟨.polynomial 12,[95, 19, 94, 83, 10],⟨areaIndex (4,8,9),true,(152331/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 80, 37, 84, 10],⟨areaIndex (1,7,8),true,(110253/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(110253/1000000)⟩, ⟨areaIndex (4,8,9),true,(152331/1000000)⟩, ⟨areaIndex (1,4,8),true,(3919/40000)⟩,
   ⟨areaIndex (4,8,9),true,(36267/250000)⟩, ⟨areaIndex (0,4,8),true,(106779/1000000)⟩, ⟨areaIndex (0,2,4),false,(512903/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(134593/1000000)⟩, ⟨areaIndex (0,2,4),true,(86461/500000)⟩, ⟨areaIndex (0,3,9),true,(99301/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(131381/1000000)⟩, ⟨areaIndex (1,2,4),true,(2893/25000)⟩, ⟨areaIndex (4,7,9),false,(378933/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[13, 81, 37, 85, 11],⟨areaIndex (2,7,8),true,(13841/125000)⟩⟩, .regular ⟨.polynomial 15,[7, 114, 88, 119, 14, 16, 80],⟨areaIndex (2,5,7),true,(205733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[87, 10, 83, 20, 3, 115, 28],⟨areaIndex (4,7,9),true,(78669/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 85, 115, 2, 119, 88, 42],⟨areaIndex (0,7,8),true,(14309/125000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 85, 95, 3, 103, 89, 77],⟨areaIndex (3,7,8),true,(101073/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 115, 78],⟨areaIndex (0,2,9),false,(129801/200000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 2, 91],⟨areaIndex (0,4,7),true,(314251/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 7, 92],⟨areaIndex (1,4,7),true,(75307/250000)⟩⟩,
   .regular ⟨.polynomial 45,[83, 46, 5],⟨areaIndex (1,4,7),false,(577577/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 7, 99],⟨areaIndex (2,3,5),true,(215057/500000)⟩⟩,
   .regular ⟨.polynomial 47,[107, 9, 95],⟨areaIndex (2,4,7),true,(37091/125000)⟩⟩, .regular ⟨.polynomial 48,[84, 48, 8],⟨areaIndex (2,4,7),false,(251857/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(251857/500000)⟩, ⟨areaIndex (2,4,7),true,(37091/125000)⟩, ⟨areaIndex (2,3,5),true,(215057/500000)⟩,
   ⟨areaIndex (1,4,7),false,(577577/1000000)⟩, ⟨areaIndex (1,4,7),true,(75307/250000)⟩, ⟨areaIndex (0,4,7),true,(314251/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(129801/200000)⟩, ⟨areaIndex (3,7,8),true,(101073/1000000)⟩, ⟨areaIndex (0,7,8),true,(14309/125000)⟩,
   ⟨areaIndex (4,7,9),true,(78669/500000)⟩, ⟨areaIndex (2,5,7),true,(205733/1000000)⟩, ⟨areaIndex (2,7,8),true,(13841/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[11, 49, 93],⟨areaIndex (2,8,9),true,(186389/500000)⟩⟩, .support 49 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 38] ⟨areaIndex (0,2,9),true,(150791/1000000)⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [101, 5] ⟨areaIndex (1,4,5),true,(121479/1000000)⟩, .support 50 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [102, 3] ⟨areaIndex (2,4,5),true,(141623/1000000)⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (3,4,5),false,(284943/500000)⟩⟩, .regular ⟨.polynomial 32,[34],⟨areaIndex (2,4,5),false,(7539/25000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(858377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[98, 41, 12, 132, 140, 95],⟨areaIndex (1,4,7),false,(557819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[99, 42, 13, 133, 87, 124, 122],⟨areaIndex (1,7,9),true,(79763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[100, 43, 14, 134, 7, 120, 117],⟨areaIndex (2,7,9),true,(172629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 44, 11, 31, 138, 37, 134],⟨areaIndex (0,5,7),true,(2826/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 45, 12, 32, 131, 128, 8],⟨areaIndex (1,5,7),true,(209003/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(209003/1000000)⟩, ⟨areaIndex (0,5,7),true,(2826/15625)⟩, ⟨areaIndex (2,7,9),true,(172629/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(79763/500000)⟩, ⟨areaIndex (1,4,7),false,(557819/1000000)⟩, ⟨areaIndex (2,3,4),false,(858377/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(7539/25000)⟩, ⟨areaIndex (3,4,5),false,(284943/500000)⟩, ⟨areaIndex (2,4,5),true,(141623/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(121479/1000000)⟩, ⟨areaIndex (0,2,9),true,(150791/1000000)⟩, ⟨areaIndex (2,8,9),true,(186389/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 46, 13, 33, 6, 7],⟨areaIndex (4,5,7),false,(671/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[13, 110, 24, 122, 42, 47],⟨areaIndex (3,4,8),true,(16633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[14, 111, 25, 123, 122, 23],⟨areaIndex (4,8,9),true,(157181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[100, 0, 14, 124, 145, 106, 35],⟨areaIndex (0,3,8),false,(269167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[101, 1, 15, 125, 38, 130],⟨areaIndex (1,4,8),true,(99663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[102, 2, 16, 126, 135, 104],⟨areaIndex (1,8,9),false,(121433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[103, 3, 17, 127, 103],⟨areaIndex (2,8,9),false,(579921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 112, 9, 30, 48, 5, 122],⟨areaIndex (3,4,7),true,(211921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[1, 113, 10, 31, 128, 5],⟨areaIndex (4,7,9),true,(158083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[8, 115, 118, 119, 25, 9],⟨areaIndex (1,7,8),true,(28287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[9, 116, 119, 120, 23, 32],⟨areaIndex (2,7,8),true,(4457/40000)⟩⟩, .regular ⟨.polynomial 33,[30, 120],⟨areaIndex (0,3,4),true,(700923/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(700923/1000000)⟩, ⟨areaIndex (2,7,8),true,(4457/40000)⟩, ⟨areaIndex (1,7,8),true,(28287/250000)⟩,
   ⟨areaIndex (4,7,9),true,(158083/1000000)⟩, ⟨areaIndex (3,4,7),true,(211921/1000000)⟩, ⟨areaIndex (2,8,9),false,(579921/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(121433/200000)⟩, ⟨areaIndex (1,4,8),true,(99663/1000000)⟩, ⟨areaIndex (0,3,8),false,(269167/500000)⟩,
   ⟨areaIndex (4,8,9),true,(157181/1000000)⟩, ⟨areaIndex (3,4,8),true,(16633/100000)⟩, ⟨areaIndex (4,5,7),false,(671/1600)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[31, 121],⟨areaIndex (2,3,4),true,(700923/1000000)⟩⟩, .regular ⟨.polynomial 0,[116, 150, 5],⟨areaIndex (0,4,7),false,(6799/12500)⟩⟩,
   .regular ⟨.polynomial 35,[151, 15, 128],⟨areaIndex (0,3,5),true,(22929/62500)⟩⟩, .regular ⟨.polynomial 36,[10, 5, 124],⟨areaIndex (1,4,7),true,(305811/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[137, 5, 125],⟨areaIndex (2,4,7),true,(11897/40000)⟩⟩, .regular ⟨.polynomial 2,[114, 19, 8],⟨areaIndex (2,4,7),false,(49939/100000)⟩⟩,
   .regular ⟨.polynomial 2,[115, 1, 20],⟨areaIndex (4,7,9),false,(22503/62500)⟩⟩, .regular ⟨.polynomial 52,[166, 153, 164, 29, 48],⟨areaIndex (0,1,9),true,(15691/100000)⟩⟩,
   .regular ⟨.polynomial 5,[167, 140, 51, 150, 38],⟨areaIndex (1,2,4),true,(62113/500000)⟩⟩, .regular ⟨.polynomial 8,[163, 136, 9, 144, 26],⟨areaIndex (0,3,9),true,(100861/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[167, 9, 10, 1, 122],⟨areaIndex (0,2,4),true,(180203/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 134, 159, 6, 9],⟨areaIndex (2,4,5),true,(143287/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(143287/1000000)⟩, ⟨areaIndex (0,2,4),true,(180203/1000000)⟩, ⟨areaIndex (0,3,9),true,(100861/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(62113/500000)⟩, ⟨areaIndex (0,1,9),true,(15691/100000)⟩, ⟨areaIndex (4,7,9),false,(22503/62500)⟩,
   ⟨areaIndex (2,4,7),false,(49939/100000)⟩, ⟨areaIndex (2,4,7),true,(11897/40000)⟩, ⟨areaIndex (1,4,7),true,(305811/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(22929/62500)⟩, ⟨areaIndex (0,4,7),false,(6799/12500)⟩, ⟨areaIndex (2,3,4),true,(700923/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[10, 30, 160, 7, 135],⟨areaIndex (0,2,4),false,(12219/25000)⟩⟩, .regular ⟨.polynomial 11,[2, 22, 159, 146, 122],⟨areaIndex (0,4,8),true,(111873/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 23, 152, 147, 123],⟨areaIndex (1,4,8),true,(50637/500000)⟩⟩, .regular ⟨.polynomial 12,[148, 18, 147, 136, 9],⟨areaIndex (4,8,9),true,(158681/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 133, 31, 137, 9],⟨areaIndex (1,7,8),true,(30049/250000)⟩⟩, .regular ⟨.polynomial 41,[12, 134, 31, 138, 10],⟨areaIndex (2,7,8),true,(60707/500000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 150, 164, 160, 129],⟨areaIndex (0,2,9),true,(38787/200000)⟩⟩, .regular ⟨.polynomial 15,[7, 168, 142, 173, 14, 16, 134],⟨areaIndex (2,5,7),true,(43969/200000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 10, 137, 20, 4, 169, 28],⟨areaIndex (4,7,9),true,(6637/40000)⟩⟩, .regular ⟨.polynomial 53,[178, 146, 159, 170, 13, 25, 135],⟨areaIndex (1,3,7),true,(122281/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 147, 154, 171, 3, 26, 136],⟨areaIndex (2,3,7),true,(139069/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 141, 171, 5, 175, 144, 41],⟨areaIndex (0,7,8),true,(60849/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60849/500000)⟩, ⟨areaIndex (2,3,7),true,(139069/1000000)⟩, ⟨areaIndex (1,3,7),true,(122281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(6637/40000)⟩, ⟨areaIndex (2,5,7),true,(43969/200000)⟩, ⟨areaIndex (0,2,9),true,(38787/200000)⟩,
   ⟨areaIndex (2,7,8),true,(60707/500000)⟩, ⟨areaIndex (1,7,8),true,(30049/250000)⟩, ⟨areaIndex (4,8,9),true,(158681/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(50637/500000)⟩, ⟨areaIndex (0,4,8),true,(111873/1000000)⟩, ⟨areaIndex (0,2,4),false,(12219/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[23, 141, 151, 6, 159, 145, 133],⟨areaIndex (3,7,8),true,(102549/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 25, 42],⟨areaIndex (0,2,3),false,(323107/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 172, 135],⟨areaIndex (0,2,9),false,(312431/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 3, 148],⟨areaIndex (0,4,7),true,(326571/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 40, 154],⟨areaIndex (1,3,5),true,(106071/250000)⟩⟩, .regular ⟨.polynomial 44,[14, 12, 150],⟨areaIndex (1,4,7),true,(31447/100000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 10, 156],⟨areaIndex (2,3,5),true,(225957/500000)⟩⟩, .regular ⟨.polynomial 47,[164, 13, 152],⟨areaIndex (2,4,7),true,(153707/500000)⟩⟩,
   .regular ⟨.polynomial 48,[141, 46, 11],⟨areaIndex (2,4,7),false,(122887/250000)⟩⟩, .regular ⟨.polynomial 30,[15, 47, 150],⟨areaIndex (2,8,9),true,(387043/1000000)⟩⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [157, 50] ⟨areaIndex (1,4,5),true,(126867/1000000)⟩, .support 50 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [158, 2] ⟨areaIndex (2,4,5),true,(144941/1000000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(144941/1000000)⟩, ⟨areaIndex (1,4,5),true,(126867/1000000)⟩, ⟨areaIndex (2,8,9),true,(387043/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(122887/250000)⟩, ⟨areaIndex (2,4,7),true,(153707/500000)⟩, ⟨areaIndex (2,3,5),true,(225957/500000)⟩,
   ⟨areaIndex (1,4,7),true,(31447/100000)⟩, ⟨areaIndex (1,3,5),true,(106071/250000)⟩, ⟨areaIndex (0,4,7),true,(326571/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(312431/500000)⟩, ⟨areaIndex (0,2,3),false,(323107/500000)⟩, ⟨areaIndex (3,7,8),true,(102549/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[5],⟨areaIndex (3,4,5),false,(274043/500000)⟩⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (2,4,5),false,(299077/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(855059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[154, 43, 11, 188, 196, 151],⟨areaIndex (1,4,7),false,(109333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[155, 44, 12, 189, 32, 180, 178],⟨areaIndex (1,7,9),true,(87401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[156, 45, 13, 190, 22, 176, 173],⟨areaIndex (2,7,9),true,(36809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,2, true⟩,[154, 46, 12, 20, 201, 16, 29],⟨areaIndex (0,2,7),false,(112379/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[3, 164, 26, 28, 202, 30, 0],⟨areaIndex (0,2,8),false,(9563/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[155, 23, 3, 14, 35, 153],⟨areaIndex (2,4,7),false,(122697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[51, 162, 4, 28, 204, 1, 18],⟨areaIndex (0,2,7),false,(445137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 50, 14, 23, 198, 43, 194],⟨areaIndex (0,5,7),true,(9573/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 51, 15, 24, 191, 18, 12],⟨areaIndex (1,5,7),true,(54403/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(54403/250000)⟩, ⟨areaIndex (0,5,7),true,(9573/50000)⟩, ⟨areaIndex (0,2,7),false,(445137/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(122697/250000)⟩, ⟨areaIndex (0,2,8),false,(9563/25000)⟩, ⟨areaIndex (0,2,7),false,(112379/250000)⟩,
   ⟨areaIndex (2,7,9),true,(36809/200000)⟩, ⟨areaIndex (1,7,9),true,(87401/500000)⟩, ⟨areaIndex (1,4,7),false,(109333/200000)⟩,
   ⟨areaIndex (2,3,4),false,(855059/1000000)⟩, ⟨areaIndex (2,4,5),false,(299077/1000000)⟩, ⟨areaIndex (3,4,5),false,(274043/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 52, 16, 25, 10, 11],⟨areaIndex (4,5,7),false,(397229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[4, 170, 31, 182, 48, 53],⟨areaIndex (3,4,8),true,(6919/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[5, 171, 32, 183, 182, 29],⟨areaIndex (4,8,9),true,(40737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[160, 30, 9, 19, 160],⟨areaIndex (2,4,7),false,(120033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,3, true⟩,[161, 1, 18, 185, 206, 167, 42],⟨areaIndex (0,3,8),false,(66333/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[162, 2, 19, 186, 34, 167],⟨areaIndex (0,8,9),false,(570693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[163, 3, 20, 187, 45, 192],⟨areaIndex (1,4,8),true,(102137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[164, 4, 21, 188, 197, 166],⟨areaIndex (1,8,9),false,(300153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[165, 5, 22, 189, 165],⟨areaIndex (2,8,9),false,(287077/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 174, 15, 39, 56, 7, 184],⟨areaIndex (3,4,7),true,(43421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[9, 176, 179, 180, 28, 10],⟨areaIndex (1,7,8),true,(31143/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[10, 177, 180, 181, 27, 39],⟨areaIndex (2,7,8),true,(61721/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(61721/500000)⟩, ⟨areaIndex (1,7,8),true,(31143/250000)⟩, ⟨areaIndex (3,4,7),true,(43421/200000)⟩,
   ⟨areaIndex (2,8,9),false,(287077/500000)⟩, ⟨areaIndex (1,8,9),false,(300153/500000)⟩, ⟨areaIndex (1,4,8),true,(102137/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(570693/1000000)⟩, ⟨areaIndex (0,3,8),false,(66333/125000)⟩, ⟨areaIndex (2,4,7),false,(120033/250000)⟩,
   ⟨areaIndex (4,8,9),true,(40737/250000)⟩, ⟨areaIndex (3,4,8),true,(6919/40000)⟩, ⟨areaIndex (4,5,7),false,(397229/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[35, 181],⟨areaIndex (0,3,4),true,(702399/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 182],⟨areaIndex (2,3,4),true,(702399/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[177, 211, 4],⟨areaIndex (0,4,7),false,(33671/62500)⟩⟩, .regular ⟨.polynomial 35,[212, 16, 189],⟨areaIndex (0,3,5),true,(18873/50000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 5, 185],⟨areaIndex (1,4,7),true,(319709/1000000)⟩⟩, .regular ⟨.polynomial 37,[198, 5, 186],⟨areaIndex (2,4,7),true,(154721/500000)⟩⟩,
   .regular ⟨.polynomial 2,[175, 0, 24],⟨areaIndex (4,7,9),false,(67323/200000)⟩⟩, .regular ⟨.polynomial 57,[226, 6, 224, 221, 54],⟨areaIndex (0,1,3),true,(183391/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[227, 214, 225, 49, 55],⟨areaIndex (0,1,9),true,(173991/1000000)⟩⟩, .regular ⟨.polynomial 5,[228, 201, 58, 211, 42],⟨areaIndex (1,2,4),true,(13011/100000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 205, 212, 8, 179],⟨areaIndex (1,2,3),true,(93269/1000000)⟩⟩, .regular ⟨.polynomial 8,[225, 198, 10, 206, 32],⟨areaIndex (0,3,9),true,(101413/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(101413/1000000)⟩, ⟨areaIndex (1,2,3),true,(93269/1000000)⟩, ⟨areaIndex (1,2,4),true,(13011/100000)⟩,
   ⟨areaIndex (0,1,9),true,(173991/1000000)⟩, ⟨areaIndex (0,1,3),true,(183391/1000000)⟩, ⟨areaIndex (4,7,9),false,(67323/200000)⟩,
   ⟨areaIndex (2,4,7),true,(154721/500000)⟩, ⟨areaIndex (1,4,7),true,(319709/1000000)⟩, ⟨areaIndex (0,3,5),true,(18873/50000)⟩,
   ⟨areaIndex (0,4,7),false,(33671/62500)⟩, ⟨areaIndex (2,3,4),true,(702399/1000000)⟩, ⟨areaIndex (0,3,4),true,(702399/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 9,[229, 10, 11, 2, 184],⟨areaIndex (0,2,4),true,(46301/250000)⟩⟩, .regular ⟨.polynomial 10,[0, 196, 221, 7, 10],⟨areaIndex (2,4,5),true,(149331/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 36, 222, 8, 197],⟨areaIndex (0,2,4),false,(474357/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 24, 221, 208, 184],⟨areaIndex (0,4,8),true,(114107/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 25, 214, 209, 185],⟨areaIndex (1,4,8),true,(25823/250000)⟩⟩, .regular ⟨.polynomial 12,[210, 56, 209, 198, 25],⟨areaIndex (4,8,9),true,(41641/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 195, 37, 199, 11],⟨areaIndex (1,7,8),true,(136623/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 196, 37, 200, 12],⟨areaIndex (2,7,8),true,(6817/50000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 212, 226, 222, 191],⟨areaIndex (0,2,9),true,(20719/100000)⟩⟩, .regular ⟨.polynomial 59,[11, 9, 213, 13, 223, 20, 192],⟨areaIndex (0,2,3),true,(230113/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 231, 205, 0, 16, 18, 197],⟨areaIndex (2,5,7),true,(229597/1000000)⟩⟩, .regular ⟨.polynomial 17,[204, 11, 200, 22, 5, 232, 30],⟨areaIndex (4,7,9),true,(8503/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(8503/50000)⟩, ⟨areaIndex (2,5,7),true,(229597/1000000)⟩, ⟨areaIndex (0,2,3),true,(230113/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(20719/100000)⟩, ⟨areaIndex (2,7,8),true,(6817/50000)⟩, ⟨areaIndex (1,7,8),true,(136623/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(41641/250000)⟩, ⟨areaIndex (1,4,8),true,(25823/250000)⟩, ⟨areaIndex (0,4,8),true,(114107/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(474357/1000000)⟩, ⟨areaIndex (2,4,5),true,(149331/1000000)⟩, ⟨areaIndex (0,2,4),true,(46301/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[241, 209, 222, 233, 15, 26, 198],⟨areaIndex (1,3,7),true,(63709/500000)⟩⟩, .regular ⟨.polynomial 54,[12, 210, 217, 234, 4, 27, 199],⟨areaIndex (2,3,7),true,(144009/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 204, 234, 6, 238, 207, 48],⟨areaIndex (0,7,8),true,(25781/200000)⟩⟩, .regular ⟨.polynomial 23,[25, 204, 214, 7, 222, 208, 196],⟨areaIndex (3,7,8),true,(52193/500000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 27, 49],⟨areaIndex (0,2,3),false,(627017/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 2, 210],⟨areaIndex (0,4,7),true,(84003/250000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 42, 216],⟨areaIndex (1,3,5),true,(43803/100000)⟩⟩, .regular ⟨.polynomial 44,[14, 12, 212],⟨areaIndex (1,4,7),true,(66583/200000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 9, 218],⟨areaIndex (2,3,5),true,(233303/500000)⟩⟩, .regular ⟨.polynomial 60,[55, 41, 216],⟨areaIndex (2,5,7),false,(500209/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[227, 14, 215],⟨areaIndex (2,4,7),true,(16117/50000)⟩⟩, .regular ⟨.polynomial 48,[204, 53, 11],⟨areaIndex (2,4,7),false,(475997/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(475997/1000000)⟩, ⟨areaIndex (2,4,7),true,(16117/50000)⟩, ⟨areaIndex (2,5,7),false,(500209/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(233303/500000)⟩, ⟨areaIndex (1,4,7),true,(66583/200000)⟩, ⟨areaIndex (1,3,5),true,(43803/100000)⟩,
   ⟨areaIndex (0,4,7),true,(84003/250000)⟩, ⟨areaIndex (0,2,3),false,(627017/1000000)⟩, ⟨areaIndex (3,7,8),true,(52193/500000)⟩,
   ⟨areaIndex (0,7,8),true,(25781/200000)⟩, ⟨areaIndex (2,3,7),true,(144009/1000000)⟩, ⟨areaIndex (1,3,7),true,(63709/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[1, 205, 12],⟨areaIndex (2,7,9),false,(168851/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 55, 214],⟨areaIndex (2,8,9),true,(82677/200000)⟩⟩,
   .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [51, 4] ⟨areaIndex (0,2,5),true,(97843/1000000)⟩, .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [222, 59] ⟨areaIndex (1,4,5),true,(129909/1000000)⟩,
   .support 62 ⟨areaIndex (0,2,9), areaIndex (0,2,7), areaIndex (2,7,9), (1023/1000)⟩ [3, 54] ⟨areaIndex (0,2,9),false,(7473/12500)⟩, .regular ⟨.polynomial 63,[30],⟨areaIndex (1,2,5),true,(93269/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9],⟨areaIndex (3,4,5),false,(266697/500000)⟩⟩, .regular ⟨.polynomial 32,[41],⟨areaIndex (2,4,5),false,(297601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30],⟨areaIndex (2,3,4),false,(850669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[220, 47, 15, 254, 262, 217],⟨areaIndex (1,4,7),false,(270279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[221, 48, 16, 255, 37, 246, 244],⟨areaIndex (1,7,9),true,(179561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[222, 49, 17, 256, 26, 242, 239],⟨areaIndex (2,7,9),true,(47013/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(47013/250000)⟩, ⟨areaIndex (1,7,9),true,(179561/1000000)⟩, ⟨areaIndex (1,4,7),false,(270279/500000)⟩,
   ⟨areaIndex (2,3,4),false,(850669/1000000)⟩, ⟨areaIndex (2,4,5),false,(297601/1000000)⟩, ⟨areaIndex (3,4,5),false,(266697/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93269/1000000)⟩, ⟨areaIndex (0,2,9),false,(7473/12500)⟩, ⟨areaIndex (1,4,5),true,(129909/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(97843/1000000)⟩, ⟨areaIndex (2,8,9),true,(82677/200000)⟩, ⟨areaIndex (2,7,9),false,(168851/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,2, true⟩,[220, 50, 16, 23, 267, 19, 33],⟨areaIndex (0,2,7),false,(430473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[3, 230, 30, 32, 268, 34, 0],⟨areaIndex (0,2,8),false,(368361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[54, 227, 3, 31, 269, 0, 9],⟨areaIndex (0,2,7),false,(211087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,9, true⟩,[55, 228, 4, 32, 42, 57],⟨areaIndex (0,7,9),false,(325443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, true⟩,[7, 54, 17, 26, 30, 227],⟨areaIndex (0,3,7),false,(251827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 55, 18, 27, 14, 49, 261],⟨areaIndex (0,5,7),true,(8081/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[9, 56, 19, 28, 43, 226],⟨areaIndex (1,3,7),false,(60677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 57, 20, 29, 13, 24, 15],⟨areaIndex (1,5,7),true,(23011/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 58, 21, 30, 12, 13],⟨areaIndex (4,5,7),false,(191459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[21, 238, 37, 250, 35, 232, 4],⟨areaIndex (0,3,8),false,(32587/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,9, true⟩,[22, 239, 38, 251, 37, 232, 6],⟨areaIndex (0,8,9),false,(13983/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[23, 240, 39, 252, 57, 61],⟨areaIndex (3,4,8),true,(44913/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(44913/250000)⟩, ⟨areaIndex (0,8,9),false,(13983/25000)⟩, ⟨areaIndex (0,3,8),false,(32587/62500)⟩,
   ⟨areaIndex (4,5,7),false,(191459/500000)⟩, ⟨areaIndex (1,5,7),true,(23011/100000)⟩, ⟨areaIndex (1,3,7),false,(60677/200000)⟩,
   ⟨areaIndex (0,5,7),true,(8081/40000)⟩, ⟨areaIndex (0,3,7),false,(251827/1000000)⟩, ⟨areaIndex (0,7,9),false,(325443/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(211087/500000)⟩, ⟨areaIndex (0,2,8),false,(368361/1000000)⟩, ⟨areaIndex (0,2,7),false,(430473/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[24, 241, 40, 253, 252, 36],⟨areaIndex (4,8,9),true,(168819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[230, 37, 13, 26, 230],⟨areaIndex (2,4,7),false,(47199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[231, 38, 14, 27, 231],⟨areaIndex (4,7,9),false,(31971/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[232, 2, 25, 256, 53, 261],⟨areaIndex (1,4,8),true,(26053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[233, 3, 26, 257, 266, 235],⟨areaIndex (1,8,9),false,(593323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,9, true⟩,[234, 4, 27, 258, 234],⟨areaIndex (2,8,9),false,(568283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,9, true⟩,[0, 243, 18, 46, 45, 7],⟨areaIndex (0,7,9),false,(299691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[1, 244, 19, 47, 269, 2],⟨areaIndex (1,7,9),false,(338659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 245, 20, 48, 66, 8, 255],⟨areaIndex (3,4,7),true,(110701/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[12, 247, 250, 251, 37, 13],⟨areaIndex (1,7,8),true,(68371/500000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 251],⟨areaIndex (0,3,4),true,(176059/250000)⟩⟩, .regular ⟨.polynomial 64,[43, 252],⟨areaIndex (1,3,4),true,(176059/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(176059/250000)⟩, ⟨areaIndex (0,3,4),true,(176059/250000)⟩, ⟨areaIndex (1,7,8),true,(68371/500000)⟩,
   ⟨areaIndex (3,4,7),true,(110701/500000)⟩, ⟨areaIndex (1,7,9),false,(338659/1000000)⟩, ⟨areaIndex (0,7,9),false,(299691/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(568283/1000000)⟩, ⟨areaIndex (1,8,9),false,(593323/1000000)⟩, ⟨areaIndex (1,4,8),true,(26053/250000)⟩,
   ⟨areaIndex (4,7,9),false,(31971/100000)⟩, ⟨areaIndex (2,4,7),false,(47199/100000)⟩, ⟨areaIndex (4,8,9),true,(168819/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[44, 253],⟨areaIndex (2,3,4),true,(176059/250000)⟩⟩, .regular ⟨.polynomial 0,[248, 282, 4],⟨areaIndex (0,4,7),false,(534439/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[283, 20, 260],⟨areaIndex (0,3,5),true,(15521/40000)⟩⟩, .regular ⟨.polynomial 36,[11, 5, 256],⟨areaIndex (1,4,7),true,(166977/500000)⟩⟩,
   .regular ⟨.polynomial 57,[295, 5, 293, 54, 61],⟨areaIndex (0,1,3),true,(94671/500000)⟩⟩, .regular ⟨.polynomial 52,[296, 283, 294, 56, 62],⟨areaIndex (0,1,9),true,(182227/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[297, 270, 65, 280, 37],⟨areaIndex (1,2,4),true,(2137/15625)⟩⟩, .regular ⟨.polynomial 58,[0, 274, 281, 6, 248],⟨areaIndex (1,2,3),true,(94221/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 267, 9, 275, 35],⟨areaIndex (0,3,9),true,(25537/250000)⟩⟩, .regular ⟨.polynomial 9,[298, 8, 10, 2, 253],⟨areaIndex (0,2,4),true,(190931/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 22, 11, 275, 37],⟨areaIndex (0,4,8),true,(117313/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 266, 291, 48, 9],⟨areaIndex (2,4,5),true,(31153/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31153/200000)⟩, ⟨areaIndex (0,4,8),true,(117313/1000000)⟩, ⟨areaIndex (0,2,4),true,(190931/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(25537/250000)⟩, ⟨areaIndex (1,2,3),true,(94221/1000000)⟩, ⟨areaIndex (1,2,4),true,(2137/15625)⟩,
   ⟨areaIndex (0,1,9),true,(182227/1000000)⟩, ⟨areaIndex (0,1,3),true,(94671/500000)⟩, ⟨areaIndex (1,4,7),true,(166977/500000)⟩,
   ⟨areaIndex (0,3,5),true,(15521/40000)⟩, ⟨areaIndex (0,4,7),false,(534439/1000000)⟩, ⟨areaIndex (2,3,4),true,(176059/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[10, 40, 292, 49, 267],⟨areaIndex (0,2,4),false,(14457/31250)⟩⟩, .regular ⟨.polynomial 66,[6, 25, 13, 278, 40],⟨areaIndex (1,4,8),true,(847/8000)⟩⟩,
   .regular ⟨.polynomial 12,[279, 62, 278, 267, 24],⟨areaIndex (4,8,9),true,(42563/250000)⟩⟩, .regular ⟨.polynomial 40,[11, 264, 40, 268, 24],⟨areaIndex (1,7,8),true,(239/1600)⟩⟩,
   .regular ⟨.polynomial 41,[53, 265, 40, 269, 25],⟨areaIndex (2,7,8),true,(148467/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 281, 295, 291, 260],⟨areaIndex (0,2,9),true,(106791/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 9, 282, 13, 292, 19, 261],⟨areaIndex (0,2,3),true,(235789/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 300, 274, 0, 56, 16, 266],⟨areaIndex (2,5,7),true,(48383/200000)⟩⟩,
   .regular ⟨.polynomial 17,[273, 11, 269, 21, 5, 301, 34],⟨areaIndex (4,7,9),true,(174201/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 15, 22, 295, 11, 293, 264],⟨areaIndex (0,2,3),true,(236587/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[303, 286, 279, 12, 13, 59, 49],⟨areaIndex (0,7,9),true,(33863/250000)⟩⟩, .regular ⟨.polynomial 68,[314, 281, 53, 304, 311, 69, 40],⟨areaIndex (0,2,5),true,(101243/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(101243/1000000)⟩, ⟨areaIndex (0,7,9),true,(33863/250000)⟩, ⟨areaIndex (0,2,3),true,(236587/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(174201/1000000)⟩, ⟨areaIndex (2,5,7),true,(48383/200000)⟩, ⟨areaIndex (0,2,3),true,(235789/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(106791/500000)⟩, ⟨areaIndex (2,7,8),true,(148467/1000000)⟩, ⟨areaIndex (1,7,8),true,(239/1600)⟩,
   ⟨areaIndex (4,8,9),true,(42563/250000)⟩, ⟨areaIndex (1,4,8),true,(847/8000)⟩, ⟨areaIndex (0,2,4),false,(14457/31250)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[313, 281, 294, 305, 18, 27, 270],⟨areaIndex (1,3,7),true,(6517/50000)⟩⟩, .regular ⟨.polynomial 54,[15, 282, 289, 306, 7, 28, 271],⟨areaIndex (2,3,7),true,(147233/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 276, 306, 9, 2, 279, 54],⟨areaIndex (0,7,8),true,(137699/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 276, 286, 10, 294, 280, 268],⟨areaIndex (3,7,8),true,(105951/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 1, 281],⟨areaIndex (0,4,7),true,(87003/250000)⟩⟩, .regular ⟨.polynomial 56,[4, 45, 287],⟨areaIndex (1,3,5),true,(9069/20000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 14, 283],⟨areaIndex (1,4,7),true,(1393/4000)⟩⟩, .regular ⟨.polynomial 45,[274, 56, 10],⟨areaIndex (1,4,7),false,(540543/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 57, 11],⟨areaIndex (1,4,9),true,(175503/250000)⟩⟩, .regular ⟨.polynomial 46,[7, 13, 291],⟨areaIndex (2,3,5),true,(120537/250000)⟩⟩,
   .regular ⟨.polynomial 60,[62, 44, 289],⟨areaIndex (2,5,7),false,(490591/1000000)⟩⟩, .regular ⟨.polynomial 47,[300, 18, 288],⟨areaIndex (2,4,7),true,(334467/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(334467/1000000)⟩, ⟨areaIndex (2,5,7),false,(490591/1000000)⟩, ⟨areaIndex (2,3,5),true,(120537/250000)⟩,
   ⟨areaIndex (1,4,9),true,(175503/250000)⟩, ⟨areaIndex (1,4,7),false,(540543/1000000)⟩, ⟨areaIndex (1,4,7),true,(1393/4000)⟩,
   ⟨areaIndex (1,3,5),true,(9069/20000)⟩, ⟨areaIndex (0,4,7),true,(87003/250000)⟩, ⟨areaIndex (3,7,8),true,(105951/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(137699/1000000)⟩, ⟨areaIndex (2,3,7),true,(147233/1000000)⟩, ⟨areaIndex (1,3,7),true,(6517/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[277, 60, 15],⟨areaIndex (2,4,7),false,(467849/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 278, 16],⟨areaIndex (2,7,9),false,(160717/500000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 62, 17],⟨areaIndex (2,4,9),true,(8709/12500)⟩⟩, .regular ⟨.polynomial 30,[22, 63, 288],⟨areaIndex (2,8,9),true,(429519/1000000)⟩⟩,
   .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [33, 68] ⟨areaIndex (1,2,5),true,(4849/50000)⟩, .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [59, 6] ⟨areaIndex (0,2,5),true,(105141/1000000)⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [297, 10] ⟨areaIndex (1,4,5),true,(131579/1000000)⟩, .support 62 ⟨areaIndex (0,2,9), areaIndex (0,2,7), areaIndex (2,7,9), (1023/1000)⟩ [5, 64] ⟨areaIndex (0,2,9),false,(136823/250000)⟩,
   .regular ⟨.polynomial 32,[43],⟨areaIndex (2,4,5),false,(73941/250000)⟩⟩, .regular ⟨.polynomial 32,[33],⟨areaIndex (2,3,4),false,(168847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[293, 49, 17, 327, 335, 290],⟨areaIndex (1,4,7),false,(66937/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[294, 50, 18, 328, 41, 319, 14],⟨areaIndex (1,7,9),true,(182997/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(182997/1000000)⟩, ⟨areaIndex (1,4,7),false,(66937/125000)⟩, ⟨areaIndex (2,3,4),false,(168847/200000)⟩,
   ⟨areaIndex (2,4,5),false,(73941/250000)⟩, ⟨areaIndex (0,2,9),false,(136823/250000)⟩, ⟨areaIndex (1,4,5),true,(131579/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(105141/1000000)⟩, ⟨areaIndex (1,2,5),true,(4849/50000)⟩, ⟨areaIndex (2,8,9),true,(429519/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(8709/12500)⟩, ⟨areaIndex (2,7,9),false,(160717/500000)⟩, ⟨areaIndex (2,4,7),false,(467849/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[295, 51, 19, 329, 30, 315, 9],⟨areaIndex (2,7,9),true,(38119/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[62, 298, 26, 22, 71, 5],⟨areaIndex (0,2,7),false,(2581/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[3, 303, 34, 36, 341, 37, 0],⟨areaIndex (0,2,8),false,(35631/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[58, 300, 3, 35, 342, 0, 7],⟨areaIndex (0,2,7),false,(194013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, true⟩,[6, 55, 16, 26, 30, 299],⟨areaIndex (0,3,7),false,(113947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 56, 17, 27, 11, 50, 333],⟨areaIndex (0,5,7),true,(106533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[8, 57, 18, 28, 46, 298],⟨areaIndex (1,3,7),false,(280759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 58, 19, 29, 14, 25, 12],⟨areaIndex (1,5,7),true,(244239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 59, 20, 30, 10],⟨areaIndex (3,4,7),false,(72507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,2, true⟩,[20, 310, 40, 322, 44, 5],⟨areaIndex (0,2,8),false,(177917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[21, 311, 41, 323, 36, 305, 5],⟨areaIndex (0,3,8),false,(127411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,9, true⟩,[22, 312, 42, 324, 41, 305, 64],⟨areaIndex (0,8,9),false,(547343/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(547343/1000000)⟩, ⟨areaIndex (0,3,8),false,(127411/250000)⟩, ⟨areaIndex (0,2,8),false,(177917/500000)⟩,
   ⟨areaIndex (3,4,7),false,(72507/200000)⟩, ⟨areaIndex (1,5,7),true,(244239/1000000)⟩, ⟨areaIndex (1,3,7),false,(280759/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(106533/500000)⟩, ⟨areaIndex (0,3,7),false,(113947/500000)⟩, ⟨areaIndex (0,2,7),false,(194013/500000)⟩,
   ⟨areaIndex (0,2,8),false,(35631/100000)⟩, ⟨areaIndex (0,2,7),false,(2581/6250)⟩, ⟨areaIndex (2,7,9),true,(38119/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,1,9, true⟩,[23, 313, 43, 325, 334, 303, 64],⟨areaIndex (1,8,9),false,(293797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[24, 314, 44, 326, 302, 23],⟨areaIndex (2,8,9),false,(563979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[25, 315, 45, 327, 61, 65],⟨areaIndex (3,4,8),true,(23/125)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,7, false⟩,[26, 316, 46, 328, 37, 6],⟨areaIndex (3,7,8),false,(189137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[27, 317, 47, 329, 25, 43],⟨areaIndex (4,8,9),true,(173123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[306, 44, 16, 29, 306],⟨areaIndex (2,4,7),false,(232653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[307, 45, 17, 30, 307],⟨areaIndex (4,7,9),false,(3813/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[308, 2, 27, 332, 60, 34],⟨areaIndex (1,4,8),true,(107173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[6, 317, 19, 51, 342, 7],⟨areaIndex (1,7,9),false,(320681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 318, 20, 52, 68, 6, 328],⟨areaIndex (3,4,7),true,(44909/200000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 323],⟨areaIndex (0,3,4),true,(705801/1000000)⟩⟩, .regular ⟨.polynomial 0,[318, 352, 1],⟨areaIndex (0,4,7),false,(16603/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(16603/31250)⟩, ⟨areaIndex (0,3,4),true,(705801/1000000)⟩, ⟨areaIndex (3,4,7),true,(44909/200000)⟩,
   ⟨areaIndex (1,7,9),false,(320681/1000000)⟩, ⟨areaIndex (1,4,8),true,(107173/1000000)⟩, ⟨areaIndex (4,7,9),false,(3813/12500)⟩,
   ⟨areaIndex (2,4,7),false,(232653/500000)⟩, ⟨areaIndex (4,8,9),true,(173123/1000000)⟩, ⟨areaIndex (3,7,8),false,(189137/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23/125)⟩, ⟨areaIndex (2,8,9),false,(563979/1000000)⟩, ⟨areaIndex (1,8,9),false,(293797/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[353, 18, 330],⟨areaIndex (0,3,5),true,(199533/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 57, 326],⟨areaIndex (1,4,7),true,(87387/250000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 26, 53],⟨areaIndex (1,4,9),true,(353373/500000)⟩⟩, .regular ⟨.polynomial 71,[49, 39, 5],⟨areaIndex (2,3,4),true,(141249/200000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 40, 6],⟨areaIndex (2,3,7),false,(285223/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 342, 330],⟨areaIndex (2,7,8),false,(139653/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 29, 57],⟨areaIndex (2,4,9),true,(699263/1000000)⟩⟩, .regular ⟨.polynomial 72,[62, 30, 328],⟨areaIndex (2,8,9),true,(216031/500000)⟩⟩,
   .regular ⟨.polynomial 57,[371, 9, 369, 58, 67],⟨areaIndex (0,1,3),true,(195937/1000000)⟩⟩, .regular ⟨.polynomial 52,[372, 359, 370, 63, 68],⟨areaIndex (0,1,9),true,(188309/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[373, 3, 72, 356, 38],⟨areaIndex (1,2,4),true,(37817/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 350, 357, 7, 324],⟨areaIndex (1,2,3),true,(96071/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(96071/1000000)⟩, ⟨areaIndex (1,2,4),true,(37817/250000)⟩, ⟨areaIndex (0,1,9),true,(188309/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(195937/1000000)⟩, ⟨areaIndex (2,8,9),true,(216031/500000)⟩, ⟨areaIndex (2,4,9),true,(699263/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(139653/500000)⟩, ⟨areaIndex (2,3,7),false,(285223/1000000)⟩, ⟨areaIndex (2,3,4),true,(141249/200000)⟩,
   ⟨areaIndex (1,4,9),true,(353373/500000)⟩, ⟨areaIndex (1,4,7),true,(87387/250000)⟩, ⟨areaIndex (0,3,5),true,(199533/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 73,[62, 341, 365, 351, 7],⟨areaIndex (0,3,9),true,(21493/200000)⟩⟩, .regular ⟨.polynomial 9,[374, 9, 14, 2, 329],⟨areaIndex (0,2,4),true,(50713/250000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 23, 15, 351, 40],⟨areaIndex (0,4,8),true,(121961/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 342, 367, 51, 15],⟨areaIndex (2,4,5),true,(16507/100000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 43, 368, 52, 343],⟨areaIndex (0,2,4),false,(451731/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 24, 14, 354, 330],⟨areaIndex (1,4,8),true,(110727/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 343, 355, 20, 24],⟨areaIndex (3,4,8),true,(37207/200000)⟩⟩, .regular ⟨.polynomial 40,[17, 340, 43, 344, 24],⟨areaIndex (1,7,8),true,(162361/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 341, 43, 345, 25],⟨areaIndex (2,7,8),true,(160079/1000000)⟩⟩, .regular ⟨.polynomial 75,[358, 342, 13, 346, 15],⟨areaIndex (4,8,9),true,(43707/250000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 15, 372, 368, 337],⟨areaIndex (0,2,9),true,(21941/100000)⟩⟩, .regular ⟨.polynomial 59,[12, 10, 16, 14, 369, 24, 338],⟨areaIndex (0,2,3),true,(122389/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(122389/500000)⟩, ⟨areaIndex (0,2,9),true,(21941/100000)⟩, ⟨areaIndex (4,8,9),true,(43707/250000)⟩,
   ⟨areaIndex (2,7,8),true,(160079/1000000)⟩, ⟨areaIndex (1,7,8),true,(162361/1000000)⟩, ⟨areaIndex (3,4,8),true,(37207/200000)⟩,
   ⟨areaIndex (1,4,8),true,(110727/1000000)⟩, ⟨areaIndex (0,2,4),false,(451731/1000000)⟩, ⟨areaIndex (2,4,5),true,(16507/100000)⟩,
   ⟨areaIndex (0,4,8),true,(121961/1000000)⟩, ⟨areaIndex (0,2,4),true,(50713/250000)⟩, ⟨areaIndex (0,3,9),true,(21493/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[8, 377, 351, 0, 60, 23, 343],⟨areaIndex (2,5,7),true,(255783/1000000)⟩⟩, .regular ⟨.polynomial 17,[350, 12, 346, 26, 3, 378, 38],⟨areaIndex (4,7,9),true,(180307/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[379, 19, 355, 12, 13, 62, 52],⟨areaIndex (0,7,9),true,(141951/1000000)⟩⟩, .regular ⟨.polynomial 68,[390, 357, 58, 380, 387, 73, 44],⟨areaIndex (0,2,5),true,(1117/10000)⟩⟩,
   .regular ⟨.polynomial 53,[389, 357, 25, 381, 18, 30, 346],⟨areaIndex (1,3,7),true,(133889/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 358, 22, 382, 6, 31, 347],⟨areaIndex (2,3,7),true,(151299/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 352, 382, 9, 2, 355, 57],⟨areaIndex (0,7,8),true,(74621/500000)⟩⟩, .regular ⟨.polynomial 76,[27, 353, 69, 356, 58, 39, 25],⟨areaIndex (3,4,5),true,(39083/200000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 353, 363, 11, 371, 357, 345],⟨areaIndex (3,7,8),true,(107477/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 2, 358],⟨areaIndex (0,4,7),true,(364203/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 50, 364],⟨areaIndex (1,3,5),true,(58891/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 15, 360],⟨areaIndex (1,4,7),true,(45761/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(45761/125000)⟩, ⟨areaIndex (1,3,5),true,(58891/125000)⟩, ⟨areaIndex (0,4,7),true,(364203/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107477/1000000)⟩, ⟨areaIndex (3,4,5),true,(39083/200000)⟩, ⟨areaIndex (0,7,8),true,(74621/500000)⟩,
   ⟨areaIndex (2,3,7),true,(151299/1000000)⟩, ⟨areaIndex (1,3,7),true,(133889/1000000)⟩, ⟨areaIndex (0,2,5),true,(1117/10000)⟩,
   ⟨areaIndex (0,7,9),true,(141951/1000000)⟩, ⟨areaIndex (4,7,9),true,(180307/1000000)⟩, ⟨areaIndex (2,5,7),true,(255783/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[351, 60, 10],⟨areaIndex (1,4,7),false,(531001/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 61, 11],⟨areaIndex (1,4,9),true,(45587/62500)⟩⟩,
   .regular ⟨.polynomial 77,[8, 74, 40],⟨areaIndex (2,3,4),true,(710311/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 14, 369],⟨areaIndex (2,3,5),true,(250041/500000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 19, 7],⟨areaIndex (2,3,8),true,(83771/200000)⟩⟩, .regular ⟨.polynomial 60,[68, 47, 368],⟨areaIndex (2,5,7),false,(48207/100000)⟩⟩,
   .regular ⟨.polynomial 47,[379, 21, 367],⟨areaIndex (2,4,7),true,(346079/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 356, 17],⟨areaIndex (2,7,9),false,(75929/250000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 67, 18],⟨areaIndex (2,4,9),true,(716981/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 68, 366],⟨areaIndex (2,8,9),true,(221837/500000)⟩⟩,
   .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [35, 73] ⟨areaIndex (1,2,5),true,(53767/500000)⟩, .support 61 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [65, 5] ⟨areaIndex (0,2,5),true,(56331/500000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(56331/500000)⟩, ⟨areaIndex (1,2,5),true,(53767/500000)⟩, ⟨areaIndex (2,8,9),true,(221837/500000)⟩,
   ⟨areaIndex (2,4,9),true,(716981/1000000)⟩, ⟨areaIndex (2,7,9),false,(75929/250000)⟩, ⟨areaIndex (2,4,7),true,(346079/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(48207/100000)⟩, ⟨areaIndex (2,3,8),true,(83771/200000)⟩, ⟨areaIndex (2,3,5),true,(250041/500000)⟩,
   ⟨areaIndex (2,3,4),true,(710311/1000000)⟩, ⟨areaIndex (1,4,9),true,(45587/62500)⟩, ⟨areaIndex (1,4,7),false,(531001/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [375, 11] ⟨areaIndex (1,4,5),true,(134181/1000000)⟩, .support 62 ⟨areaIndex (0,2,9), areaIndex (0,2,7), areaIndex (2,7,9), (1023/1000)⟩ [5, 69] ⟨areaIndex (0,2,9),false,(244657/500000)⟩,
   .regular ⟨.polynomial 51,[18],⟨areaIndex (2,3,5),false,(160917/200000)⟩⟩, .regular ⟨.polynomial 51,[11],⟨areaIndex (3,4,5),false,(249959/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13],⟨areaIndex (2,4,5),false,(289689/1000000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,3,4),false,(83493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[373, 56, 20, 407, 44, 398, 16],⟨areaIndex (1,7,9),true,(5873/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[374, 57, 21, 408, 32, 394, 10],⟨areaIndex (2,7,9),true,(194803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[56, 381, 25, 41, 43, 387, 385],⟨areaIndex (3,8,9),true,(23883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,2, true⟩,[69, 378, 30, 26, 71, 7],⟨areaIndex (0,2,7),false,(371557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,2, true⟩,[21, 383, 38, 40, 421, 41, 0],⟨areaIndex (0,2,8),false,(339609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[374, 33, 4, 23, 48, 372],⟨areaIndex (2,4,7),false,(228899/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(228899/500000)⟩, ⟨areaIndex (0,2,8),false,(339609/1000000)⟩, ⟨areaIndex (0,2,7),false,(371557/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(23883/250000)⟩, ⟨areaIndex (2,7,9),true,(194803/1000000)⟩, ⟨areaIndex (1,7,9),true,(5873/31250)⟩,
   ⟨areaIndex (2,3,4),false,(83493/100000)⟩, ⟨areaIndex (2,4,5),false,(289689/1000000)⟩, ⟨areaIndex (3,4,5),false,(249959/500000)⟩,
   ⟨areaIndex (2,3,5),false,(160917/200000)⟩, ⟨areaIndex (0,2,9),false,(244657/500000)⟩, ⟨areaIndex (1,4,5),true,(134181/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,2, true⟩,[71, 381, 5, 40, 423, 1, 10],⟨areaIndex (0,2,7),false,(349269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 63, 18, 31, 13, 60, 413],⟨areaIndex (0,5,7),true,(3518/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[8, 64, 19, 32, 50, 378],⟨areaIndex (1,3,7),false,(51453/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 65, 20, 33, 16, 28, 14],⟨areaIndex (1,5,7),true,(8221/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 66, 21, 34, 11, 12],⟨areaIndex (4,5,7),false,(352789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[11, 46, 402, 24, 51, 66],⟨areaIndex (0,4,8),true,(24763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,9, true⟩,[6, 391, 45, 403, 412, 381, 69],⟨areaIndex (1,8,9),false,(72151/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[7, 392, 46, 404, 380, 23],⟨areaIndex (2,8,9),false,(554537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[8, 393, 47, 405, 29, 70],⟨areaIndex (3,4,8),true,(23739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[9, 394, 48, 406, 24, 43],⟨areaIndex (4,8,9),true,(4557/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[383, 44, 14, 27, 383],⟨areaIndex (4,7,9),false,(14461/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[384, 1, 25, 408, 60, 33],⟨areaIndex (1,4,8),true,(114933/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(114933/1000000)⟩, ⟨areaIndex (4,7,9),false,(14461/50000)⟩, ⟨areaIndex (4,8,9),true,(4557/25000)⟩,
   ⟨areaIndex (3,4,8),true,(23739/125000)⟩, ⟨areaIndex (2,8,9),false,(554537/1000000)⟩, ⟨areaIndex (1,8,9),false,(72151/125000)⟩,
   ⟨areaIndex (0,4,8),true,(24763/200000)⟩, ⟨areaIndex (4,5,7),false,(352789/1000000)⟩, ⟨areaIndex (1,5,7),true,(8221/31250)⟩,
   ⟨areaIndex (1,3,7),false,(51453/200000)⟩, ⟨areaIndex (0,5,7),true,(3518/15625)⟩, ⟨areaIndex (0,2,7),false,(349269/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[385, 2, 26, 409, 18, 411],⟨areaIndex (2,3,8),false,(54763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[5, 394, 17, 52, 419, 6],⟨areaIndex (1,7,9),false,(149093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,8, false⟩,[6, 395, 18, 53, 6],⟨areaIndex (2,7,8),false,(133367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 396, 19, 54, 36, 6, 406],⟨areaIndex (3,4,7),true,(230571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[8, 397, 20, 55, 31, 6],⟨areaIndex (4,7,9),true,(46069/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[12, 399, 402, 403, 43, 15],⟨areaIndex (0,7,8),true,(77681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[13, 400, 403, 404, 42, 14],⟨areaIndex (1,7,8),true,(33171/200000)⟩⟩, .regular ⟨.polynomial 33,[46, 404],⟨areaIndex (0,3,4),true,(707327/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[399, 433, 4],⟨areaIndex (0,4,7),false,(52527/100000)⟩⟩, .regular ⟨.polynomial 35,[434, 19, 411],⟨areaIndex (0,3,5),true,(25697/62500)⟩⟩,
   .regular ⟨.polynomial 79,[16, 4, 407],⟨areaIndex (0,4,7),true,(372177/1000000)⟩⟩, .regular ⟨.polynomial 80,[0, 56, 6],⟨areaIndex (0,4,9),true,(174601/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(174601/250000)⟩, ⟨areaIndex (0,4,7),true,(372177/1000000)⟩, ⟨areaIndex (0,3,5),true,(25697/62500)⟩,
   ⟨areaIndex (0,4,7),false,(52527/100000)⟩, ⟨areaIndex (0,3,4),true,(707327/1000000)⟩, ⟨areaIndex (1,7,8),true,(33171/200000)⟩,
   ⟨areaIndex (0,7,8),true,(77681/500000)⟩, ⟨areaIndex (4,7,9),true,(46069/250000)⟩, ⟨areaIndex (3,4,7),true,(230571/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(133367/500000)⟩, ⟨areaIndex (1,7,9),false,(149093/500000)⟩, ⟨areaIndex (2,3,8),false,(54763/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 81,[6, 57, 405],⟨areaIndex (0,8,9),true,(390313/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 6, 410],⟨areaIndex (1,4,7),true,(93447/250000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 31, 9],⟨areaIndex (1,4,9),true,(373/500)⟩⟩, .regular ⟨.polynomial 70,[402, 32, 10],⟨areaIndex (1,4,7),false,(522093/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[58, 45, 12],⟨areaIndex (2,3,4),true,(727949/1000000)⟩⟩, .regular ⟨.polynomial 71,[35, 46, 13],⟨areaIndex (2,3,7),false,(6457/25000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 34, 13],⟨areaIndex (2,4,9),true,(362579/500000)⟩⟩, .regular ⟨.polynomial 2,[404, 35, 14],⟨areaIndex (2,4,7),false,(451023/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[71, 36, 413],⟨areaIndex (2,8,9),true,(223941/500000)⟩⟩, .regular ⟨.polynomial 57,[456, 13, 454, 69, 76],⟨areaIndex (0,1,3),true,(202893/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[457, 10, 455, 71, 77],⟨areaIndex (0,1,9),true,(2439/12500)⟩⟩, .regular ⟨.polynomial 5,[458, 4, 81, 441, 45],⟨areaIndex (1,2,4),true,(176379/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(176379/1000000)⟩, ⟨areaIndex (0,1,9),true,(2439/12500)⟩, ⟨areaIndex (0,1,3),true,(202893/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(223941/500000)⟩, ⟨areaIndex (2,4,7),false,(451023/1000000)⟩, ⟨areaIndex (2,4,9),true,(362579/500000)⟩,
   ⟨areaIndex (2,3,7),false,(6457/25000)⟩, ⟨areaIndex (2,3,4),true,(727949/1000000)⟩, ⟨areaIndex (1,4,7),false,(522093/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(373/500)⟩, ⟨areaIndex (1,4,7),true,(93447/250000)⟩, ⟨areaIndex (0,8,9),true,(390313/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[0, 435, 442, 7, 409],⟨areaIndex (1,2,3),true,(20263/200000)⟩⟩, .regular ⟨.polynomial 82,[3, 8, 17, 0, 413],⟨areaIndex (0,2,3),true,(245283/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 427, 451, 437, 8],⟨areaIndex (0,3,9),true,(121807/1000000)⟩⟩, .regular ⟨.polynomial 9,[460, 10, 19, 3, 415],⟨areaIndex (0,2,4),true,(3524/15625)⟩⟩,
   .regular ⟨.polynomial 65,[0, 31, 20, 437, 46],⟨areaIndex (0,4,8),true,(65043/500000)⟩⟩, .regular ⟨.polynomial 10,[20, 48, 453, 58, 428],⟨areaIndex (0,2,4),false,(86007/200000)⟩⟩,
   .regular ⟨.polynomial 83,[6, 429, 53, 59, 14],⟨areaIndex (2,4,5),true,(183199/1000000)⟩⟩, .regular ⟨.polynomial 83,[15, 50, 54, 60, 430],⟨areaIndex (1,2,4),false,(187827/500000)⟩⟩,
   .regular ⟨.polynomial 83,[16, 51, 8, 431, 61],⟨areaIndex (1,4,5),false,(18427/62500)⟩⟩, .regular ⟨.polynomial 39,[9, 35, 18, 442, 418],⟨areaIndex (1,4,8),true,(30577/250000)⟩⟩,
   .regular ⟨.polynomial 84,[3, 431, 443, 433, 14],⟨areaIndex (4,5,8),true,(11913/125000)⟩⟩, .regular ⟨.polynomial 85,[16, 434, 54, 36, 15],⟨areaIndex (4,5,9),true,(131407/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(131407/500000)⟩, ⟨areaIndex (4,5,8),true,(11913/125000)⟩, ⟨areaIndex (1,4,8),true,(30577/250000)⟩,
   ⟨areaIndex (1,4,5),false,(18427/62500)⟩, ⟨areaIndex (1,2,4),false,(187827/500000)⟩, ⟨areaIndex (2,4,5),true,(183199/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(86007/200000)⟩, ⟨areaIndex (0,4,8),true,(65043/500000)⟩, ⟨areaIndex (0,2,4),true,(3524/15625)⟩,
   ⟨areaIndex (0,3,9),true,(121807/1000000)⟩, ⟨areaIndex (0,2,3),true,(245283/1000000)⟩, ⟨areaIndex (1,2,3),true,(20263/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[22, 429, 53, 433, 37],⟨areaIndex (1,7,8),true,(11289/62500)⟩⟩, .regular ⟨.polynomial 41,[66, 430, 53, 434, 38],⟨areaIndex (2,7,8),true,(173923/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[447, 431, 17, 435, 35],⟨areaIndex (4,8,9),true,(23573/125000)⟩⟩, .regular ⟨.polynomial 13,[16, 20, 27, 457, 426],⟨areaIndex (0,2,9),true,(230843/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[458, 443, 25, 451, 425],⟨areaIndex (1,3,9),true,(23499/250000)⟩⟩, .regular ⟨.polynomial 59,[17, 14, 22, 19, 459, 33, 428],⟨areaIndex (0,2,3),true,(262097/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 467, 441, 0, 71, 32, 433],⟨areaIndex (2,5,7),true,(34231/125000)⟩⟩, .regular ⟨.polynomial 87,[433, 64, 467, 454, 7, 1, 26],⟨areaIndex (0,5,9),false,(54143/62500)⟩⟩,
   .regular ⟨.polynomial 88,[441, 455, 437, 27, 5, 86, 43],⟨areaIndex (4,7,9),true,(191517/1000000)⟩⟩, .regular ⟨.polynomial 19,[470, 26, 446, 17, 18, 74, 63],⟨areaIndex (0,7,9),true,(156383/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[481, 448, 71, 471, 478, 88, 55],⟨areaIndex (0,2,5),true,(25437/200000)⟩⟩, .regular ⟨.polynomial 53,[480, 448, 32, 472, 24, 43, 437],⟨areaIndex (1,3,7),true,(14111/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(14111/100000)⟩, ⟨areaIndex (0,2,5),true,(25437/200000)⟩, ⟨areaIndex (0,7,9),true,(156383/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(191517/1000000)⟩, ⟨areaIndex (0,5,9),false,(54143/62500)⟩, ⟨areaIndex (2,5,7),true,(34231/125000)⟩,
   ⟨areaIndex (0,2,3),true,(262097/1000000)⟩, ⟨areaIndex (1,3,9),true,(23499/250000)⟩, ⟨areaIndex (0,2,9),true,(230843/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(23573/125000)⟩, ⟨areaIndex (2,7,8),true,(173923/1000000)⟩, ⟨areaIndex (1,7,8),true,(11289/62500)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 54,[20, 449, 29, 473, 8, 44, 438],⟨areaIndex (2,3,7),true,(160929/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 443, 473, 11, 2, 446, 68],⟨areaIndex (0,7,8),true,(16907/100000)⟩⟩,
   .regular ⟨.polynomial 89,[485, 11, 26, 37, 483, 29, 55],⟨areaIndex (0,2,4),true,(231667/1000000)⟩⟩, .regular ⟨.polynomial 24,[34, 444, 80, 66, 2, 12, 55],⟨areaIndex (3,4,7),true,(23643/100000)⟩⟩,
   .regular ⟨.polynomial 25,[443, 477, 0],⟨areaIndex (0,4,7),false,(519411/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 3, 450],⟨areaIndex (0,4,7),true,(98039/250000)⟩⟩,
   .regular ⟨.polynomial 90,[0, 8, 9],⟨areaIndex (0,4,9),true,(92507/125000)⟩⟩, .regular ⟨.polynomial 56,[7, 63, 457],⟨areaIndex (1,3,5),true,(248591/500000)⟩⟩,
   .regular ⟨.polynomial 91,[23, 443, 20],⟨areaIndex (1,5,9),false,(926323/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 20, 454],⟨areaIndex (1,4,7),true,(98983/250000)⟩⟩,
   .regular ⟨.polynomial 45,[445, 75, 13],⟨areaIndex (1,4,7),false,(128713/250000)⟩⟩, .regular ⟨.polynomial 45,[1, 76, 14],⟨areaIndex (1,4,9),true,(155077/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(155077/200000)⟩, ⟨areaIndex (1,4,7),false,(128713/250000)⟩, ⟨areaIndex (1,4,7),true,(98983/250000)⟩,
   ⟨areaIndex (1,5,9),false,(926323/1000000)⟩, ⟨areaIndex (1,3,5),true,(248591/500000)⟩, ⟨areaIndex (0,4,9),true,(92507/125000)⟩,
   ⟨areaIndex (0,4,7),true,(98039/250000)⟩, ⟨areaIndex (0,4,7),false,(519411/1000000)⟩, ⟨areaIndex (3,4,7),true,(23643/100000)⟩,
   ⟨areaIndex (0,2,4),true,(231667/1000000)⟩, ⟨areaIndex (0,7,8),true,(16907/100000)⟩, ⟨areaIndex (2,3,7),true,(160929/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 77,[11, 89, 8],⟨areaIndex (2,3,4),true,(371719/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 18, 463],⟨areaIndex (2,3,5),true,(527777/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[471, 24, 459],⟨areaIndex (2,4,7),true,(359923/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 448, 18],⟨areaIndex (2,7,9),false,(139331/500000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 80, 19],⟨areaIndex (2,4,9),true,(746243/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 81, 458],⟨areaIndex (2,8,9),true,(230863/500000)⟩⟩,
   .regular ⟨.polynomial 92,[31, 463, 460],⟨areaIndex (4,5,7),true,(35163/125000)⟩⟩, .support 69 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [43, 86] ⟨areaIndex (1,2,5),true,(3951/31250)⟩,
   .support 31 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [1, 9] ⟨areaIndex (1,4,5),true,(13973/100000)⟩, .support 62 ⟨areaIndex (0,2,9), areaIndex (0,2,7), areaIndex (2,7,9), (1023/1000)⟩ [5, 80] ⟨areaIndex (0,2,9),false,(105781/250000)⟩,
   .regular ⟨.polynomial 51,[8],⟨areaIndex (3,4,5),false,(472223/1000000)⟩⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (2,4,5),false,(128281/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(128281/500000)⟩, ⟨areaIndex (3,4,5),false,(472223/1000000)⟩, ⟨areaIndex (0,2,9),false,(105781/250000)⟩,
   ⟨areaIndex (1,4,5),true,(13973/100000)⟩, ⟨areaIndex (1,2,5),true,(3951/31250)⟩, ⟨areaIndex (4,5,7),true,(35163/125000)⟩,
   ⟨areaIndex (2,8,9),true,(230863/500000)⟩, ⟨areaIndex (2,4,9),true,(746243/1000000)⟩, ⟨areaIndex (2,7,9),false,(139331/500000)⟩,
   ⟨areaIndex (2,4,7),true,(359923/1000000)⟩, ⟨areaIndex (2,3,5),true,(527777/1000000)⟩, ⟨areaIndex (2,3,4),true,(371719/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 32,[41],⟨areaIndex (2,3,4),false,(816801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[464, 21, 19, 498, 50, 32, 13],⟨areaIndex (1,7,9),true,(12301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[465, 22, 20, 499, 34, 485, 9],⟨areaIndex (2,7,9),true,(202963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[465, 30, 29, 21, 510, 51, 493],⟨areaIndex (1,2,7),true,(53907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[463, 31, 2, 18, 463],⟨areaIndex (1,4,7),false,(126493/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 25, 14, 28, 512, 55, 510],⟨areaIndex (0,1,7),true,(5757/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 26, 15, 29, 31, 68, 502],⟨areaIndex (0,5,7),true,(15193/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 27, 16, 30, 11, 23, 10],⟨areaIndex (1,5,7),true,(146211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[7, 28, 17, 31, 7],⟨areaIndex (2,4,7),false,(209721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 29, 18, 32, 9, 10],⟨areaIndex (4,5,7),false,(7919/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,9, true⟩,[1, 479, 44, 491, 500, 469, 80],⟨areaIndex (1,8,9),false,(67903/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,2,9, true⟩,[2, 480, 45, 492, 468, 19],⟨areaIndex (2,8,9),false,(523783/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(523783/1000000)⟩, ⟨areaIndex (1,8,9),false,(67903/125000)⟩, ⟨areaIndex (4,5,7),false,(7919/25000)⟩,
   ⟨areaIndex (2,4,7),false,(209721/500000)⟩, ⟨areaIndex (1,5,7),true,(146211/500000)⟩, ⟨areaIndex (0,5,7),true,(15193/62500)⟩,
   ⟨areaIndex (0,1,7),true,(5757/40000)⟩, ⟨areaIndex (1,4,7),false,(126493/250000)⟩, ⟨areaIndex (1,2,7),true,(53907/500000)⟩,
   ⟨areaIndex (2,7,9),true,(202963/1000000)⟩, ⟨areaIndex (1,7,9),true,(12301/62500)⟩, ⟨areaIndex (2,3,4),false,(816801/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[3, 481, 46, 493, 23, 32],⟨areaIndex (3,4,8),true,(217259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[4, 482, 47, 494, 54, 18],⟨areaIndex (4,5,8),true,(102991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,9, true⟩,[5, 483, 48, 495, 21, 41],⟨areaIndex (4,8,9),true,(207923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[472, 0, 21, 496, 36, 32],⟨areaIndex (0,4,8),true,(140939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[473, 1, 22, 497, 64, 28],⟨areaIndex (1,4,8),true,(131049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 482, 14, 51, 28, 4, 492],⟨areaIndex (3,4,7),true,(256637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, true⟩,[6, 483, 15, 52, 25, 3],⟨areaIndex (4,7,9),true,(213067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[9, 485, 488, 5, 515, 38],⟨areaIndex (0,4,8),false,(187111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[10, 486, 489, 6, 38, 13],⟨areaIndex (0,7,8),true,(93253/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[11, 487, 490, 7, 24, 16],⟨areaIndex (1,4,8),false,(41961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[12, 488, 491, 8, 36, 14],⟨areaIndex (1,7,8),true,(202099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[13, 489, 492, 9, 32, 52],⟨areaIndex (2,7,8),true,(186073/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(186073/1000000)⟩, ⟨areaIndex (1,7,8),true,(202099/1000000)⟩, ⟨areaIndex (1,4,8),false,(41961/250000)⟩,
   ⟨areaIndex (0,7,8),true,(93253/500000)⟩, ⟨areaIndex (0,4,8),false,(187111/1000000)⟩, ⟨areaIndex (4,7,9),true,(213067/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(256637/1000000)⟩, ⟨areaIndex (1,4,8),true,(131049/1000000)⟩, ⟨areaIndex (0,4,8),true,(140939/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(207923/1000000)⟩, ⟨areaIndex (4,5,8),true,(102991/1000000)⟩, ⟨areaIndex (3,4,8),true,(217259/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[487, 521, 6],⟨areaIndex (0,4,7),false,(124801/250000)⟩⟩, .regular ⟨.polynomial 79,[9, 4, 494],⟨areaIndex (0,4,7),true,(84089/200000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 52, 7],⟨areaIndex (0,4,9),true,(157979/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 4, 496],⟨areaIndex (1,4,7),true,(106537/250000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 26, 9],⟨areaIndex (1,4,9),true,(836031/1000000)⟩⟩, .regular ⟨.polynomial 70,[488, 27, 10],⟨areaIndex (1,4,7),false,(242211/500000)⟩⟩,
   .regular ⟨.polynomial 93,[19, 7, 495],⟨areaIndex (1,7,9),false,(397/1600)⟩⟩, .regular ⟨.polynomial 71,[30, 40, 13],⟨areaIndex (2,3,7),false,(200241/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[513, 8, 501],⟨areaIndex (2,4,7),true,(372073/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 30, 14],⟨areaIndex (2,4,9),true,(788103/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[20, 503, 500],⟨areaIndex (4,5,7),true,(288991/1000000)⟩⟩, .regular ⟨.polynomial 52,[542, 8, 540, 67, 77],⟨areaIndex (0,1,9),true,(5689/25000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(5689/25000)⟩, ⟨areaIndex (4,5,7),true,(288991/1000000)⟩, ⟨areaIndex (2,4,9),true,(788103/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(372073/1000000)⟩, ⟨areaIndex (2,3,7),false,(200241/1000000)⟩, ⟨areaIndex (1,7,9),false,(397/1600)⟩,
   ⟨areaIndex (1,4,7),false,(242211/500000)⟩, ⟨areaIndex (1,4,9),true,(836031/1000000)⟩, ⟨areaIndex (1,4,7),true,(106537/250000)⟩,
   ⟨areaIndex (0,4,9),true,(157979/200000)⟩, ⟨areaIndex (0,4,7),true,(84089/200000)⟩, ⟨areaIndex (0,4,7),false,(124801/250000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 95,[540, 9, 0, 532, 64],⟨areaIndex (0,1,4),true,(27307/250000)⟩⟩, .regular ⟨.polynomial 4,[544, 8, 0, 527, 77],⟨areaIndex (0,1,9),true,(7313/31250)⟩⟩,
   .regular ⟨.polynomial 96,[542, 9, 0, 41, 53],⟨areaIndex (0,1,4),true,(59617/500000)⟩⟩, .regular ⟨.polynomial 5,[546, 5, 60, 529, 41],⟨areaIndex (1,2,4),true,(224139/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[1, 6, 13, 0, 499],⟨areaIndex (0,2,4),true,(60609/200000)⟩⟩, .regular ⟨.polynomial 98,[2, 6, 537, 13, 16],⟨areaIndex (1,4,5),true,(74207/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 7, 538, 9, 42],⟨areaIndex (0,4,7),true,(23811/50000)⟩⟩, .regular ⟨.polynomial 99,[2, 512, 0, 524, 23],⟨areaIndex (2,4,7),true,(193659/500000)⟩⟩,
   .regular ⟨.polynomial 83,[4, 9, 2, 0, 44],⟨areaIndex (1,4,7),true,(238261/500000)⟩⟩, .regular ⟨.polynomial 100,[5, 514, 0, 526, 23],⟨areaIndex (2,4,7),true,(194113/500000)⟩⟩,
   .regular ⟨.polynomial 101,[40, 0, 3, 42, 16],⟨areaIndex (0,2,7),true,(221333/1000000)⟩⟩, .regular ⟨.polynomial 102,[22, 16, 41, 28, 2],⟨areaIndex (0,7,9),false,(195583/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(195583/1000000)⟩, ⟨areaIndex (0,2,7),true,(221333/1000000)⟩, ⟨areaIndex (2,4,7),true,(194113/500000)⟩,
   ⟨areaIndex (1,4,7),true,(238261/500000)⟩, ⟨areaIndex (2,4,7),true,(193659/500000)⟩, ⟨areaIndex (0,4,7),true,(23811/50000)⟩,
   ⟨areaIndex (1,4,5),true,(74207/500000)⟩, ⟨areaIndex (0,2,4),true,(60609/200000)⟩, ⟨areaIndex (1,2,4),true,(224139/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(59617/500000)⟩, ⟨areaIndex (0,1,9),true,(7313/31250)⟩, ⟨areaIndex (0,1,4),true,(27307/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 103,[1, 521, 545, 45, 16],⟨areaIndex (0,7,9),true,(9853/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(9853/50000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,7,9)) (low := (9853/50000))
    (high := (195583/1000000)) hb43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmmStage0
