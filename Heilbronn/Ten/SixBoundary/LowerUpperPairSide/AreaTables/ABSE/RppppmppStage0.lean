module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(907/1000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(298121/500000)), ((8011/62500),(10958/15625)), ((89479/250000),(393839/500000)), ((71373/250000),(146819/200000)), ((180841/250000),(1)), ((127601/1000000),(105227/200000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(147030327797/200000000000)⟩, ⟨areaIndex (2,4,5),false,(440339/500000)⟩, ⟨areaIndex (1,4,7),false,(10030238393/15625000000)⟩,
   ⟨areaIndex (1,4,5),false,(440339/500000)⟩, ⟨areaIndex (1,3,7),false,(85610645077/125000000000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(3328036709/5000000000)⟩, ⟨areaIndex (0,2,4),false,(440339/500000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(166965141407/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59661/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(146368353/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(14538842163/50000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (147030327797/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) true false
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (10030238393/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (85610645077/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (3328036709/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (166965141407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (146368353/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (14538842163/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 2 1 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 0 2 3 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 2 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 9 0 1 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 7 0 1 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 2 3

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 1 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,1,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,3,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,7,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,4,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨1,0,3,4,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 9 2 3 5 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 9 2 3 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 4 3 5 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 1 3 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 5 7 0 1 2 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,1,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,1,3) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,2,3) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,1,3,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,2,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,2,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 7 0 1 2 3

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,1,4,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 37, 48, 43, 6],⟨areaIndex (0,3,7),true,(135949/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 38, 49, 42, 7],⟨areaIndex (0,4,7),true,(27519/200000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 28, 53, 36, 8],⟨areaIndex (1,2,3),true,(109961/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 26, 53, 37, 9],⟨areaIndex (1,2,4),true,(109961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 30, 50, 32, 12],⟨areaIndex (2,4,9),true,(108789/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 36, 3, 37, 14],⟨areaIndex (4,5,7),true,(29093/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 62, 28, 60, 30, 59, 7],⟨areaIndex (0,1,7),true,(11811/100000)⟩⟩, .regular ⟨.polynomial 7,[40, 54, 24, 63, 37, 58, 14],⟨areaIndex (1,3,8),true,(129477/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 62, 51, 4, 54, 41, 16],⟨areaIndex (1,4,9),true,(30259/200000)⟩⟩, .regular ⟨.polynomial 9,[58, 40, 31, 63, 49, 5, 12],⟨areaIndex (0,2,7),true,(114361/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 40, 25, 64, 48, 43, 12],⟨areaIndex (0,3,8),true,(141443/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 2, 48, 43, 50, 42, 20],⟨areaIndex (5,7,9),true,(125247/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(125247/1000000)⟩, ⟨areaIndex (0,3,8),true,(141443/1000000)⟩, ⟨areaIndex (0,2,7),true,(114361/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(30259/200000)⟩, ⟨areaIndex (1,3,8),true,(129477/1000000)⟩, ⟨areaIndex (0,1,7),true,(11811/100000)⟩,
   ⟨areaIndex (4,5,7),true,(29093/200000)⟩, ⟨areaIndex (2,4,9),true,(108789/1000000)⟩, ⟨areaIndex (1,2,4),true,(109961/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(109961/1000000)⟩, ⟨areaIndex (0,4,7),true,(27519/200000)⟩, ⟨areaIndex (0,3,7),true,(135949/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 61, 49, 39, 55, 34, 12],⟨areaIndex (0,3,7),true,(158383/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 62, 50, 38, 54, 35, 13],⟨areaIndex (0,4,7),true,(159873/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 35, 27, 49, 5, 36, 15],⟨areaIndex (1,7,9),true,(66913/500000)⟩⟩, .regular ⟨.polynomial 15,[46, 61, 1, 49, 8, 10, 24],⟨areaIndex (2,7,9),true,(126443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 31, 46, 3, 68, 34, 20],⟨areaIndex (0,4,8),true,(153629/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 34, 14, 0, 68, 47, 27],⟨areaIndex (2,4,8),true,(12789/125000)⟩⟩,
   .regular ⟨.polynomial 18,[51, 56, 63, 47, 72, 33, 28],⟨areaIndex (4,7,8),true,(99401/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 57, 61, 48, 72, 0, 28],⟨areaIndex (5,7,8),true,(19749/200000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 13, 7],⟨areaIndex (1,3,7),false,(301993/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 59, 50],⟨areaIndex (0,1,8),true,(30411/100000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 59, 7],⟨areaIndex (0,1,9),true,(43117/125000)⟩⟩, .regular ⟨.polynomial 23,[13, 61, 43],⟨areaIndex (0,2,8),true,(300361/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(300361/1000000)⟩, ⟨areaIndex (0,1,9),true,(43117/125000)⟩, ⟨areaIndex (0,1,8),true,(30411/100000)⟩,
   ⟨areaIndex (1,3,7),false,(301993/500000)⟩, ⟨areaIndex (5,7,8),true,(19749/200000)⟩, ⟨areaIndex (4,7,8),true,(99401/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(12789/125000)⟩, ⟨areaIndex (0,4,8),true,(153629/1000000)⟩, ⟨areaIndex (2,7,9),true,(126443/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(66913/500000)⟩, ⟨areaIndex (0,4,7),true,(159873/1000000)⟩, ⟨areaIndex (0,3,7),true,(158383/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 61, 8],⟨areaIndex (0,2,9),true,(83451/250000)⟩⟩, .regular ⟨.polynomial 25,[17, 54, 40],⟨areaIndex (1,3,7),true,(315477/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 55, 7],⟨areaIndex (1,4,7),true,(285401/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 47, 8],⟨areaIndex (2,4,7),true,(294713/1000000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [42, 7] ⟨areaIndex (1,3,9),true,(28569/250000)⟩, .regular ⟨.polynomial 29,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[40, 4, 17, 23, 5, 64, 56],⟨areaIndex (2,7,9),true,(2241/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[41, 23, 20, 9, 73, 63, 50],⟨areaIndex (4,5,8),true,(94773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,9, false⟩,[41, 5, 18, 25, 9, 23],⟨areaIndex (1,7,9),true,(139327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, false⟩,[42, 63, 16, 11, 88, 66],⟨areaIndex (1,3,8),true,(13063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[43, 64, 17, 12, 85, 31, 62],⟨areaIndex (2,3,8),true,(178433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[43, 0, 24, 11, 43],⟨areaIndex (0,2,8),false,(579409/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(579409/1000000)⟩, ⟨areaIndex (2,3,8),true,(178433/1000000)⟩, ⟨areaIndex (1,3,8),true,(13063/100000)⟩,
   ⟨areaIndex (1,7,9),true,(139327/1000000)⟩, ⟨areaIndex (4,5,8),true,(94773/500000)⟩, ⟨areaIndex (2,7,9),true,(2241/12500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(28569/250000)⟩, ⟨areaIndex (2,4,7),true,(294713/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(285401/1000000)⟩, ⟨areaIndex (1,3,7),true,(315477/1000000)⟩, ⟨areaIndex (0,2,9),true,(83451/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[0, 56, 74, 26, 78, 61, 4],⟨areaIndex (4,5,7),true,(208521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[43, 6, 74, 27, 47, 34, 8],⟨areaIndex (1,3,7),false,(571179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,4, true⟩,[44, 7, 75, 28, 47, 34, 29],⟨areaIndex (1,4,7),false,(533389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,3, true⟩,[45, 8, 76, 29, 47, 65],⟨areaIndex (2,3,7),false,(301573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[2, 55, 69, 6, 94, 85, 26],⟨areaIndex (0,4,8),true,(52711/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,3,9, true⟩,[2, 22, 70, 71, 12, 57, 55],⟨areaIndex (3,8,9),true,(25879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[2, 57, 62, 7, 93, 29],⟨areaIndex (0,3,8),true,(19233/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 58, 63, 8, 68, 62, 6],⟨areaIndex (4,5,8),true,(54961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[45, 7, 66, 16, 100, 98, 97],⟨areaIndex (0,1,7),true,(31293/200000)⟩⟩, .regular ⟨.polynomial 30,[83, 26],⟨areaIndex (0,1,4),true,(699251/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[84, 27],⟨areaIndex (0,2,4),true,(699251/1000000)⟩⟩, .regular ⟨.polynomial 32,[62, 27],⟨areaIndex (1,3,5),true,(139719/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(139719/200000)⟩, ⟨areaIndex (0,2,4),true,(699251/1000000)⟩, ⟨areaIndex (0,1,4),true,(699251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31293/200000)⟩, ⟨areaIndex (4,5,8),true,(54961/250000)⟩, ⟨areaIndex (0,3,8),true,(19233/125000)⟩,
   ⟨areaIndex (3,8,9),true,(25879/200000)⟩, ⟨areaIndex (0,4,8),true,(52711/250000)⟩, ⟨areaIndex (2,3,7),false,(301573/500000)⟩,
   ⟨areaIndex (1,4,7),false,(533389/1000000)⟩, ⟨areaIndex (1,3,7),false,(571179/1000000)⟩, ⟨areaIndex (4,5,7),true,(208521/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[29, 28],⟨areaIndex (1,4,5),true,(176249/250000)⟩⟩, .regular ⟨.polynomial 34,[64, 29],⟨areaIndex (2,3,5),true,(139719/200000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 30],⟨areaIndex (2,4,5),true,(176249/250000)⟩⟩, .regular ⟨.polynomial 36,[61, 6, 25],⟨areaIndex (0,3,7),false,(408537/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[61, 7, 25],⟨areaIndex (0,4,7),false,(1228/3125)⟩⟩, .regular ⟨.polynomial 37,[62, 8, 39],⟨areaIndex (1,4,7),false,(64811/125000)⟩⟩,
   .regular ⟨.polynomial 38,[63, 13, 84],⟨areaIndex (0,1,8),false,(265491/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 93, 84],⟨areaIndex (0,1,8),true,(68493/200000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 93, 23],⟨areaIndex (0,1,9),true,(48599/125000)⟩⟩, .regular ⟨.polynomial 41,[47, 94, 26],⟨areaIndex (0,2,9),true,(386641/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 94, 16],⟨areaIndex (0,3,9),true,(376259/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 95, 71],⟨areaIndex (0,4,9),true,(99211/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(99211/250000)⟩, ⟨areaIndex (0,3,9),true,(376259/1000000)⟩, ⟨areaIndex (0,2,9),true,(386641/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(48599/125000)⟩, ⟨areaIndex (0,1,8),true,(68493/200000)⟩, ⟨areaIndex (0,1,8),false,(265491/500000)⟩,
   ⟨areaIndex (1,4,7),false,(64811/125000)⟩, ⟨areaIndex (0,4,7),false,(1228/3125)⟩, ⟨areaIndex (0,3,7),false,(408537/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(176249/250000)⟩, ⟨areaIndex (2,3,5),true,(139719/200000)⟩, ⟨areaIndex (1,4,5),true,(176249/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[26, 89, 75],⟨areaIndex (1,3,7),true,(31663/100000)⟩⟩, .regular ⟨.polynomial 45,[26, 81, 76],⟨areaIndex (2,3,7),true,(364433/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[84, 31, 50],⟨areaIndex (2,5,9),true,(397527/1000000)⟩⟩, .regular ⟨.polynomial 47,[78, 21, 74],⟨areaIndex (3,7,9),true,(63079/200000)⟩⟩,
   .regular ⟨.polynomial 48,[119, 102, 19, 21, 9],⟨areaIndex (0,3,7),true,(166891/1000000)⟩⟩, .regular ⟨.polynomial 49,[19, 103, 20, 24, 10],⟨areaIndex (0,4,7),true,(184601/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[108, 103, 6, 106, 13],⟨areaIndex (0,5,9),true,(115929/1000000)⟩⟩, .regular ⟨.polynomial 51,[122, 97, 11, 100, 76],⟨areaIndex (1,3,8),true,(27471/200000)⟩⟩,
   .regular ⟨.polynomial 3,[124, 63, 21, 102, 74],⟨areaIndex (1,2,4),true,(1129/10000)⟩⟩, .regular ⟨.polynomial 52,[97, 6, 95, 18, 39],⟨areaIndex (2,4,9),true,(15573/125000)⟩⟩,
   .regular ⟨.polynomial 53,[125, 96, 11, 67, 78],⟨areaIndex (1,3,9),true,(117777/1000000)⟩⟩, .regular ⟨.polynomial 54,[26, 86, 109, 10, 19],⟨areaIndex (1,7,8),true,(6731/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6731/62500)⟩, ⟨areaIndex (1,3,9),true,(117777/1000000)⟩, ⟨areaIndex (2,4,9),true,(15573/125000)⟩,
   ⟨areaIndex (1,2,4),true,(1129/10000)⟩, ⟨areaIndex (1,3,8),true,(27471/200000)⟩, ⟨areaIndex (0,5,9),true,(115929/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(184601/1000000)⟩, ⟨areaIndex (0,3,7),true,(166891/1000000)⟩, ⟨areaIndex (3,7,9),true,(63079/200000)⟩,
   ⟨areaIndex (2,5,9),true,(397527/1000000)⟩, ⟨areaIndex (2,3,7),true,(364433/1000000)⟩, ⟨areaIndex (1,3,7),true,(31663/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 55,[27, 8, 109, 11, 20],⟨areaIndex (1,7,9),true,(19287/100000)⟩⟩, .regular ⟨.polynomial 56,[23, 110, 95, 14, 11, 6, 79],⟨areaIndex (3,5,7),true,(106827/500000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 110, 89, 16, 39, 111, 79],⟨areaIndex (2,7,8),true,(110911/1000000)⟩⟩, .regular ⟨.polynomial 8,[101, 29, 16, 6, 17, 108, 83],⟨areaIndex (1,4,9),true,(2281/12500)⟩⟩,
   .regular ⟨.polynomial 9,[125, 49, 98, 30, 116, 7, 79],⟨areaIndex (0,2,7),true,(115901/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 107, 92, 31, 115, 110, 23],⟨areaIndex (0,3,8),true,(181611/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 2, 115, 29, 11, 51, 87],⟨areaIndex (5,7,9),true,(138497/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 109, 59, 112, 94, 30, 25],⟨areaIndex (3,5,8),true,(192651/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 129, 117, 30, 21, 102, 80],⟨areaIndex (0,3,7),true,(2748/15625)⟩⟩, .regular ⟨.polynomial 17,[137, 98, 78, 40, 132, 111, 91],⟨areaIndex (2,4,8),true,(54729/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 41, 23, 112, 25, 99, 92],⟨areaIndex (4,8,9),true,(109011/1000000)⟩⟩, .regular ⟨.polynomial 18,[116, 121, 128, 11, 37, 98, 93],⟨areaIndex (4,7,8),true,(101637/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101637/1000000)⟩, ⟨areaIndex (4,8,9),true,(109011/1000000)⟩, ⟨areaIndex (2,4,8),true,(54729/500000)⟩,
   ⟨areaIndex (0,3,7),true,(2748/15625)⟩, ⟨areaIndex (3,5,8),true,(192651/1000000)⟩, ⟨areaIndex (5,7,9),true,(138497/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(181611/1000000)⟩, ⟨areaIndex (0,2,7),true,(115901/1000000)⟩, ⟨areaIndex (1,4,9),true,(2281/12500)⟩,
   ⟨areaIndex (2,7,8),true,(110911/1000000)⟩, ⟨areaIndex (3,5,7),true,(106827/500000)⟩, ⟨areaIndex (1,7,9),true,(19287/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[35, 122, 126, 12, 137, 0, 93],⟨areaIndex (5,7,8),true,(3183/31250)⟩⟩, .regular ⟨.polynomial 20,[95, 40, 4],⟨areaIndex (1,3,7),false,(274071/500000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 124, 14],⟨areaIndex (0,1,8),true,(357161/1000000)⟩⟩, .regular ⟨.polynomial 22,[42, 124, 14],⟨areaIndex (0,1,9),true,(88467/200000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 126, 13],⟨areaIndex (0,2,8),true,(79953/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 126, 58],⟨areaIndex (0,2,9),true,(388181/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 18, 105],⟨areaIndex (1,3,7),true,(338051/1000000)⟩⟩, .regular ⟨.polynomial 26,[121, 19, 7],⟨areaIndex (1,4,7),true,(302333/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[57, 17, 107],⟨areaIndex (2,3,7),true,(47793/125000)⟩⟩, .regular ⟨.polynomial 27,[11, 18, 9],⟨areaIndex (2,4,7),true,(161003/500000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [30, 8] ⟨areaIndex (1,3,9),true,(183/1250)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, true⟩,[105, 4, 14, 50, 104, 128],⟨areaIndex (1,4,7),false,(49371/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(49371/100000)⟩, ⟨areaIndex (1,3,9),true,(183/1250)⟩, ⟨areaIndex (2,4,7),true,(161003/500000)⟩,
   ⟨areaIndex (2,3,7),true,(47793/125000)⟩, ⟨areaIndex (1,4,7),true,(302333/1000000)⟩, ⟨areaIndex (1,3,7),true,(338051/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(388181/1000000)⟩, ⟨areaIndex (0,2,8),true,(79953/250000)⟩, ⟨areaIndex (0,1,9),true,(88467/200000)⟩,
   ⟨areaIndex (0,1,8),true,(357161/1000000)⟩, ⟨areaIndex (1,3,7),false,(274071/500000)⟩, ⟨areaIndex (5,7,8),true,(3183/31250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,9, false⟩,[106, 5, 15, 51, 8, 1],⟨areaIndex (1,7,9),true,(97923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[107, 6, 16, 52, 7, 131, 123],⟨areaIndex (2,7,9),true,(206331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[107, 6, 32, 53, 108, 143],⟨areaIndex (0,3,7),false,(75543/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, false⟩,[108, 129, 58, 12, 109, 144],⟨areaIndex (0,3,8),false,(90653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, false⟩,[109, 130, 59, 13, 155, 133],⟨areaIndex (1,3,8),true,(34983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[110, 131, 60, 14, 152, 98, 129],⟨areaIndex (2,3,8),true,(44757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[47, 30, 140, 57, 146, 54, 22],⟨areaIndex (3,5,7),true,(14277/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[48, 31, 141, 58, 145, 54, 59],⟨areaIndex (4,5,7),true,(118783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[18, 119, 32, 3, 58, 149, 38],⟨areaIndex (0,4,8),true,(699/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,3,9, true⟩,[9, 21, 33, 135, 10, 121, 41],⟨areaIndex (3,8,9),true,(29177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[76, 3, 128, 13, 76],⟨areaIndex (2,3,7),false,(18299/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[77, 4, 129, 14, 77],⟨areaIndex (3,5,7),false,(53957/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(53957/125000)⟩, ⟨areaIndex (2,3,7),false,(18299/31250)⟩, ⟨areaIndex (3,8,9),true,(29177/200000)⟩,
   ⟨areaIndex (0,4,8),true,(699/3125)⟩, ⟨areaIndex (4,5,7),true,(118783/500000)⟩, ⟨areaIndex (3,5,7),true,(14277/62500)⟩,
   ⟨areaIndex (2,3,8),true,(44757/250000)⟩, ⟨areaIndex (1,3,8),true,(34983/250000)⟩, ⟨areaIndex (0,3,8),false,(90653/250000)⟩,
   ⟨areaIndex (0,3,7),false,(75543/200000)⟩, ⟨areaIndex (2,7,9),true,(206331/1000000)⟩, ⟨areaIndex (1,7,9),true,(97923/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[1, 123, 33, 6, 57, 127, 4],⟨areaIndex (4,5,8),true,(58599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[110, 5, 131, 15, 165, 63, 162],⟨areaIndex (0,1,7),true,(7851/50000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 26],⟨areaIndex (0,1,4),true,(701487/1000000)⟩⟩, .regular ⟨.polynomial 31,[149, 27],⟨areaIndex (0,2,4),true,(701487/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[127, 27],⟨areaIndex (1,3,5),true,(350853/500000)⟩⟩, .regular ⟨.polynomial 33,[29, 28],⟨areaIndex (1,4,5),true,(710343/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 29],⟨areaIndex (2,4,5),true,(710343/1000000)⟩⟩, .regular ⟨.polynomial 37,[124, 5, 23],⟨areaIndex (0,4,7),false,(375473/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[125, 6, 50],⟨areaIndex (1,4,7),false,(98641/200000)⟩⟩, .regular ⟨.polynomial 38,[126, 12, 147],⟨areaIndex (0,1,8),false,(259073/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 156, 46],⟨areaIndex (0,1,8),true,(89429/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 156, 22],⟨areaIndex (0,1,9),true,(222933/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(222933/500000)⟩, ⟨areaIndex (0,1,8),true,(89429/250000)⟩, ⟨areaIndex (0,1,8),false,(259073/500000)⟩,
   ⟨areaIndex (1,4,7),false,(98641/200000)⟩, ⟨areaIndex (0,4,7),false,(375473/1000000)⟩, ⟨areaIndex (2,4,5),true,(710343/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(710343/1000000)⟩, ⟨areaIndex (1,3,5),true,(350853/500000)⟩, ⟨areaIndex (0,2,4),true,(701487/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(701487/1000000)⟩, ⟨areaIndex (0,1,7),true,(7851/50000)⟩, ⟨areaIndex (4,5,8),true,(58599/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[43, 157, 22],⟨areaIndex (0,2,9),true,(6488/15625)⟩⟩, .regular ⟨.polynomial 42,[43, 157, 15],⟨areaIndex (0,3,9),true,(26281/62500)⟩⟩,
   .regular ⟨.polynomial 43,[17, 158, 39],⟨areaIndex (0,4,9),true,(425691/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 51, 138],⟨areaIndex (1,3,7),true,(85157/250000)⟩⟩,
   .regular ⟨.polynomial 61,[31, 146, 21],⟨areaIndex (2,3,5),true,(21993/31250)⟩⟩, .regular ⟨.polynomial 45,[23, 50, 140],⟨areaIndex (2,3,7),true,(382939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[148, 28, 47],⟨areaIndex (2,5,9),true,(109457/250000)⟩⟩, .regular ⟨.polynomial 47,[142, 21, 138],⟨areaIndex (3,7,9),true,(66377/200000)⟩⟩,
   .regular ⟨.polynomial 48,[183, 166, 18, 50, 10],⟨areaIndex (0,3,7),true,(179599/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 167, 19, 24, 11],⟨areaIndex (0,4,7),true,(193691/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[172, 167, 7, 170, 14],⟨areaIndex (0,5,9),true,(128473/1000000)⟩⟩, .regular ⟨.polynomial 51,[186, 161, 12, 164, 140],⟨areaIndex (1,3,8),true,(140029/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(140029/1000000)⟩, ⟨areaIndex (0,5,9),true,(128473/1000000)⟩, ⟨areaIndex (0,4,7),true,(193691/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(179599/1000000)⟩, ⟨areaIndex (3,7,9),true,(66377/200000)⟩, ⟨areaIndex (2,5,9),true,(109457/250000)⟩,
   ⟨areaIndex (2,3,7),true,(382939/1000000)⟩, ⟨areaIndex (2,3,5),true,(21993/31250)⟩, ⟨areaIndex (1,3,7),true,(85157/250000)⟩,
   ⟨areaIndex (0,4,9),true,(425691/1000000)⟩, ⟨areaIndex (0,3,9),true,(26281/62500)⟩, ⟨areaIndex (0,2,9),true,(6488/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[188, 62, 20, 166, 138],⟨areaIndex (1,2,4),true,(5771/50000)⟩⟩, .regular ⟨.polynomial 52,[161, 6, 159, 18, 103],⟨areaIndex (2,4,9),true,(65217/500000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 6, 171, 10, 35],⟨areaIndex (1,7,9),true,(55459/250000)⟩⟩, .regular ⟨.polynomial 62,[6, 157, 175, 9, 27],⟨areaIndex (0,2,7),true,(60599/500000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 151, 174, 4, 36],⟨areaIndex (1,7,8),true,(127657/1000000)⟩⟩, .regular ⟨.polynomial 64,[48, 152, 175, 35, 37],⟨areaIndex (2,7,8),true,(63969/500000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 175, 160, 16, 12, 7, 144],⟨areaIndex (3,5,7),true,(115499/500000)⟩⟩, .regular ⟨.polynomial 8,[165, 28, 17, 6, 18, 172, 147],⟨areaIndex (1,4,9),true,(194097/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 170, 155, 29, 178, 173, 23],⟨areaIndex (0,3,8),true,(193739/1000000)⟩⟩, .regular ⟨.polynomial 11,[181, 1, 178, 27, 10, 49, 150],⟨areaIndex (5,7,9),true,(147281/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 172, 57, 175, 157, 28, 25],⟨areaIndex (3,5,8),true,(207729/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 192, 180, 18, 21, 165, 143],⟨areaIndex (0,3,7),true,(18421/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(18421/100000)⟩, ⟨areaIndex (3,5,8),true,(207729/1000000)⟩, ⟨areaIndex (5,7,9),true,(147281/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(193739/1000000)⟩, ⟨areaIndex (1,4,9),true,(194097/1000000)⟩, ⟨areaIndex (3,5,7),true,(115499/500000)⟩,
   ⟨areaIndex (2,7,8),true,(63969/500000)⟩, ⟨areaIndex (1,7,8),true,(127657/1000000)⟩, ⟨areaIndex (0,2,7),true,(60599/500000)⟩,
   ⟨areaIndex (1,7,9),true,(55459/250000)⟩, ⟨areaIndex (2,4,9),true,(65217/500000)⟩, ⟨areaIndex (1,2,4),true,(5771/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[200, 161, 141, 39, 195, 174, 154],⟨areaIndex (2,4,8),true,(111061/1000000)⟩⟩, .regular ⟨.polynomial 59,[50, 40, 23, 175, 25, 162, 155],⟨areaIndex (4,8,9),true,(128701/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[202, 42, 13, 186, 35, 168, 153],⟨areaIndex (1,5,7),true,(13919/125000)⟩⟩, .regular ⟨.polynomial 18,[180, 185, 192, 10, 36, 162, 157],⟨areaIndex (4,7,8),true,(26039/250000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 186, 190, 11, 201, 0, 157],⟨areaIndex (5,7,8),true,(26239/250000)⟩⟩, .regular ⟨.polynomial 20,[159, 39, 5],⟨areaIndex (1,3,7),false,(539249/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[159, 40, 20],⟨areaIndex (1,4,7),false,(96823/200000)⟩⟩, .regular ⟨.polynomial 21,[41, 189, 14],⟨areaIndex (0,1,8),true,(377677/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 190, 14],⟨areaIndex (0,2,8),true,(42767/125000)⟩⟩, .regular ⟨.polynomial 26,[183, 16, 5],⟨areaIndex (1,4,7),true,(324813/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 16, 169],⟨areaIndex (2,3,7),true,(199983/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 17, 7],⟨areaIndex (2,4,7),true,(68631/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(68631/200000)⟩, ⟨areaIndex (2,3,7),true,(199983/500000)⟩, ⟨areaIndex (1,4,7),true,(324813/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(42767/125000)⟩, ⟨areaIndex (0,1,8),true,(377677/1000000)⟩, ⟨areaIndex (1,4,7),false,(96823/200000)⟩,
   ⟨areaIndex (1,3,7),false,(539249/1000000)⟩, ⟨areaIndex (5,7,8),true,(26239/250000)⟩, ⟨areaIndex (4,7,8),true,(26039/250000)⟩,
   ⟨areaIndex (1,5,7),true,(13919/125000)⟩, ⟨areaIndex (4,8,9),true,(128701/1000000)⟩, ⟨areaIndex (2,4,8),true,(111061/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 67,[178, 58, 14],⟨areaIndex (2,5,9),true,(111653/250000)⟩⟩, .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [29, 7] ⟨areaIndex (1,3,9),true,(7847/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, false⟩,[167, 188, 53, 6, 168, 203],⟨areaIndex (0,3,8),false,(338499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,4, false⟩,[168, 189, 54, 7, 168],⟨areaIndex (0,4,8),false,(364149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, false⟩,[169, 190, 55, 8, 215, 193],⟨areaIndex (1,3,8),true,(143529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[170, 191, 56, 9, 212, 158, 189],⟨areaIndex (2,3,8),true,(89629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[44, 25, 200, 52, 206, 49, 19],⟨areaIndex (3,5,7),true,(237021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[45, 26, 201, 53, 205, 49, 54],⟨areaIndex (4,5,7),true,(246653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[14, 179, 27, 3, 53, 209, 34],⟨areaIndex (0,4,8),true,(14317/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[168, 1, 18, 11, 199, 31, 8],⟨areaIndex (2,7,9),true,(28519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,7), 8,3,9, true⟩,[15, 18, 29, 196, 8, 182, 38],⟨areaIndex (3,8,9),true,(152647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[137, 4, 189, 12, 137],⟨areaIndex (3,5,7),false,(207017/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(207017/500000)⟩, ⟨areaIndex (3,8,9),true,(152647/1000000)⟩, ⟨areaIndex (2,7,9),true,(28519/125000)⟩,
   ⟨areaIndex (0,4,8),true,(14317/62500)⟩, ⟨areaIndex (4,5,7),true,(246653/1000000)⟩, ⟨areaIndex (3,5,7),true,(237021/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(89629/500000)⟩, ⟨areaIndex (1,3,8),true,(143529/1000000)⟩, ⟨areaIndex (0,4,8),false,(364149/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(338499/1000000)⟩, ⟨areaIndex (1,3,9),true,(7847/50000)⟩, ⟨areaIndex (2,5,9),true,(111653/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[169, 4, 190, 12, 224, 57, 221],⟨areaIndex (0,1,7),true,(19657/125000)⟩⟩, .regular ⟨.polynomial 30,[207, 21],⟨areaIndex (0,1,4),true,(352003/500000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 21],⟨areaIndex (2,4,5),true,(357981/500000)⟩⟩, .regular ⟨.polynomial 68,[19, 30, 10],⟨areaIndex (0,1,3),true,(142989/200000)⟩⟩,
   .regular ⟨.polynomial 37,[181, 3, 18],⟨areaIndex (0,4,7),false,(352757/1000000)⟩⟩, .regular ⟨.polynomial 37,[182, 4, 43],⟨areaIndex (1,4,7),false,(483879/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[183, 9, 204],⟨areaIndex (0,1,8),false,(256377/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 213, 38],⟨areaIndex (0,1,8),true,(377913/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 213, 41],⟨areaIndex (0,1,9),true,(118023/250000)⟩⟩, .regular ⟨.polynomial 69,[24, 36, 15],⟨areaIndex (0,2,3),true,(715133/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[37, 214, 11],⟨areaIndex (0,3,9),true,(219693/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 215, 33],⟨areaIndex (0,4,9),true,(450773/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(450773/1000000)⟩, ⟨areaIndex (0,3,9),true,(219693/500000)⟩, ⟨areaIndex (0,2,3),true,(715133/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(118023/250000)⟩, ⟨areaIndex (0,1,8),true,(377913/1000000)⟩, ⟨areaIndex (0,1,8),false,(256377/500000)⟩,
   ⟨areaIndex (1,4,7),false,(483879/1000000)⟩, ⟨areaIndex (0,4,7),false,(352757/1000000)⟩, ⟨areaIndex (0,1,3),true,(142989/200000)⟩,
   ⟨areaIndex (2,4,5),true,(357981/500000)⟩, ⟨areaIndex (0,1,4),true,(352003/500000)⟩, ⟨areaIndex (0,1,7),true,(19657/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 61,[25, 202, 17],⟨areaIndex (2,3,5),true,(729987/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 43, 196],⟨areaIndex (2,3,7),true,(100049/250000)⟩⟩,
   .regular ⟨.polynomial 46,[204, 16, 40],⟨areaIndex (2,5,9),true,(468433/1000000)⟩⟩, .regular ⟨.polynomial 47,[198, 16, 194],⟨areaIndex (3,7,9),true,(338647/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 222, 15, 43, 9],⟨areaIndex (0,3,7),true,(189089/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 223, 16, 20, 10],⟨areaIndex (0,4,7),true,(197941/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[228, 223, 6, 226, 13],⟨areaIndex (0,5,9),true,(71679/500000)⟩⟩, .regular ⟨.polynomial 2,[243, 213, 9, 221, 193],⟨areaIndex (1,2,3),true,(112913/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[216, 5, 214, 17, 158],⟨areaIndex (2,4,9),true,(135037/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 211, 229, 7, 21],⟨areaIndex (0,2,7),true,(33091/250000)⟩⟩,
   .regular ⟨.polynomial 70,[14, 207, 49, 220, 30],⟨areaIndex (1,3,8),true,(72997/500000)⟩⟩, .regular ⟨.polynomial 63,[15, 206, 229, 0, 32],⟨areaIndex (1,7,8),true,(143939/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(143939/1000000)⟩, ⟨areaIndex (1,3,8),true,(72997/500000)⟩, ⟨areaIndex (0,2,7),true,(33091/250000)⟩,
   ⟨areaIndex (2,4,9),true,(135037/1000000)⟩, ⟨areaIndex (1,2,3),true,(112913/1000000)⟩, ⟨areaIndex (0,5,9),true,(71679/500000)⟩,
   ⟨areaIndex (0,4,7),true,(197941/1000000)⟩, ⟨areaIndex (0,3,7),true,(189089/1000000)⟩, ⟨areaIndex (3,7,9),true,(338647/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(468433/1000000)⟩, ⟨areaIndex (2,3,7),true,(100049/250000)⟩, ⟨areaIndex (2,3,5),true,(729987/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 64,[39, 207, 230, 30, 33],⟨areaIndex (2,7,8),true,(8953/62500)⟩⟩, .regular ⟨.polynomial 56,[12, 230, 215, 14, 11, 6, 199],⟨areaIndex (3,5,7),true,(249581/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 224, 209, 24, 232, 227, 20],⟨areaIndex (0,3,8),true,(199781/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 244, 232, 14, 16, 217, 195],⟨areaIndex (0,3,7),true,(190771/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[252, 213, 8, 31, 18, 226, 206],⟨areaIndex (2,4,8),true,(57367/500000)⟩⟩, .regular ⟨.polynomial 59,[39, 32, 18, 227, 20, 214, 207],⟨areaIndex (4,8,9),true,(27421/200000)⟩⟩,
   .regular ⟨.polynomial 18,[231, 236, 243, 6, 28, 213, 208],⟨areaIndex (4,7,8),true,(21257/200000)⟩⟩, .regular ⟨.polynomial 20,[209, 30, 3],⟨areaIndex (1,3,7),false,(133113/250000)⟩⟩,
   .regular ⟨.polynomial 71,[24, 5, 9],⟨areaIndex (0,1,3),true,(90461/125000)⟩⟩, .regular ⟨.polynomial 21,[32, 239, 9],⟨areaIndex (0,1,8),true,(78839/200000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 6, 20],⟨areaIndex (0,2,3),true,(723331/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 241, 10],⟨areaIndex (0,2,8),true,(92153/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(92153/250000)⟩, ⟨areaIndex (0,2,3),true,(723331/1000000)⟩, ⟨areaIndex (0,1,8),true,(78839/200000)⟩,
   ⟨areaIndex (0,1,3),true,(90461/125000)⟩, ⟨areaIndex (1,3,7),false,(133113/250000)⟩, ⟨areaIndex (4,7,8),true,(21257/200000)⟩,
   ⟨areaIndex (4,8,9),true,(27421/200000)⟩, ⟨areaIndex (2,4,8),true,(57367/500000)⟩, ⟨areaIndex (0,3,7),true,(190771/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(199781/1000000)⟩, ⟨areaIndex (3,5,7),true,(249581/1000000)⟩, ⟨areaIndex (2,7,8),true,(8953/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[14, 210, 241],⟨areaIndex (2,7,9),false,(110061/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 13, 220],⟨areaIndex (1,3,7),true,(382933/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 14, 7],⟨areaIndex (1,4,7),true,(42903/125000)⟩⟩, .regular ⟨.polynomial 60,[45, 14, 222],⟨areaIndex (2,3,7),true,(207753/500000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [24, 8] ⟨areaIndex (1,3,9),true,(162387/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, true⟩,[219, 3, 13, 40, 218, 242],⟨areaIndex (1,4,7),false,(239351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, false⟩,[219, 240, 45, 8, 220, 255],⟨areaIndex (0,3,8),false,(79771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,4, false⟩,[220, 241, 46, 9, 220],⟨areaIndex (0,4,8),false,(347631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, false⟩,[221, 242, 47, 10, 11, 245],⟨areaIndex (1,3,8),true,(37433/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[222, 243, 48, 11, 10, 25, 241],⟨areaIndex (2,3,8),true,(9197/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,3, true⟩,[39, 22, 252, 45, 13, 19],⟨areaIndex (0,3,7),true,(12033/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[40, 23, 253, 46, 260, 248, 232],⟨areaIndex (3,4,7),true,(20969/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20969/200000)⟩, ⟨areaIndex (0,3,7),true,(12033/62500)⟩, ⟨areaIndex (2,3,8),true,(9197/50000)⟩,
   ⟨areaIndex (1,3,8),true,(37433/250000)⟩, ⟨areaIndex (0,4,8),false,(347631/1000000)⟩, ⟨areaIndex (0,3,8),false,(79771/250000)⟩,
   ⟨areaIndex (1,4,7),false,(239351/500000)⟩, ⟨areaIndex (1,3,9),true,(162387/1000000)⟩, ⟨areaIndex (2,3,7),true,(207753/500000)⟩,
   ⟨areaIndex (1,4,7),true,(42903/125000)⟩, ⟨areaIndex (1,3,7),true,(382933/1000000)⟩, ⟨areaIndex (2,7,9),false,(110061/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[16, 231, 24, 3, 46, 261, 30],⟨areaIndex (0,4,8),true,(233429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,3,9, true⟩,[7, 18, 25, 247, 8, 233, 33],⟨areaIndex (3,8,9),true,(4879/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[188, 24, 240, 10, 274, 17, 271],⟨areaIndex (0,1,7),true,(39417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[189, 25, 241, 11, 189],⟨areaIndex (3,5,7),false,(199247/500000)⟩⟩,
   .regular ⟨.polynomial 36,[230, 1, 5],⟨areaIndex (1,3,7),false,(530283/1000000)⟩⟩, .regular ⟨.polynomial 68,[19, 26, 8],⟨areaIndex (0,1,3),true,(185927/250000)⟩⟩,
   .regular ⟨.polynomial 37,[231, 3, 15],⟨areaIndex (0,4,7),false,(166967/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 6, 253],⟨areaIndex (0,1,4),true,(45039/62500)⟩⟩,
   .regular ⟨.polynomial 38,[233, 7, 254],⟨areaIndex (0,1,8),false,(508397/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 263, 33],⟨areaIndex (0,1,8),true,(394607/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 31, 12],⟨areaIndex (0,2,3),true,(752333/1000000)⟩⟩, .regular ⟨.polynomial 73,[23, 10, 30],⟨areaIndex (0,2,4),true,(28671/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(28671/40000)⟩, ⟨areaIndex (0,2,3),true,(752333/1000000)⟩, ⟨areaIndex (0,1,8),true,(394607/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(508397/1000000)⟩, ⟨areaIndex (0,1,4),true,(45039/62500)⟩, ⟨areaIndex (0,4,7),false,(166967/500000)⟩,
   ⟨areaIndex (0,1,3),true,(185927/250000)⟩, ⟨areaIndex (1,3,7),false,(530283/1000000)⟩, ⟨areaIndex (3,5,7),false,(199247/500000)⟩,
   ⟨areaIndex (0,1,7),true,(39417/250000)⟩, ⟨areaIndex (3,8,9),true,(4879/31250)⟩, ⟨areaIndex (0,4,8),true,(233429/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[33, 264, 10],⟨areaIndex (0,3,9),true,(448909/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 265, 31],⟨areaIndex (0,4,9),true,(231767/500000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 252, 36],⟨areaIndex (2,3,5),true,(758087/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 38, 246],⟨areaIndex (2,3,7),true,(105047/250000)⟩⟩,
   .regular ⟨.polynomial 47,[247, 14, 243],⟨areaIndex (3,7,9),true,(21383/62500)⟩⟩, .regular ⟨.polynomial 48,[11, 271, 14, 38, 8],⟨areaIndex (0,3,7),true,(99001/500000)⟩⟩,
   .regular ⟨.polynomial 50,[276, 271, 4, 274, 11],⟨areaIndex (0,5,9),true,(154993/1000000)⟩⟩, .regular ⟨.polynomial 2,[291, 261, 8, 269, 241],⟨areaIndex (1,2,3),true,(118111/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[292, 47, 8, 270, 242],⟨areaIndex (1,2,4),true,(14877/125000)⟩⟩, .regular ⟨.polynomial 62,[3, 259, 277, 5, 17],⟨areaIndex (0,2,7),true,(9017/62500)⟩⟩,
   .regular ⟨.polynomial 74,[0, 5, 275, 6, 33],⟨areaIndex (0,3,7),true,(200881/1000000)⟩⟩, .regular ⟨.polynomial 70,[13, 256, 44, 269, 27],⟨areaIndex (1,3,8),true,(159013/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(159013/1000000)⟩, ⟨areaIndex (0,3,7),true,(200881/1000000)⟩, ⟨areaIndex (0,2,7),true,(9017/62500)⟩,
   ⟨areaIndex (1,2,4),true,(14877/125000)⟩, ⟨areaIndex (1,2,3),true,(118111/1000000)⟩, ⟨areaIndex (0,5,9),true,(154993/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(99001/500000)⟩, ⟨areaIndex (3,7,9),true,(21383/62500)⟩, ⟨areaIndex (2,3,7),true,(105047/250000)⟩,
   ⟨areaIndex (2,3,5),true,(758087/1000000)⟩, ⟨areaIndex (0,4,9),true,(231767/500000)⟩, ⟨areaIndex (0,3,9),true,(448909/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 63,[14, 255, 278, 0, 29],⟨areaIndex (1,7,8),true,(161357/1000000)⟩⟩, .regular ⟨.polynomial 64,[37, 256, 279, 27, 30],⟨areaIndex (2,7,8),true,(80523/500000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 279, 264, 13, 10, 7, 248],⟨areaIndex (3,5,7),true,(33311/125000)⟩⟩, .regular ⟨.polynomial 10,[4, 273, 258, 19, 281, 276, 33],⟨areaIndex (0,3,8),true,(207461/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 259, 274, 5, 18, 28, 23],⟨areaIndex (0,4,8),true,(239631/1000000)⟩⟩, .regular ⟨.polynomial 75,[301, 2, 9, 285, 23, 267, 253],⟨areaIndex (1,5,7),true,(29171/250000)⟩⟩,
   .regular ⟨.polynomial 18,[279, 284, 291, 5, 22, 261, 256],⟨areaIndex (4,7,8),true,(6877/62500)⟩⟩, .regular ⟨.polynomial 20,[257, 28, 8],⟨areaIndex (1,3,7),false,(52193/100000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 4, 8],⟨areaIndex (0,1,3),true,(761081/1000000)⟩⟩, .regular ⟨.polynomial 76,[23, 4, 279],⟨areaIndex (0,1,4),true,(363619/500000)⟩⟩,
   .regular ⟨.polynomial 76,[259, 5, 280],⟨areaIndex (0,1,8),false,(100439/200000)⟩⟩, .regular ⟨.polynomial 21,[32, 289, 10],⟨areaIndex (0,1,8),true,(16481/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(16481/40000)⟩, ⟨areaIndex (0,1,8),false,(100439/200000)⟩, ⟨areaIndex (0,1,4),true,(363619/500000)⟩,
   ⟨areaIndex (0,1,3),true,(761081/1000000)⟩, ⟨areaIndex (1,3,7),false,(52193/100000)⟩, ⟨areaIndex (4,7,8),true,(6877/62500)⟩,
   ⟨areaIndex (1,5,7),true,(29171/250000)⟩, ⟨areaIndex (0,4,8),true,(239631/1000000)⟩, ⟨areaIndex (0,3,8),true,(207461/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(33311/125000)⟩, ⟨areaIndex (2,7,8),true,(80523/500000)⟩, ⟨areaIndex (1,7,8),true,(161357/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 72,[14, 13, 20],⟨areaIndex (0,2,3),true,(765341/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 291, 11],⟨areaIndex (0,2,8),true,(199159/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 260, 291],⟨areaIndex (2,7,9),false,(26771/62500)⟩⟩, .regular ⟨.polynomial 25,[15, 14, 270],⟨areaIndex (1,3,7),true,(41337/100000)⟩⟩,
   .regular ⟨.polynomial 77,[226, 278, 13],⟨areaIndex (2,3,7),false,(68439/125000)⟩⟩, .regular ⟨.polynomial 60,[43, 15, 272],⟨areaIndex (2,3,7),true,(218993/500000)⟩⟩,
   .support 28 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [25, 10] ⟨areaIndex (1,3,9),true,(6703/40000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, false⟩,[268, 289, 14, 7, 269, 304],⟨areaIndex (0,3,8),false,(18633/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,4, false⟩,[269, 290, 15, 8, 269],⟨areaIndex (0,4,8),false,(329801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[270, 291, 16, 9, 8, 25, 289],⟨areaIndex (2,3,8),true,(19081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,3, true⟩,[11, 21, 300, 43, 13, 18],⟨areaIndex (0,3,7),true,(51519/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, true⟩,[12, 22, 301, 44, 13, 18],⟨areaIndex (0,4,7),true,(209909/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(209909/1000000)⟩, ⟨areaIndex (0,3,7),true,(51519/250000)⟩, ⟨areaIndex (2,3,8),true,(19081/100000)⟩,
   ⟨areaIndex (0,4,8),false,(329801/1000000)⟩, ⟨areaIndex (0,3,8),false,(18633/62500)⟩, ⟨areaIndex (1,3,9),true,(6703/40000)⟩,
   ⟨areaIndex (2,3,7),true,(218993/500000)⟩, ⟨areaIndex (2,3,7),false,(68439/125000)⟩, ⟨areaIndex (1,3,7),true,(41337/100000)⟩,
   ⟨areaIndex (2,7,9),false,(26771/62500)⟩, ⟨areaIndex (0,2,8),true,(199159/500000)⟩, ⟨areaIndex (0,2,3),true,(765341/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,3, true⟩,[272, 6, 1, 26, 274, 28],⟨areaIndex (1,3,7),false,(510391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, true⟩,[273, 7, 2, 27, 274, 28, 298],⟨areaIndex (1,4,7),false,(91767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,4, true⟩,[1, 281, 25, 26, 16, 311, 2],⟨areaIndex (0,4,8),true,(49779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,7), 8,3,9, true⟩,[1, 20, 26, 297, 8, 283, 34],⟨areaIndex (3,8,9),true,(80689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[238, 25, 290, 10, 324, 19, 321],⟨areaIndex (0,1,7),true,(80751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[239, 26, 291, 11, 239],⟨areaIndex (3,5,7),false,(188007/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 7, 14],⟨areaIndex (0,1,3),true,(195237/250000)⟩⟩, .regular ⟨.polynomial 38,[280, 4, 301],⟨areaIndex (0,1,8),false,(492931/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 310, 31],⟨areaIndex (0,1,8),true,(415859/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 4, 311],⟨areaIndex (1,7,8),false,(238429/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 30, 12],⟨areaIndex (0,2,3),true,(796589/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 33, 290],⟨areaIndex (2,3,7),true,(55607/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(55607/125000)⟩, ⟨areaIndex (0,2,3),true,(796589/1000000)⟩, ⟨areaIndex (1,7,8),false,(238429/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(415859/1000000)⟩, ⟨areaIndex (0,1,8),false,(492931/1000000)⟩, ⟨areaIndex (0,1,3),true,(195237/250000)⟩,
   ⟨areaIndex (3,5,7),false,(188007/500000)⟩, ⟨areaIndex (0,1,7),true,(80751/500000)⟩, ⟨areaIndex (3,8,9),true,(80689/500000)⟩,
   ⟨areaIndex (0,4,8),true,(49779/200000)⟩, ⟨areaIndex (1,4,7),false,(91767/200000)⟩, ⟨areaIndex (1,3,7),false,(510391/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[291, 8, 287],⟨areaIndex (3,7,9),true,(173689/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 315, 8, 33, 5],⟨areaIndex (0,3,7),true,(215311/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[3, 293, 0, 16, 21],⟨areaIndex (0,3,8),true,(26293/125000)⟩⟩, .regular ⟨.polynomial 79,[1, 33, 319, 23, 9],⟨areaIndex (0,1,7),true,(84527/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 295, 318, 24, 6],⟨areaIndex (0,3,7),true,(28397/125000)⟩⟩, .regular ⟨.polynomial 62,[0, 303, 321, 5, 11],⟨areaIndex (0,2,7),true,(83107/500000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 5, 319, 6, 27],⟨areaIndex (0,3,7),true,(46277/200000)⟩⟩, .regular ⟨.polynomial 70,[10, 300, 4, 313, 22],⟨areaIndex (1,3,8),true,(176581/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 299, 322, 0, 24],⟨areaIndex (1,7,8),true,(184809/1000000)⟩⟩, .regular ⟨.polynomial 20,[295, 5, 2],⟨areaIndex (1,3,7),false,(12001/25000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 1, 301],⟨areaIndex (1,3,7),true,(45439/100000)⟩⟩, .regular ⟨.polynomial 25,[1, 3, 302],⟨areaIndex (1,7,8),false,(210459/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(210459/1000000)⟩, ⟨areaIndex (1,3,7),true,(45439/100000)⟩, ⟨areaIndex (1,3,7),false,(12001/25000)⟩,
   ⟨areaIndex (1,7,8),true,(184809/1000000)⟩, ⟨areaIndex (1,3,8),true,(176581/1000000)⟩, ⟨areaIndex (0,3,7),true,(46277/200000)⟩,
   ⟨areaIndex (0,2,7),true,(83107/500000)⟩, ⟨areaIndex (0,3,7),true,(28397/125000)⟩, ⟨areaIndex (0,1,7),true,(84527/500000)⟩,
   ⟨areaIndex (0,3,8),true,(26293/125000)⟩, ⟨areaIndex (0,3,7),true,(215311/1000000)⟩, ⟨areaIndex (3,7,9),true,(173689/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,1,3), 7,7,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (1,3,7),true,(45439/100000)⟩, ⟨areaIndex (0,3,7),true,(46277/200000)⟩,
   ⟨areaIndex (0,1,7),true,(84527/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(210459/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hsub : zeroInputs.all (state23.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-777030347343321/176095620581000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmppStage0
