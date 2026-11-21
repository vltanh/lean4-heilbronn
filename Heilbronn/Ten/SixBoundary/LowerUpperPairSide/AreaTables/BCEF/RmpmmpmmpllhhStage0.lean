module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(71557/250000)), ((99767/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(71557/250000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(196859/250000)), ((212863/1000000),(570577/1000000)), ((352143/500000),(907/1000)), ((111057/200000),(833761/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(42887149/50000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(356949/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(1487782677883/2000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(810216682813/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(62447096889/200000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(209029/500000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(373776547109/500000000000)⟩, ⟨areaIndex (1,3,4),true,(178443/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩, ⟨areaIndex (0,4,8),true,(63966708149/200000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(75405391547/250000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(45445963607/200000000000)⟩,
   ⟨areaIndex (0,2,4),true,(36171897249/100000000000)⟩, ⟨areaIndex (0,1,8),true,(32609940277/250000000000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (42887149/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (356949/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1487782677883/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (810216682813/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (62447096889/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (209029/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (373776547109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (178443/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (160408531503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (63966708149/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (75405391547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (45445963607/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (36171897249/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (32609940277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 8 9 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 0 1 3 4

def clause22 : Clause := [(relation22.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 40, 17],⟨areaIndex (0,3,4),true,(505833/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 32, 18],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 28, 19],⟨areaIndex (2,4,8),false,(671743/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 23, 29, 27, 0],⟨areaIndex (2,3,7),true,(27239/250000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 22, 3, 36, 5],⟨areaIndex (0,3,7),true,(26507/250000)⟩⟩, .regular ⟨.polynomial 5,[53, 22, 46, 39, 12],⟨areaIndex (1,3,8),true,(19863/200000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 0, 26, 40, 29, 38, 9],⟨areaIndex (4,7,8),true,(29269/200000)⟩⟩, .regular ⟨.polynomial 7,[29, 1, 27, 40, 28, 39, 10],⟨areaIndex (5,7,8),true,(77663/500000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 44, 38, 4, 41, 32, 9],⟨areaIndex (2,5,7),true,(100287/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 29, 26, 45, 3, 33, 7],⟨areaIndex (2,3,7),true,(14871/125000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 38, 40, 23, 43, 22, 11],⟨areaIndex (5,8,9),true,(7359/62500)⟩⟩, .regular ⟨.polynomial 11,[6, 48, 25],⟨areaIndex (0,3,9),true,(73007/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(73007/250000)⟩, ⟨areaIndex (5,8,9),true,(7359/62500)⟩, ⟨areaIndex (2,3,7),true,(14871/125000)⟩,
   ⟨areaIndex (2,5,7),true,(100287/1000000)⟩, ⟨areaIndex (5,7,8),true,(77663/500000)⟩, ⟨areaIndex (4,7,8),true,(29269/200000)⟩,
   ⟨areaIndex (1,3,8),true,(19863/200000)⟩, ⟨areaIndex (0,3,7),true,(26507/250000)⟩, ⟨areaIndex (2,3,7),true,(27239/250000)⟩,
   ⟨areaIndex (2,4,8),false,(671743/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,4),true,(505833/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 44, 2],⟨areaIndex (1,2,3),true,(38121/125000)⟩⟩, .regular ⟨.polynomial 13,[37, 33, 6],⟨areaIndex (2,4,8),true,(66469/200000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 29, 7],⟨areaIndex (3,4,7),true,(66469/200000)⟩⟩, .regular ⟨.polynomial 15,[31, 28, 4],⟨areaIndex (3,5,9),true,(4746/15625)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(38121/125000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 38, 56, 61, 6, 43, 31],⟨areaIndex (3,7,9),true,(58941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[26, 36, 59, 60, 66, 20],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[27, 37, 60, 61, 65, 20],⟨areaIndex (2,4,8),false,(124929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[27, 37, 60, 62, 65, 3],⟨areaIndex (2,5,8),false,(691313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[27, 3, 59, 17, 71, 9, 57],⟨areaIndex (1,2,7),true,(118043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[26, 13, 55, 0, 69, 65, 64],⟨areaIndex (0,7,8),true,(63687/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(63687/500000)⟩, ⟨areaIndex (1,2,7),true,(118043/1000000)⟩, ⟨areaIndex (2,5,8),false,(691313/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(124929/200000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(58941/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(38121/125000)⟩, ⟨areaIndex (3,5,9),true,(4746/15625)⟩,
   ⟨areaIndex (3,4,7),true,(66469/200000)⟩, ⟨areaIndex (2,4,8),true,(66469/200000)⟩, ⟨areaIndex (1,2,3),true,(38121/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[25, 41, 53, 18, 73, 34, 33],⟨areaIndex (0,2,8),false,(74037/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 10, 49, 15, 74, 73, 72],⟨areaIndex (0,1,7),true,(20649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 11, 50, 16, 9, 59, 56],⟨areaIndex (1,5,7),true,(252499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 20, 47, 51, 72, 69],⟨areaIndex (0,2,7),true,(98761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 20, 48, 19, 53, 12, 41],⟨areaIndex (3,7,9),true,(2427/20000)⟩⟩, .regular ⟨.polynomial 18,[1, 5, 49],⟨areaIndex (0,2,8),true,(63827/200000)⟩⟩,
   .regular ⟨.polynomial 19,[75, 50, 0, 54, 9],⟨areaIndex (0,2,7),true,(12671/125000)⟩⟩, .regular ⟨.polynomial 4,[79, 16, 30, 63, 32],⟨areaIndex (0,3,7),true,(116243/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 26, 52, 66, 18, 64, 35],⟨areaIndex (4,7,8),true,(76747/500000)⟩⟩, .regular ⟨.polynomial 9,[67, 53, 50, 10, 27, 57, 13],⟨areaIndex (2,3,7),true,(63511/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 10, 54],⟨areaIndex (0,2,8),true,(160871/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 72, 6],⟨areaIndex (0,3,9),true,(330593/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330593/1000000)⟩, ⟨areaIndex (0,2,8),true,(160871/500000)⟩, ⟨areaIndex (2,3,7),true,(63511/500000)⟩,
   ⟨areaIndex (4,7,8),true,(76747/500000)⟩, ⟨areaIndex (0,3,7),true,(116243/1000000)⟩, ⟨areaIndex (0,2,7),true,(12671/125000)⟩,
   ⟨areaIndex (0,2,8),true,(63827/200000)⟩, ⟨areaIndex (3,7,9),true,(2427/20000)⟩, ⟨areaIndex (0,2,7),true,(98761/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(252499/1000000)⟩, ⟨areaIndex (0,1,7),true,(20649/200000)⟩, ⟨areaIndex (0,2,8),false,(74037/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[13, 68, 2],⟨areaIndex (1,2,3),true,(67613/200000)⟩⟩, .regular ⟨.polynomial 13,[61, 57, 4],⟨areaIndex (2,4,8),true,(169747/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 53, 5],⟨areaIndex (3,4,7),true,(169747/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(67613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[15, 60, 16, 9, 4, 65, 53],⟨areaIndex (3,7,9),true,(30711/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[47, 57, 80, 82, 15, 73, 14],⟨areaIndex (1,7,8),true,(13867/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 1, 79, 10, 91, 5, 77],⟨areaIndex (1,2,7),true,(60977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 9, 75, 0, 89, 8, 84],⟨areaIndex (0,7,8),true,(26101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 5, 68, 10, 93, 92, 91],⟨areaIndex (0,1,7),true,(25841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[45, 6, 69, 11, 5, 78, 75],⟨areaIndex (1,5,7),true,(267259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[25, 13, 66, 70, 91, 11],⟨areaIndex (0,2,7),true,(25439/250000)⟩⟩, .regular ⟨.polynomial 18,[0, 3, 67],⟨areaIndex (0,2,8),true,(325261/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(325261/1000000)⟩, ⟨areaIndex (0,2,7),true,(25439/250000)⟩, ⟨areaIndex (1,5,7),true,(267259/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25841/250000)⟩, ⟨areaIndex (0,7,8),true,(26101/200000)⟩, ⟨areaIndex (1,2,7),true,(60977/500000)⟩,
   ⟨areaIndex (1,7,8),true,(13867/125000)⟩, ⟨areaIndex (3,7,9),true,(30711/250000)⟩, ⟨areaIndex (1,2,5),true,(67613/200000)⟩,
   ⟨areaIndex (3,4,7),true,(169747/500000)⟩, ⟨areaIndex (2,4,8),true,(169747/500000)⟩, ⟨areaIndex (1,2,3),true,(67613/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 21,[5, 6, 68],⟨areaIndex (1,2,8),true,(32589/100000)⟩⟩, .regular ⟨.polynomial 19,[94, 69, 1, 73, 28],⟨areaIndex (0,2,7),true,(2557/25000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 44, 70, 84, 12, 82, 53],⟨areaIndex (4,7,8),true,(38613/250000)⟩⟩, .regular ⟨.polynomial 9,[85, 71, 68, 8, 45, 75, 31],⟨areaIndex (2,3,7),true,(25511/200000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 8, 72],⟨areaIndex (0,2,8),true,(65157/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 85, 1],⟨areaIndex (1,2,3),true,(342509/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 74, 3],⟨areaIndex (2,4,8),true,(85113/250000)⟩⟩, .regular ⟨.polynomial 14,[72, 70, 4],⟨areaIndex (3,4,7),true,(85113/250000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(342509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 73, 96, 98, 12, 89, 11],⟨areaIndex (1,7,8),true,(28127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[62, 69, 95, 14, 107, 9, 93],⟨areaIndex (1,2,7),true,(61669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[62, 7, 91, 0, 105, 6, 100],⟨areaIndex (0,7,8),true,(5243/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5243/40000)⟩, ⟨areaIndex (1,2,7),true,(61669/500000)⟩, ⟨areaIndex (1,7,8),true,(28127/250000)⟩,
   ⟨areaIndex (1,2,5),true,(342509/1000000)⟩, ⟨areaIndex (3,4,7),true,(85113/250000)⟩, ⟨areaIndex (2,4,8),true,(85113/250000)⟩,
   ⟨areaIndex (1,2,3),true,(342509/1000000)⟩, ⟨areaIndex (0,2,8),true,(65157/200000)⟩, ⟨areaIndex (2,3,7),true,(25511/200000)⟩,
   ⟨areaIndex (4,7,8),true,(38613/250000)⟩, ⟨areaIndex (0,2,7),true,(2557/25000)⟩, ⟨areaIndex (1,2,8),true,(32589/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[60, 4, 84, 8, 109, 108, 107],⟨areaIndex (0,1,7),true,(25843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[61, 5, 85, 9, 4, 94, 91],⟨areaIndex (1,5,7),true,(269283/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 4, 82],⟨areaIndex (1,2,8),true,(164423/500000)⟩⟩, .regular ⟨.polynomial 6,[87, 57, 83, 97, 8, 95, 66],⟨areaIndex (4,7,8),true,(7729/50000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 88, 63, 5, 111, 12, 65],⟨areaIndex (0,2,7),true,(20529/200000)⟩⟩, .regular ⟨.polynomial 9,[99, 85, 82, 6, 59, 89, 45],⟨areaIndex (2,3,7),true,(1996/15625)⟩⟩,
   .regular ⟨.polynomial 20,[1, 6, 86],⟨areaIndex (0,2,8),true,(1021/3125)⟩⟩, .regular ⟨.polynomial 12,[8, 99, 1],⟨areaIndex (1,2,3),true,(172041/500000)⟩⟩,
   .regular ⟨.polynomial 13,[92, 88, 4],⟨areaIndex (2,4,8),true,(17029/50000)⟩⟩, .regular ⟨.polynomial 14,[86, 84, 5],⟨areaIndex (3,4,7),true,(17029/50000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(172041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[77, 87, 110, 112, 10, 103, 9],⟨areaIndex (1,7,8),true,(56361/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(56361/500000)⟩, ⟨areaIndex (1,2,5),true,(172041/500000)⟩, ⟨areaIndex (3,4,7),true,(17029/50000)⟩,
   ⟨areaIndex (2,4,8),true,(17029/50000)⟩, ⟨areaIndex (1,2,3),true,(172041/500000)⟩, ⟨areaIndex (0,2,8),true,(1021/3125)⟩,
   ⟨areaIndex (2,3,7),true,(1996/15625)⟩, ⟨areaIndex (0,2,7),true,(20529/200000)⟩, ⟨areaIndex (4,7,8),true,(7729/50000)⟩,
   ⟨areaIndex (1,2,8),true,(164423/500000)⟩, ⟨areaIndex (1,5,7),true,(269283/1000000)⟩, ⟨areaIndex (0,1,7),true,(25843/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[76, 83, 109, 12, 121, 9, 107],⟨areaIndex (1,2,7),true,(123723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[76, 7, 105, 0, 119, 6, 114],⟨areaIndex (0,7,8),true,(131211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[74, 4, 98, 8, 123, 122, 121],⟨areaIndex (0,1,7),true,(827/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[75, 5, 99, 9, 4, 108, 105],⟨areaIndex (1,5,7),true,(269943/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 4, 96],⟨areaIndex (1,2,8),true,(65889/200000)⟩⟩, .regular ⟨.polynomial 6,[101, 71, 97, 111, 8, 109, 80],⟨areaIndex (4,7,8),true,(77299/500000)⟩⟩,
   .regular ⟨.polynomial 22,[126, 102, 77, 5, 125, 12, 79],⟨areaIndex (0,2,7),true,(51443/500000)⟩⟩, .regular ⟨.polynomial 9,[113, 99, 96, 6, 73, 103, 59],⟨areaIndex (2,3,7),true,(127797/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 6, 100],⟨areaIndex (0,2,8),true,(327097/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 113, 1],⟨areaIndex (1,2,3),true,(8613/25000)⟩⟩,
   .regular ⟨.polynomial 13,[106, 102, 4],⟨areaIndex (2,4,8),true,(170299/500000)⟩⟩, .regular ⟨.polynomial 14,[100, 98, 5],⟨areaIndex (3,4,7),true,(170299/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170299/500000)⟩, ⟨areaIndex (2,4,8),true,(170299/500000)⟩, ⟨areaIndex (1,2,3),true,(8613/25000)⟩,
   ⟨areaIndex (0,2,8),true,(327097/1000000)⟩, ⟨areaIndex (2,3,7),true,(127797/1000000)⟩, ⟨areaIndex (0,2,7),true,(51443/500000)⟩,
   ⟨areaIndex (4,7,8),true,(77299/500000)⟩, ⟨areaIndex (1,2,8),true,(65889/200000)⟩, ⟨areaIndex (1,5,7),true,(269943/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(827/8000)⟩, ⟨areaIndex (0,7,8),true,(131211/1000000)⟩, ⟨areaIndex (1,2,7),true,(123723/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(8613/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 101, 124, 126, 10, 117, 9],⟨areaIndex (1,7,8),true,(112793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[90, 97, 123, 12, 135, 9, 121],⟨areaIndex (1,2,7),true,(123801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 7, 119, 0, 133, 6, 128],⟨areaIndex (0,7,8),true,(2051/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[88, 4, 112, 8, 3, 121, 118],⟨areaIndex (1,5,7),true,(135061/500000)⟩⟩, .regular ⟨.polynomial 21,[2, 3, 109],⟨areaIndex (1,2,8),true,(164797/500000)⟩⟩,
   .regular ⟨.polynomial 6,[114, 84, 110, 124, 7, 122, 93],⟨areaIndex (4,7,8),true,(773/5000)⟩⟩, .regular ⟨.polynomial 22,[139, 115, 90, 4, 138, 11, 92],⟨areaIndex (0,2,7),true,(12867/125000)⟩⟩,
   .regular ⟨.polynomial 9,[126, 112, 109, 5, 86, 116, 72],⟨areaIndex (2,3,7),true,(127807/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 5, 113],⟨areaIndex (0,2,8),true,(409/1250)⟩⟩,
   .regular ⟨.polynomial 12,[7, 126, 1],⟨areaIndex (1,2,3),true,(10769/31250)⟩⟩, .regular ⟨.polynomial 14,[112, 110, 4],⟨areaIndex (3,4,7),true,(1703/5000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1703/5000)⟩, ⟨areaIndex (1,2,3),true,(10769/31250)⟩, ⟨areaIndex (0,2,8),true,(409/1250)⟩,
   ⟨areaIndex (2,3,7),true,(127807/1000000)⟩, ⟨areaIndex (0,2,7),true,(12867/125000)⟩, ⟨areaIndex (4,7,8),true,(773/5000)⟩,
   ⟨areaIndex (1,2,8),true,(164797/500000)⟩, ⟨areaIndex (1,5,7),true,(135061/500000)⟩, ⟨areaIndex (0,7,8),true,(2051/15625)⟩,
   ⟨areaIndex (1,2,7),true,(123801/1000000)⟩, ⟨areaIndex (1,7,8),true,(112793/1000000)⟩, ⟨areaIndex (1,2,5),true,(8613/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(10769/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 113, 136, 138, 22, 129, 8],⟨areaIndex (1,7,8),true,(112811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[102, 109, 135, 10, 147, 8, 133],⟨areaIndex (1,2,7),true,(123821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 6, 131, 0, 145, 5, 140],⟨areaIndex (0,7,8),true,(131279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[100, 4, 124, 7, 3, 133, 130],⟨areaIndex (1,5,7),true,(270157/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 3, 121],⟨areaIndex (1,2,8),true,(10301/31250)⟩⟩,
   .regular ⟨.polynomial 22,[150, 126, 101, 3, 149, 9, 103],⟨areaIndex (0,2,7),true,(25737/250000)⟩⟩, .regular ⟨.polynomial 9,[137, 123, 120, 4, 97, 127, 83],⟨areaIndex (2,3,7),true,(12781/100000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 4, 124],⟨areaIndex (0,2,8),true,(327227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[111, 121, 144, 146, 30, 137, 4],⟨areaIndex (1,7,8),true,(22563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[110, 117, 143, 6, 155, 4, 141],⟨areaIndex (1,2,7),true,(61913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[110, 3, 139, 0, 153, 2, 148],⟨areaIndex (0,7,8),true,(65641/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(65641/500000)⟩, ⟨areaIndex (1,2,7),true,(61913/500000)⟩, ⟨areaIndex (1,7,8),true,(22563/200000)⟩,
   ⟨areaIndex (0,2,8),true,(327227/1000000)⟩, ⟨areaIndex (2,3,7),true,(12781/100000)⟩, ⟨areaIndex (0,2,7),true,(25737/250000)⟩,
   ⟨areaIndex (1,2,8),true,(10301/31250)⟩, ⟨areaIndex (1,5,7),true,(270157/1000000)⟩, ⟨areaIndex (0,7,8),true,(131279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123821/1000000)⟩, ⟨areaIndex (1,7,8),true,(112811/1000000)⟩, ⟨areaIndex (1,2,5),true,(10769/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[108, 12, 132, 4, 157, 156, 155],⟨areaIndex (0,1,7),true,(6461/62500)⟩⟩, .regular ⟨.polynomial 21,[2, 3, 129],⟨areaIndex (1,2,8),true,(329641/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[144, 130, 127, 3, 104, 134, 90],⟨areaIndex (2,3,7),true,(127811/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 143, 0],⟨areaIndex (1,2,3),true,(344637/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(344637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[117, 124, 150, 5, 162, 3, 148],⟨areaIndex (1,2,7),true,(123827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[114, 18, 138, 3, 1, 147, 144],⟨areaIndex (1,5,7),true,(270169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[121, 131, 154, 156, 6, 147, 0],⟨areaIndex (1,7,8),true,(112817/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 0, 136],⟨areaIndex (1,2,8),true,(82411/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(82411/250000)⟩, ⟨areaIndex (1,7,8),true,(112817/1000000)⟩, ⟨areaIndex (1,5,7),true,(270169/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123827/1000000)⟩, ⟨areaIndex (1,2,5),true,(344637/1000000)⟩, ⟨areaIndex (1,2,3),true,(344637/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(127811/1000000)⟩, ⟨areaIndex (1,2,8),true,(329641/1000000)⟩, ⟨areaIndex (0,1,7),true,(6461/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(82411/250000)⟩, ⟨areaIndex (1,7,8),true,(112817/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhStage0
