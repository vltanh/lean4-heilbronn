module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(71557/250000)), ((99767/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(71557/250000)), ((121717/200000),(321717/400000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(196859/250000)), ((212863/1000000),(570577/1000000)), ((352143/500000),(907/1000)), ((111057/200000),(833761/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,3,8),false,(146667996527/500000000000)⟩, ⟨areaIndex (2,3,4),false,(42887149/50000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(83369026231/100000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(124807214697/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(1368859/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(1368859/2000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(18798656079/100000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(16630973769/100000000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(138773065131/400000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(3652708931/20000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(41336194291/100000000000)⟩, ⟨areaIndex (1,4,8),true,(209029/500000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(37991410033/62500000000)⟩, ⟨areaIndex (1,3,4),true,(178443/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(108631661739/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(63966708149/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(75405391547/250000000000)⟩, ⟨areaIndex (0,2,4),true,(36171897249/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(36239557933/100000000000)⟩, ⟨areaIndex (0,1,8),true,(32609940277/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (146667996527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (42887149/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (83369026231/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (124807214697/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1368859/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1368859/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (18798656079/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (16630973769/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (138773065131/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (3652708931/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (41336194291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (209029/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (37991410033/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (108631661739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (75405391547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36239557933/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[(3,5,7),(0,3,5)]), ((-1023/1000),[(3,5,7)]), ((-1023/1000),[(0,3,7)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,4,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,3,5),(3,5,7)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .six 2 4 0 3 5 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 4 1 2 3 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 3 4 5 7 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 35, 10],⟨areaIndex (0,5,9),true,(294631/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 30, 16],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 23, 26, 24, 3],⟨areaIndex (2,5,7),true,(11881/125000)⟩⟩, .regular ⟨.polynomial 3,[49, 17, 42, 34, 12],⟨areaIndex (1,3,8),true,(21173/200000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 18, 43, 29, 13],⟨areaIndex (2,3,8),true,(71771/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 19, 1, 21, 8],⟨areaIndex (3,4,8),true,(100741/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 20, 45, 25, 6],⟨areaIndex (0,5,8),true,(205619/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 53, 42, 38, 6, 37, 9],⟨areaIndex (0,5,7),true,(4433/31250)⟩⟩,
   .regular ⟨.polynomial 8,[29, 4, 26, 40, 28, 38, 15],⟨areaIndex (4,7,8),true,(147223/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 5, 27, 40, 28, 39, 16],⟨areaIndex (5,7,8),true,(71223/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 28, 4, 44, 6, 31, 8],⟨areaIndex (2,3,7),true,(24169/200000)⟩⟩, .regular ⟨.polynomial 11,[50, 4, 25],⟨areaIndex (0,3,5),true,(391619/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(391619/1000000)⟩, ⟨areaIndex (2,3,7),true,(24169/200000)⟩, ⟨areaIndex (5,7,8),true,(71223/500000)⟩,
   ⟨areaIndex (4,7,8),true,(147223/1000000)⟩, ⟨areaIndex (0,5,7),true,(4433/31250)⟩, ⟨areaIndex (0,5,8),true,(205619/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100741/1000000)⟩, ⟨areaIndex (2,3,8),true,(71771/500000)⟩, ⟨areaIndex (1,3,8),true,(21173/200000)⟩,
   ⟨areaIndex (2,5,7),true,(11881/125000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,5,9),true,(294631/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 42, 1],⟨areaIndex (1,2,3),true,(61369/200000)⟩⟩, .regular ⟨.polynomial 13,[9, 40, 27],⟨areaIndex (1,3,5),true,(306113/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 32, 5],⟨areaIndex (2,4,8),true,(333223/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 28, 5],⟨areaIndex (3,5,7),true,(164223/500000)⟩⟩,
   .support 16 ⟨areaIndex (3,5,7), areaIndex (0,3,5), areaIndex (0,3,7), (1023/1000)⟩ [0, 25] ⟨areaIndex (0,3,7),true,(108701/1000000)⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(61369/200000)⟩⟩,
   .regular ⟨.polynomial 17,[23],⟨areaIndex (1,2,3),false,(624037/1000000)⟩⟩, .regular ⟨.polynomial 18,[35],⟨areaIndex (2,3,5),false,(833691/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 19,[47],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[44],⟨areaIndex (2,3,4),false,(163473/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[32, 37, 16, 62, 69, 9],⟨areaIndex (1,3,8),true,(53229/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(53229/500000)⟩, ⟨areaIndex (2,3,4),false,(163473/200000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(833691/1000000)⟩, ⟨areaIndex (1,2,3),false,(624037/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(61369/200000)⟩, ⟨areaIndex (0,3,7),true,(108701/1000000)⟩, ⟨areaIndex (3,5,7),true,(164223/500000)⟩,
   ⟨areaIndex (2,4,8),true,(333223/1000000)⟩, ⟨areaIndex (1,3,5),true,(306113/500000)⟩, ⟨areaIndex (1,2,3),true,(61369/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[33, 38, 17, 63, 65, 1, 46],⟨areaIndex (2,4,8),false,(65159/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[33, 35, 60, 17, 72, 7, 58],⟨areaIndex (1,2,7),true,(122057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[7, 15, 56, 0, 69, 66, 65],⟨areaIndex (0,7,8),true,(131341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[31, 21, 55, 3, 71, 15, 65],⟨areaIndex (0,5,8),true,(116297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,5, true⟩,[31, 42, 55, 4, 31],⟨areaIndex (3,5,8),false,(313871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[9, 43, 48, 24, 55, 45],⟨areaIndex (3,4,8),true,(106051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 21, 48, 51, 71, 70],⟨areaIndex (0,2,7),true,(59173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[6, 22, 49, 52, 57, 26],⟨areaIndex (2,3,7),true,(5977/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[7, 23, 50, 53, 12, 48, 3],⟨areaIndex (3,5,7),false,(562541/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 16, 1],⟨areaIndex (0,2,3),true,(47059/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 7, 52],⟨areaIndex (0,2,8),true,(342687/1000000)⟩⟩, .regular ⟨.polynomial 22,[74, 72, 5],⟨areaIndex (0,3,4),true,(129721/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(129721/250000)⟩, ⟨areaIndex (0,2,8),true,(342687/1000000)⟩, ⟨areaIndex (0,2,3),true,(47059/125000)⟩,
   ⟨areaIndex (3,5,7),false,(562541/1000000)⟩, ⟨areaIndex (2,3,7),true,(5977/40000)⟩, ⟨areaIndex (0,2,7),true,(59173/500000)⟩,
   ⟨areaIndex (3,4,8),true,(106051/1000000)⟩, ⟨areaIndex (3,5,8),false,(313871/1000000)⟩, ⟨areaIndex (0,5,8),true,(116297/500000)⟩,
   ⟨areaIndex (0,7,8),true,(131341/1000000)⟩, ⟨areaIndex (1,2,7),true,(122057/1000000)⟩, ⟨areaIndex (2,4,8),false,(65159/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[75, 8, 50],⟨areaIndex (0,3,5),true,(209297/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 67, 5],⟨areaIndex (1,2,3),true,(182241/500000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 65, 52],⟨areaIndex (1,3,5),true,(612819/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 52, 30],⟨areaIndex (3,4,7),true,(173137/500000)⟩⟩,
   .regular ⟨.polynomial 27,[81, 58, 5, 61, 15],⟨areaIndex (0,2,7),true,(15709/125000)⟩⟩, .regular ⟨.polynomial 2,[66, 62, 9, 63, 18],⟨areaIndex (2,5,7),true,(112351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[88, 2, 6, 72, 46],⟨areaIndex (0,3,7),true,(120267/1000000)⟩⟩, .regular ⟨.polynomial 3,[89, 57, 82, 4, 52],⟨areaIndex (1,3,8),true,(106539/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 58, 83, 69, 53],⟨areaIndex (2,3,8),true,(29091/200000)⟩⟩, .regular ⟨.polynomial 29,[71, 59, 0, 61, 25],⟨areaIndex (3,4,8),true,(106433/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[90, 71, 9, 28, 49],⟨areaIndex (0,2,5),true,(231483/1000000)⟩⟩, .regular ⟨.polynomial 31,[91, 63, 85, 8, 56],⟨areaIndex (1,4,5),true,(105867/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(105867/1000000)⟩, ⟨areaIndex (0,2,5),true,(231483/1000000)⟩, ⟨areaIndex (3,4,8),true,(106433/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29091/200000)⟩, ⟨areaIndex (1,3,8),true,(106539/1000000)⟩, ⟨areaIndex (0,3,7),true,(120267/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(112351/1000000)⟩, ⟨areaIndex (0,2,7),true,(15709/125000)⟩, ⟨areaIndex (3,4,7),true,(173137/500000)⟩,
   ⟨areaIndex (1,3,5),true,(612819/1000000)⟩, ⟨areaIndex (1,2,3),true,(182241/500000)⟩, ⟨areaIndex (0,3,5),true,(209297/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[69, 4, 66, 80, 33, 78, 29],⟨areaIndex (4,7,8),true,(17191/100000)⟩⟩, .regular ⟨.polynomial 9,[7, 5, 67, 10, 68, 79, 30],⟨areaIndex (5,7,8),true,(40553/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 7, 18],⟨areaIndex (0,2,3),true,(98841/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 24, 69],⟨areaIndex (0,2,8),true,(350013/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 79, 66],⟨areaIndex (1,3,5),true,(6129/10000)⟩⟩, .regular ⟨.polynomial 14,[74, 71, 4],⟨areaIndex (2,4,8),true,(35791/100000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 72, 4],⟨areaIndex (2,5,8),true,(367563/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 68, 6],⟨areaIndex (3,4,7),true,(371343/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (1023/1000)⟩ [19, 23] ⟨areaIndex (0,5,7),true,(188411/1000000)⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (1,2,5),true,(182241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[67, 72, 30, 97, 104, 5],⟨areaIndex (1,3,8),true,(2131/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[68, 73, 31, 98, 8, 84],⟨areaIndex (2,3,8),true,(74011/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(74011/500000)⟩, ⟨areaIndex (1,3,8),true,(2131/20000)⟩, ⟨areaIndex (1,2,5),true,(182241/500000)⟩,
   ⟨areaIndex (0,5,7),true,(188411/1000000)⟩, ⟨areaIndex (3,4,7),true,(371343/1000000)⟩, ⟨areaIndex (2,5,8),true,(367563/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35791/100000)⟩, ⟨areaIndex (1,3,5),true,(6129/10000)⟩, ⟨areaIndex (0,2,8),true,(350013/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(98841/250000)⟩, ⟨areaIndex (5,7,8),true,(40553/250000)⟩, ⟨areaIndex (4,7,8),true,(17191/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[68, 70, 95, 3, 107, 2, 93],⟨areaIndex (1,2,7),true,(4059/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 29, 91, 0, 104, 9, 100],⟨areaIndex (0,7,8),true,(140267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[39, 6, 83, 30, 109, 108, 107],⟨areaIndex (0,1,7),true,(3257/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[40, 7, 84, 31, 5, 10, 15],⟨areaIndex (1,5,7),true,(5621/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[41, 8, 85, 32, 44, 80],⟨areaIndex (3,5,7),false,(556021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[42, 19, 11, 5, 18, 28, 103],⟨areaIndex (0,5,8),true,(63401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[46, 80, 11, 6, 92, 82],⟨areaIndex (3,4,8),true,(21389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[42, 18, 85, 88, 108, 15],⟨areaIndex (0,2,7),true,(126979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[43, 19, 86, 89, 94, 8],⟨areaIndex (2,3,7),true,(9389/62500)⟩⟩, .regular ⟨.polynomial 20,[1, 26, 0],⟨areaIndex (0,2,3),true,(39747/100000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 8, 88],⟨areaIndex (0,2,8),true,(180123/500000)⟩⟩, .regular ⟨.polynomial 22,[110, 108, 4],⟨areaIndex (0,3,4),true,(259889/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(259889/500000)⟩, ⟨areaIndex (0,2,8),true,(180123/500000)⟩, ⟨areaIndex (0,2,3),true,(39747/100000)⟩,
   ⟨areaIndex (2,3,7),true,(9389/62500)⟩, ⟨areaIndex (0,2,7),true,(126979/1000000)⟩, ⟨areaIndex (3,4,8),true,(21389/200000)⟩,
   ⟨areaIndex (0,5,8),true,(63401/250000)⟩, ⟨areaIndex (3,5,7),false,(556021/1000000)⟩, ⟨areaIndex (1,5,7),true,(5621/20000)⟩,
   ⟨areaIndex (0,1,7),true,(3257/31250)⟩, ⟨areaIndex (0,7,8),true,(140267/1000000)⟩, ⟨areaIndex (1,2,7),true,(4059/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[111, 6, 86],⟨areaIndex (0,3,5),true,(109901/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 103, 4],⟨areaIndex (1,2,3),true,(46639/125000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 101, 88],⟨areaIndex (1,3,5),true,(612911/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 88, 26],⟨areaIndex (3,4,7),true,(74371/200000)⟩⟩,
   .regular ⟨.polynomial 27,[117, 94, 5, 97, 51],⟨areaIndex (0,2,7),true,(25761/200000)⟩⟩, .regular ⟨.polynomial 2,[102, 98, 8, 99, 54],⟨areaIndex (2,5,7),true,(11253/100000)⟩⟩,
   .regular ⟨.polynomial 28,[124, 2, 6, 108, 82],⟨areaIndex (0,3,7),true,(125259/1000000)⟩⟩, .regular ⟨.polynomial 3,[125, 93, 118, 4, 88],⟨areaIndex (1,3,8),true,(106551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 94, 119, 105, 89],⟨areaIndex (2,3,8),true,(37077/250000)⟩⟩, .regular ⟨.polynomial 29,[107, 95, 0, 97, 61],⟨areaIndex (3,4,8),true,(53501/500000)⟩⟩,
   .regular ⟨.polynomial 30,[126, 107, 9, 24, 85],⟨areaIndex (0,2,5),true,(33701/125000)⟩⟩, .regular ⟨.polynomial 31,[127, 99, 121, 8, 92],⟨areaIndex (1,4,5),true,(2647/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(2647/25000)⟩, ⟨areaIndex (0,2,5),true,(33701/125000)⟩, ⟨areaIndex (3,4,8),true,(53501/500000)⟩,
   ⟨areaIndex (2,3,8),true,(37077/250000)⟩, ⟨areaIndex (1,3,8),true,(106551/1000000)⟩, ⟨areaIndex (0,3,7),true,(125259/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(11253/100000)⟩, ⟨areaIndex (0,2,7),true,(25761/200000)⟩, ⟨areaIndex (3,4,7),true,(74371/200000)⟩,
   ⟨areaIndex (1,3,5),true,(612911/1000000)⟩, ⟨areaIndex (1,2,3),true,(46639/125000)⟩, ⟨areaIndex (0,3,5),true,(109901/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[105, 4, 102, 116, 30, 114, 65],⟨areaIndex (4,7,8),true,(175591/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 5, 103, 10, 30, 115, 66],⟨areaIndex (5,7,8),true,(165333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 32, 100, 127, 125, 108, 63],⟨areaIndex (0,5,8),true,(254431/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 8, 18],⟨areaIndex (0,2,3),true,(6317/15625)⟩⟩,
   .regular ⟨.polynomial 33,[11, 26, 106],⟨areaIndex (0,2,8),true,(45259/125000)⟩⟩, .regular ⟨.polynomial 11,[128, 2, 103],⟨areaIndex (0,3,5),true,(440431/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 117, 104],⟨areaIndex (1,3,5),true,(38307/62500)⟩⟩, .regular ⟨.polynomial 14,[112, 109, 6],⟨areaIndex (2,4,8),true,(361591/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 110, 6],⟨areaIndex (2,5,8),true,(370863/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 106, 8],⟨areaIndex (3,4,7),true,(375593/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (1023/1000)⟩ [4, 29] ⟨areaIndex (0,5,7),true,(201047/1000000)⟩, .regular ⟨.polynomial 17,[21],⟨areaIndex (1,2,5),true,(46639/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(46639/125000)⟩, ⟨areaIndex (0,5,7),true,(201047/1000000)⟩, ⟨areaIndex (3,4,7),true,(375593/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(370863/1000000)⟩, ⟨areaIndex (2,4,8),true,(361591/1000000)⟩, ⟨areaIndex (1,3,5),true,(38307/62500)⟩,
   ⟨areaIndex (0,3,5),true,(440431/1000000)⟩, ⟨areaIndex (0,2,8),true,(45259/125000)⟩, ⟨areaIndex (0,2,3),true,(6317/15625)⟩,
   ⟨areaIndex (0,5,8),true,(254431/1000000)⟩, ⟨areaIndex (5,7,8),true,(165333/1000000)⟩, ⟨areaIndex (4,7,8),true,(175591/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[105, 110, 9, 135, 33, 126, 32],⟨areaIndex (1,7,8),true,(120077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[106, 111, 10, 136, 9, 122],⟨areaIndex (2,3,8),true,(74617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[106, 108, 133, 3, 145, 2, 131],⟨areaIndex (1,2,7),true,(131061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 30, 129, 0, 142, 10, 138],⟨areaIndex (0,7,8),true,(4441/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[77, 6, 121, 31, 147, 146, 145],⟨areaIndex (0,1,7),true,(26059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[78, 7, 122, 32, 5, 10, 17],⟨areaIndex (1,5,7),true,(286367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[79, 20, 10, 4, 19, 12, 140],⟨areaIndex (0,5,8),true,(134909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[83, 117, 10, 5, 129, 119],⟨areaIndex (3,4,8),true,(107187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[79, 19, 122, 125, 145, 15],⟨areaIndex (0,2,7),true,(129131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[80, 20, 123, 126, 131, 7],⟨areaIndex (2,3,7),true,(150441/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 27, 0],⟨areaIndex (0,2,3),true,(404831/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 7, 125],⟨areaIndex (0,2,8),true,(364243/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(364243/1000000)⟩, ⟨areaIndex (0,2,3),true,(404831/1000000)⟩, ⟨areaIndex (2,3,7),true,(150441/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(129131/1000000)⟩, ⟨areaIndex (3,4,8),true,(107187/1000000)⟩, ⟨areaIndex (0,5,8),true,(134909/500000)⟩,
   ⟨areaIndex (1,5,7),true,(286367/1000000)⟩, ⟨areaIndex (0,1,7),true,(26059/250000)⟩, ⟨areaIndex (0,7,8),true,(4441/31250)⟩,
   ⟨areaIndex (1,2,7),true,(131061/1000000)⟩, ⟨areaIndex (2,3,8),true,(74617/500000)⟩, ⟨areaIndex (1,7,8),true,(120077/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[147, 145, 4],⟨areaIndex (0,3,4),true,(26001/50000)⟩⟩, .regular ⟨.polynomial 23,[148, 6, 123],⟨areaIndex (0,3,5),true,(227909/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 140, 4],⟨areaIndex (1,2,3),true,(187251/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 14, 129],⟨areaIndex (1,2,8),true,(172069/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 125, 27],⟨areaIndex (3,4,7),true,(187889/500000)⟩⟩, .regular ⟨.polynomial 27,[154, 131, 5, 134, 88],⟨areaIndex (0,2,7),true,(64759/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 136, 18, 140, 94],⟨areaIndex (1,2,4),true,(78527/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 133, 3, 136, 90],⟨areaIndex (1,2,7),true,(131447/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[141, 137, 10, 138, 93],⟨areaIndex (2,5,7),true,(56289/500000)⟩⟩, .regular ⟨.polynomial 28,[163, 4, 8, 147, 121],⟨areaIndex (0,3,7),true,(25207/200000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 132, 157, 143, 127],⟨areaIndex (2,3,8),true,(37327/250000)⟩⟩, .regular ⟨.polynomial 29,[145, 133, 0, 135, 99],⟨areaIndex (3,4,8),true,(53601/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53601/500000)⟩, ⟨areaIndex (2,3,8),true,(37327/250000)⟩, ⟨areaIndex (0,3,7),true,(25207/200000)⟩,
   ⟨areaIndex (2,5,7),true,(56289/500000)⟩, ⟨areaIndex (1,2,7),true,(131447/1000000)⟩, ⟨areaIndex (1,2,4),true,(78527/200000)⟩,
   ⟨areaIndex (0,2,7),true,(64759/500000)⟩, ⟨areaIndex (3,4,7),true,(187889/500000)⟩, ⟨areaIndex (1,2,8),true,(172069/500000)⟩,
   ⟨areaIndex (1,2,3),true,(187251/500000)⟩, ⟨areaIndex (0,3,5),true,(227909/500000)⟩, ⟨areaIndex (0,3,4),true,(26001/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[164, 145, 10, 24, 123],⟨areaIndex (0,2,5),true,(56283/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 159, 146, 166, 25, 12, 124],⟨areaIndex (0,2,4),true,(90623/250000)⟩⟩,
   .regular ⟨.polynomial 8,[143, 42, 140, 154, 30, 152, 103],⟨areaIndex (4,7,8),true,(8807/50000)⟩⟩, .regular ⟨.polynomial 9,[6, 43, 141, 32, 30, 153, 104],⟨areaIndex (5,7,8),true,(165833/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 6, 18],⟨areaIndex (0,2,3),true,(202997/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 25, 143],⟨areaIndex (0,2,8),true,(36463/100000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 156, 20],⟨areaIndex (1,2,3),true,(46861/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 30, 145],⟨areaIndex (1,2,8),true,(86131/250000)⟩⟩,
   .regular ⟨.polynomial 14,[149, 146, 5],⟨areaIndex (2,4,8),true,(18107/50000)⟩⟩, .regular ⟨.polynomial 34,[12, 147, 5],⟨areaIndex (2,5,8),true,(371411/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 143, 7],⟨areaIndex (3,4,7),true,(188171/500000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(46861/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(46861/125000)⟩, ⟨areaIndex (3,4,7),true,(188171/500000)⟩, ⟨areaIndex (2,5,8),true,(371411/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18107/50000)⟩, ⟨areaIndex (1,2,8),true,(86131/250000)⟩, ⟨areaIndex (1,2,3),true,(46861/125000)⟩,
   ⟨areaIndex (0,2,8),true,(36463/100000)⟩, ⟨areaIndex (0,2,3),true,(202997/500000)⟩, ⟨areaIndex (5,7,8),true,(165833/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(8807/50000)⟩, ⟨areaIndex (0,2,4),true,(90623/250000)⟩, ⟨areaIndex (0,2,5),true,(56283/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[141, 146, 29, 171, 31, 162, 30],⟨areaIndex (1,7,8),true,(120801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[142, 147, 30, 172, 8, 158],⟨areaIndex (2,3,8),true,(74733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[143, 148, 31, 173, 12, 111, 156],⟨areaIndex (2,4,8),false,(521167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[116, 29, 165, 19, 178, 9, 174],⟨areaIndex (0,7,8),true,(71253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[113, 5, 157, 30, 183, 182, 181],⟨areaIndex (0,1,7),true,(1303/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[114, 6, 158, 31, 5, 46, 53],⟨areaIndex (1,5,7),true,(28743/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[115, 18, 9, 4, 17, 28, 176],⟨areaIndex (0,5,8),true,(278461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[119, 153, 9, 5, 165, 155],⟨areaIndex (3,4,8),true,(107233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 17, 158, 161, 18, 14],⟨areaIndex (0,2,7),true,(129751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[6, 18, 159, 162, 26, 13],⟨areaIndex (1,2,7),true,(65771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 19, 160, 163, 168, 8],⟨areaIndex (2,3,7),true,(9407/62500)⟩⟩, .regular ⟨.polynomial 20,[2, 25, 0],⟨areaIndex (0,2,3),true,(203149/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(203149/500000)⟩, ⟨areaIndex (2,3,7),true,(9407/62500)⟩, ⟨areaIndex (1,2,7),true,(65771/500000)⟩,
   ⟨areaIndex (0,2,7),true,(129751/1000000)⟩, ⟨areaIndex (3,4,8),true,(107233/1000000)⟩, ⟨areaIndex (0,5,8),true,(278461/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28743/100000)⟩, ⟨areaIndex (0,1,7),true,(1303/12500)⟩, ⟨areaIndex (0,7,8),true,(71253/500000)⟩,
   ⟨areaIndex (2,4,8),false,(521167/1000000)⟩, ⟨areaIndex (2,3,8),true,(74733/500000)⟩, ⟨areaIndex (1,7,8),true,(120801/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[3, 8, 162],⟨areaIndex (0,2,8),true,(365257/1000000)⟩⟩, .regular ⟨.polynomial 22,[184, 182, 5],⟨areaIndex (0,3,4),true,(260033/500000)⟩⟩,
   .regular ⟨.polynomial 23,[185, 7, 160],⟨areaIndex (0,3,5),true,(464461/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 177, 4],⟨areaIndex (1,2,3),true,(187527/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 15, 166],⟨areaIndex (1,2,8),true,(345343/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 162, 26],⟨areaIndex (3,4,7),true,(376373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 168, 5, 171, 15],⟨areaIndex (0,2,7),true,(129863/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 173, 19, 177, 131],⟨areaIndex (1,2,4),true,(78847/200000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 170, 3, 173, 17],⟨areaIndex (1,2,7),true,(65987/500000)⟩⟩, .regular ⟨.polynomial 2,[178, 174, 10, 175, 130],⟨areaIndex (2,5,7),true,(56297/500000)⟩⟩,
   .regular ⟨.polynomial 28,[200, 4, 8, 184, 158],⟨areaIndex (0,3,7),true,(63077/500000)⟩⟩, .regular ⟨.polynomial 4,[11, 169, 194, 180, 164],⟨areaIndex (2,3,8),true,(37377/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(37377/250000)⟩, ⟨areaIndex (0,3,7),true,(63077/500000)⟩, ⟨areaIndex (2,5,7),true,(56297/500000)⟩,
   ⟨areaIndex (1,2,7),true,(65987/500000)⟩, ⟨areaIndex (1,2,4),true,(78847/200000)⟩, ⟨areaIndex (0,2,7),true,(129863/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(376373/1000000)⟩, ⟨areaIndex (1,2,8),true,(345343/1000000)⟩, ⟨areaIndex (1,2,3),true,(187527/500000)⟩,
   ⟨areaIndex (0,3,5),true,(464461/1000000)⟩, ⟨areaIndex (0,3,4),true,(260033/500000)⟩, ⟨areaIndex (0,2,8),true,(365257/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[182, 170, 0, 172, 136],⟨areaIndex (3,4,8),true,(107241/1000000)⟩⟩, .regular ⟨.polynomial 30,[201, 182, 10, 25, 160],⟨areaIndex (0,2,5),true,(4473/15625)⟩⟩,
   .regular ⟨.polynomial 41,[10, 196, 183, 203, 26, 12, 161],⟨areaIndex (0,2,4),true,(181841/500000)⟩⟩, .regular ⟨.polynomial 8,[180, 79, 177, 191, 30, 189, 140],⟨areaIndex (4,7,8),true,(88111/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 80, 178, 69, 30, 190, 141],⟨areaIndex (5,7,8),true,(82959/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 6, 18],⟨areaIndex (0,2,3),true,(406529/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 26, 180],⟨areaIndex (0,2,8),true,(365369/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 193, 20],⟨areaIndex (1,2,3),true,(187743/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 31, 182],⟨areaIndex (1,2,8),true,(13831/40000)⟩⟩, .regular ⟨.polynomial 14,[186, 183, 5],⟨areaIndex (2,4,8),true,(181111/500000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 184, 5],⟨areaIndex (2,5,8),true,(46439/125000)⟩⟩, .regular ⟨.polynomial 35,[10, 180, 7],⟨areaIndex (3,4,7),true,(376463/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(376463/1000000)⟩, ⟨areaIndex (2,5,8),true,(46439/125000)⟩, ⟨areaIndex (2,4,8),true,(181111/500000)⟩,
   ⟨areaIndex (1,2,8),true,(13831/40000)⟩, ⟨areaIndex (1,2,3),true,(187743/500000)⟩, ⟨areaIndex (0,2,8),true,(365369/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(406529/1000000)⟩, ⟨areaIndex (5,7,8),true,(82959/500000)⟩, ⟨areaIndex (4,7,8),true,(88111/500000)⟩,
   ⟨areaIndex (0,2,4),true,(181841/500000)⟩, ⟨areaIndex (0,2,5),true,(4473/15625)⟩, ⟨areaIndex (3,4,8),true,(107241/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(187743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[178, 183, 30, 208, 32, 199, 31],⟨areaIndex (1,7,8),true,(60473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[179, 184, 31, 209, 8, 195],⟨areaIndex (2,3,8),true,(149539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[180, 185, 32, 210, 12, 148, 193],⟨areaIndex (2,4,8),false,(260503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[153, 29, 202, 19, 215, 9, 211],⟨areaIndex (0,7,8),true,(142621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[150, 5, 194, 30, 220, 219, 218],⟨areaIndex (0,1,7),true,(104241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[151, 6, 195, 31, 5, 83, 90],⟨areaIndex (1,5,7),true,(57549/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[152, 18, 9, 4, 17, 28, 213],⟨areaIndex (0,5,8),true,(282973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[156, 190, 9, 5, 202, 192],⟨areaIndex (3,4,8),true,(6703/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 17, 195, 198, 18, 14],⟨areaIndex (0,2,7),true,(16267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[6, 18, 196, 199, 26, 13],⟨areaIndex (1,2,7),true,(33023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 19, 197, 200, 205, 8],⟨areaIndex (2,3,7),true,(37643/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37643/250000)⟩, ⟨areaIndex (1,2,7),true,(33023/250000)⟩, ⟨areaIndex (0,2,7),true,(16267/125000)⟩,
   ⟨areaIndex (3,4,8),true,(6703/62500)⟩, ⟨areaIndex (0,5,8),true,(282973/1000000)⟩, ⟨areaIndex (1,5,7),true,(57549/200000)⟩,
   ⟨areaIndex (0,1,7),true,(104241/1000000)⟩, ⟨areaIndex (0,7,8),true,(142621/1000000)⟩, ⟨areaIndex (2,4,8),false,(260503/500000)⟩,
   ⟨areaIndex (2,3,8),true,(149539/1000000)⟩, ⟨areaIndex (1,7,8),true,(60473/500000)⟩, ⟨areaIndex (1,2,5),true,(187743/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[2, 25, 0],⟨areaIndex (0,2,3),true,(203431/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 8, 199],⟨areaIndex (0,2,8),true,(365757/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[221, 219, 5],⟨areaIndex (0,3,4),true,(520081/1000000)⟩⟩, .regular ⟨.polynomial 23,[222, 7, 197],⟨areaIndex (0,3,5),true,(468973/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 214, 4],⟨areaIndex (1,2,3),true,(23479/62500)⟩⟩, .regular ⟨.polynomial 38,[6, 15, 203],⟨areaIndex (1,2,8),true,(173019/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 199, 26],⟨areaIndex (3,4,7),true,(37647/100000)⟩⟩, .regular ⟨.polynomial 27,[28, 205, 5, 208, 15],⟨areaIndex (0,2,7),true,(26041/200000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 210, 19, 214, 168],⟨areaIndex (1,2,4),true,(197433/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 207, 3, 210, 17],⟨areaIndex (1,2,7),true,(132251/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[215, 211, 10, 212, 167],⟨areaIndex (2,5,7),true,(112607/1000000)⟩⟩, .regular ⟨.polynomial 28,[237, 4, 8, 221, 195],⟨areaIndex (0,3,7),true,(63087/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(63087/500000)⟩, ⟨areaIndex (2,5,7),true,(112607/1000000)⟩, ⟨areaIndex (1,2,7),true,(132251/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(197433/500000)⟩, ⟨areaIndex (0,2,7),true,(26041/200000)⟩, ⟨areaIndex (3,4,7),true,(37647/100000)⟩,
   ⟨areaIndex (1,2,8),true,(173019/500000)⟩, ⟨areaIndex (1,2,3),true,(23479/62500)⟩, ⟨areaIndex (0,3,5),true,(468973/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(520081/1000000)⟩, ⟨areaIndex (0,2,8),true,(365757/1000000)⟩, ⟨areaIndex (0,2,3),true,(203431/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[11, 206, 231, 217, 201],⟨areaIndex (2,3,8),true,(9349/62500)⟩⟩, .regular ⟨.polynomial 29,[219, 207, 0, 209, 173],⟨areaIndex (3,4,8),true,(107257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[238, 219, 10, 25, 197],⟨areaIndex (0,2,5),true,(144319/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 233, 220, 240, 26, 12, 198],⟨areaIndex (0,2,4),true,(36413/100000)⟩⟩,
   .regular ⟨.polynomial 8,[217, 116, 214, 228, 30, 226, 177],⟨areaIndex (4,7,8),true,(88117/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 117, 215, 106, 30, 227, 178],⟨areaIndex (5,7,8),true,(33187/200000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 6, 18],⟨areaIndex (0,2,3),true,(406951/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 26, 217],⟨areaIndex (0,2,8),true,(182913/500000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 230, 20],⟨areaIndex (1,2,3),true,(375823/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 31, 219],⟨areaIndex (1,2,8),true,(346197/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[223, 220, 5],⟨areaIndex (2,4,8),true,(181117/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 221, 5],⟨areaIndex (2,5,8),true,(185771/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(185771/500000)⟩, ⟨areaIndex (2,4,8),true,(181117/500000)⟩, ⟨areaIndex (1,2,8),true,(346197/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(375823/1000000)⟩, ⟨areaIndex (0,2,8),true,(182913/500000)⟩, ⟨areaIndex (0,2,3),true,(406951/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(33187/200000)⟩, ⟨areaIndex (4,7,8),true,(88117/500000)⟩, ⟨areaIndex (0,2,4),true,(36413/100000)⟩,
   ⟨areaIndex (0,2,5),true,(144319/500000)⟩, ⟨areaIndex (3,4,8),true,(107257/1000000)⟩, ⟨areaIndex (2,3,8),true,(9349/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[10, 217, 7],⟨areaIndex (3,4,7),true,(376491/1000000)⟩⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(375823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[215, 220, 30, 245, 32, 236, 31],⟨areaIndex (1,7,8),true,(120989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[216, 221, 31, 246, 8, 232],⟨areaIndex (2,3,8),true,(37399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[217, 222, 32, 247, 12, 185, 230],⟨areaIndex (2,4,8),false,(104189/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[190, 29, 239, 19, 252, 9, 248],⟨areaIndex (0,7,8),true,(35673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[187, 5, 231, 30, 257, 256, 255],⟨areaIndex (0,1,7),true,(52121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[188, 6, 232, 31, 5, 120, 127],⟨areaIndex (1,5,7),true,(28791/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[189, 18, 9, 4, 17, 28, 250],⟨areaIndex (0,5,8),true,(285293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[193, 227, 9, 5, 239, 229],⟨areaIndex (3,4,8),true,(107259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[5, 17, 232, 235, 18, 14],⟨areaIndex (0,2,7),true,(130313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[6, 18, 233, 236, 26, 13],⟨areaIndex (1,2,7),true,(26459/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(26459/200000)⟩, ⟨areaIndex (0,2,7),true,(130313/1000000)⟩, ⟨areaIndex (3,4,8),true,(107259/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(285293/1000000)⟩, ⟨areaIndex (1,5,7),true,(28791/100000)⟩, ⟨areaIndex (0,1,7),true,(52121/500000)⟩,
   ⟨areaIndex (0,7,8),true,(35673/250000)⟩, ⟨areaIndex (2,4,8),false,(104189/200000)⟩, ⟨areaIndex (2,3,8),true,(37399/250000)⟩,
   ⟨areaIndex (1,7,8),true,(120989/1000000)⟩, ⟨areaIndex (1,2,5),true,(375823/1000000)⟩, ⟨areaIndex (3,4,7),true,(376491/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 19, 234, 237, 242, 8],⟨areaIndex (2,3,7),true,(753/5000)⟩⟩, .regular ⟨.polynomial 20,[2, 25, 0],⟨areaIndex (0,2,3),true,(407087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 8, 236],⟨areaIndex (0,2,8),true,(73201/200000)⟩⟩, .regular ⟨.polynomial 22,[258, 256, 5],⟨areaIndex (0,3,4),true,(130023/250000)⟩⟩,
   .regular ⟨.polynomial 23,[259, 7, 234],⟨areaIndex (0,3,5),true,(471293/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 251, 4],⟨areaIndex (1,2,3),true,(75179/200000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 15, 240],⟨areaIndex (1,2,8),true,(86571/250000)⟩⟩, .regular ⟨.polynomial 26,[9, 236, 26],⟨areaIndex (3,4,7),true,(376493/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 242, 5, 245, 15],⟨areaIndex (0,2,7),true,(16293/125000)⟩⟩, .regular ⟨.polynomial 39,[3, 247, 19, 251, 205],⟨areaIndex (1,2,4),true,(395197/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 244, 3, 247, 17],⟨areaIndex (1,2,7),true,(13237/100000)⟩⟩, .regular ⟨.polynomial 2,[252, 248, 10, 249, 204],⟨areaIndex (2,5,7),true,(56307/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(56307/500000)⟩, ⟨areaIndex (1,2,7),true,(13237/100000)⟩, ⟨areaIndex (1,2,4),true,(395197/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16293/125000)⟩, ⟨areaIndex (3,4,7),true,(376493/1000000)⟩, ⟨areaIndex (1,2,8),true,(86571/250000)⟩,
   ⟨areaIndex (1,2,3),true,(75179/200000)⟩, ⟨areaIndex (0,3,5),true,(471293/1000000)⟩, ⟨areaIndex (0,3,4),true,(130023/250000)⟩,
   ⟨areaIndex (0,2,8),true,(73201/200000)⟩, ⟨areaIndex (0,2,3),true,(407087/1000000)⟩, ⟨areaIndex (2,3,7),true,(753/5000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[274, 4, 8, 258, 232],⟨areaIndex (0,3,7),true,(6309/50000)⟩⟩, .regular ⟨.polynomial 4,[11, 243, 268, 254, 238],⟨areaIndex (2,3,8),true,(29923/200000)⟩⟩,
   .regular ⟨.polynomial 29,[256, 244, 0, 246, 210],⟨areaIndex (3,4,8),true,(107263/1000000)⟩⟩, .regular ⟨.polynomial 30,[275, 256, 10, 25, 234],⟨areaIndex (0,2,5),true,(289873/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 270, 257, 277, 26, 12, 235],⟨areaIndex (0,2,4),true,(364371/1000000)⟩⟩, .regular ⟨.polynomial 8,[254, 153, 251, 265, 30, 263, 214],⟨areaIndex (4,7,8),true,(44059/250000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 154, 252, 143, 30, 264, 215],⟨areaIndex (5,7,8),true,(165941/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 6, 18],⟨areaIndex (0,2,3),true,(101781/250000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 26, 254],⟨areaIndex (0,2,8),true,(91509/250000)⟩⟩, .regular ⟨.polynomial 12,[10, 267, 20],⟨areaIndex (1,2,3),true,(37597/100000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 31, 256],⟨areaIndex (1,2,8),true,(346359/1000000)⟩⟩, .regular ⟨.polynomial 14,[260, 257, 5],⟨areaIndex (2,4,8),true,(90559/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(90559/250000)⟩, ⟨areaIndex (1,2,8),true,(346359/1000000)⟩, ⟨areaIndex (1,2,3),true,(37597/100000)⟩,
   ⟨areaIndex (0,2,8),true,(91509/250000)⟩, ⟨areaIndex (0,2,3),true,(101781/250000)⟩, ⟨areaIndex (5,7,8),true,(165941/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(44059/250000)⟩, ⟨areaIndex (0,2,4),true,(364371/1000000)⟩, ⟨areaIndex (0,2,5),true,(289873/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107263/1000000)⟩, ⟨areaIndex (2,3,8),true,(29923/200000)⟩, ⟨areaIndex (0,3,7),true,(6309/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[12, 258, 5],⟨areaIndex (2,5,8),true,(74311/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 254, 7],⟨areaIndex (3,4,7),true,(376499/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(37597/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[252, 257, 30, 282, 32, 273, 31],⟨areaIndex (1,7,8),true,(121011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[253, 258, 31, 283, 8, 269],⟨areaIndex (2,3,8),true,(7481/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[254, 259, 32, 284, 12, 222, 267],⟨areaIndex (2,4,8),false,(32557/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[227, 29, 276, 19, 289, 9, 285],⟨areaIndex (0,7,8),true,(5709/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[224, 5, 268, 30, 4, 156, 163],⟨areaIndex (1,5,7),true,(14399/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[225, 17, 8, 3, 16, 27, 286],⟨areaIndex (0,5,8),true,(57297/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[229, 263, 8, 4, 275, 265],⟨areaIndex (3,4,8),true,(1676/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[4, 16, 268, 271, 17, 13],⟨areaIndex (0,2,7),true,(130401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[5, 17, 269, 272, 25, 12],⟨areaIndex (1,2,7),true,(16549/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16549/125000)⟩, ⟨areaIndex (0,2,7),true,(130401/1000000)⟩, ⟨areaIndex (3,4,8),true,(1676/15625)⟩,
   ⟨areaIndex (0,5,8),true,(57297/200000)⟩, ⟨areaIndex (1,5,7),true,(14399/50000)⟩, ⟨areaIndex (0,7,8),true,(5709/40000)⟩,
   ⟨areaIndex (2,4,8),false,(32557/62500)⟩, ⟨areaIndex (2,3,8),true,(7481/50000)⟩, ⟨areaIndex (1,7,8),true,(121011/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(37597/100000)⟩, ⟨areaIndex (3,4,7),true,(376499/1000000)⟩, ⟨areaIndex (2,5,8),true,(74311/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[6, 18, 270, 273, 278, 7],⟨areaIndex (2,3,7),true,(75307/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 24, 0],⟨areaIndex (0,2,3),true,(81439/200000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 7, 272],⟨areaIndex (0,2,8),true,(183063/500000)⟩⟩, .regular ⟨.polynomial 22,[294, 292, 5],⟨areaIndex (0,3,4),true,(520097/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[295, 7, 270],⟨areaIndex (0,3,5),true,(94497/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 287, 4],⟨areaIndex (1,2,3),true,(188003/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 14, 276],⟨areaIndex (1,2,8),true,(346403/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 272, 25],⟨areaIndex (3,4,7),true,(753/2000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 278, 5, 281, 14],⟨areaIndex (0,2,7),true,(130417/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 283, 18, 287, 241],⟨areaIndex (1,2,4),true,(24709/62500)⟩⟩,
   .regular ⟨.polynomial 40,[0, 280, 3, 283, 16],⟨areaIndex (1,2,7),true,(66213/500000)⟩⟩, .regular ⟨.polynomial 28,[309, 3, 7, 293, 267],⟨areaIndex (0,3,7),true,(63091/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(63091/500000)⟩, ⟨areaIndex (1,2,7),true,(66213/500000)⟩, ⟨areaIndex (1,2,4),true,(24709/62500)⟩,
   ⟨areaIndex (0,2,7),true,(130417/1000000)⟩, ⟨areaIndex (3,4,7),true,(753/2000)⟩, ⟨areaIndex (1,2,8),true,(346403/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(188003/500000)⟩, ⟨areaIndex (0,3,5),true,(94497/200000)⟩, ⟨areaIndex (0,3,4),true,(520097/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(183063/500000)⟩, ⟨areaIndex (0,2,3),true,(81439/200000)⟩, ⟨areaIndex (2,3,7),true,(75307/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[10, 278, 303, 289, 273],⟨areaIndex (2,3,8),true,(149629/1000000)⟩⟩, .regular ⟨.polynomial 29,[291, 279, 0, 281, 245],⟨areaIndex (3,4,8),true,(53633/500000)⟩⟩,
   .regular ⟨.polynomial 30,[310, 291, 9, 23, 269],⟨areaIndex (0,2,5),true,(145247/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 305, 292, 312, 24, 11, 270],⟨areaIndex (0,2,4),true,(364477/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 4, 15],⟨areaIndex (0,2,3),true,(407213/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 22, 287],⟨areaIndex (0,2,8),true,(183071/500000)⟩⟩,
   .regular ⟨.polynomial 43,[309, 307, 4],⟨areaIndex (0,3,4),true,(520099/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 301, 18],⟨areaIndex (1,2,3),true,(9401/25000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 28, 290],⟨areaIndex (1,2,8),true,(346437/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 286, 39],⟨areaIndex (3,4,7),true,(188251/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(9401/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[284, 289, 26, 314, 64, 305, 27],⟨areaIndex (1,7,8),true,(121021/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(121021/1000000)⟩, ⟨areaIndex (1,2,5),true,(9401/25000)⟩, ⟨areaIndex (3,4,7),true,(188251/500000)⟩,
   ⟨areaIndex (1,2,8),true,(346437/1000000)⟩, ⟨areaIndex (1,2,3),true,(9401/25000)⟩, ⟨areaIndex (0,3,4),true,(520099/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(183071/500000)⟩, ⟨areaIndex (0,2,3),true,(407213/1000000)⟩, ⟨areaIndex (0,2,4),true,(364477/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(145247/500000)⟩, ⟨areaIndex (3,4,8),true,(53633/500000)⟩, ⟨areaIndex (2,3,8),true,(149629/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[285, 290, 27, 315, 7, 301],⟨areaIndex (2,3,8),true,(2338/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[286, 291, 28, 316, 9, 254, 299],⟨areaIndex (2,4,8),false,(260449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[259, 25, 308, 15, 321, 8, 317],⟨areaIndex (0,7,8),true,(71371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[256, 5, 300, 26, 4, 188, 195],⟨areaIndex (1,5,7),true,(288013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[257, 14, 40, 3, 13, 23, 318],⟨areaIndex (0,5,8),true,(35887/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[3, 47, 299, 302, 13, 11],⟨areaIndex (0,2,7),true,(130443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[4, 48, 300, 303, 20, 9],⟨areaIndex (1,2,7),true,(26487/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[5, 49, 301, 304, 309, 6],⟨areaIndex (2,3,7),true,(7531/50000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 20, 0],⟨areaIndex (0,2,3),true,(81449/200000)⟩⟩, .regular ⟨.polynomial 21,[3, 6, 303],⟨areaIndex (0,2,8),true,(73237/200000)⟩⟩,
   .regular ⟨.polynomial 23,[325, 5, 300],⟨areaIndex (0,3,5),true,(59137/125000)⟩⟩, .regular ⟨.polynomial 24,[4, 317, 3],⟨areaIndex (1,2,3),true,(75211/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(75211/200000)⟩, ⟨areaIndex (0,3,5),true,(59137/125000)⟩, ⟨areaIndex (0,2,8),true,(73237/200000)⟩,
   ⟨areaIndex (0,2,3),true,(81449/200000)⟩, ⟨areaIndex (2,3,7),true,(7531/50000)⟩, ⟨areaIndex (1,2,7),true,(26487/200000)⟩,
   ⟨areaIndex (0,2,7),true,(130443/1000000)⟩, ⟨areaIndex (0,5,8),true,(35887/125000)⟩, ⟨areaIndex (1,5,7),true,(288013/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71371/500000)⟩, ⟨areaIndex (2,4,8),false,(260449/500000)⟩, ⟨areaIndex (2,3,8),true,(2338/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[5, 12, 306],⟨areaIndex (1,2,8),true,(43307/125000)⟩⟩, .regular ⟨.polynomial 27,[21, 307, 3, 310, 11],⟨areaIndex (0,2,7),true,(2609/20000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 312, 15, 316, 270],⟨areaIndex (1,2,4),true,(395413/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 309, 2, 312, 13],⟨areaIndex (1,2,7),true,(132451/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 306, 331, 317, 301],⟨areaIndex (2,3,8),true,(37409/250000)⟩⟩, .regular ⟨.polynomial 29,[319, 307, 0, 309, 273],⟨areaIndex (3,4,8),true,(107267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[338, 319, 7, 19, 297],⟨areaIndex (0,2,5),true,(290809/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 333, 320, 340, 20, 24, 298],⟨areaIndex (0,2,4),true,(22783/62500)⟩⟩,
   .regular ⟨.polynomial 32,[6, 32, 12],⟨areaIndex (0,2,3),true,(101813/250000)⟩⟩, .regular ⟨.polynomial 33,[7, 18, 315],⟨areaIndex (0,2,8),true,(22887/62500)⟩⟩,
   .regular ⟨.polynomial 43,[337, 335, 4],⟨areaIndex (0,3,4),true,(5201/10000)⟩⟩, .regular ⟨.polynomial 12,[7, 329, 15],⟨areaIndex (1,2,3),true,(376071/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(376071/1000000)⟩, ⟨areaIndex (0,3,4),true,(5201/10000)⟩, ⟨areaIndex (0,2,8),true,(22887/62500)⟩,
   ⟨areaIndex (0,2,3),true,(101813/250000)⟩, ⟨areaIndex (0,2,4),true,(22783/62500)⟩, ⟨areaIndex (0,2,5),true,(290809/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107267/1000000)⟩, ⟨areaIndex (2,3,8),true,(37409/250000)⟩, ⟨areaIndex (1,2,7),true,(132451/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(395413/1000000)⟩, ⟨areaIndex (0,2,7),true,(2609/20000)⟩, ⟨areaIndex (1,2,8),true,(43307/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 42,[8, 24, 318],⟨areaIndex (1,2,8),true,(43309/125000)⟩⟩, .regular ⟨.polynomial 35,[7, 314, 67],⟨areaIndex (3,4,7),true,(376503/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(376071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[312, 317, 22, 342, 92, 333, 23],⟨areaIndex (1,7,8),true,(4841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[313, 318, 23, 343, 7, 329],⟨areaIndex (2,3,8),true,(149637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[314, 319, 24, 344, 9, 282, 327],⟨areaIndex (2,4,8),false,(520891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[287, 22, 336, 14, 349, 8, 345],⟨areaIndex (0,7,8),true,(571/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[288, 23, 337, 15, 223, 329, 323],⟨areaIndex (4,5,7),true,(4067/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[285, 6, 329, 24, 5, 217, 224],⟨areaIndex (1,5,7),true,(72007/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[286, 15, 69, 4, 14, 22, 347],⟨areaIndex (0,5,8),true,(17963/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[4, 76, 328, 331, 14, 12],⟨areaIndex (0,2,7),true,(65231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[5, 77, 329, 332, 20, 10],⟨areaIndex (1,2,7),true,(16557/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16557/125000)⟩, ⟨areaIndex (0,2,7),true,(65231/500000)⟩, ⟨areaIndex (0,5,8),true,(17963/62500)⟩,
   ⟨areaIndex (1,5,7),true,(72007/250000)⟩, ⟨areaIndex (4,5,7),true,(4067/31250)⟩, ⟨areaIndex (0,7,8),true,(571/4000)⟩,
   ⟨areaIndex (2,4,8),false,(520891/1000000)⟩, ⟨areaIndex (2,3,8),true,(149637/1000000)⟩, ⟨areaIndex (1,7,8),true,(4841/40000)⟩,
   ⟨areaIndex (1,2,5),true,(376071/1000000)⟩, ⟨areaIndex (3,4,7),true,(376503/1000000)⟩, ⟨areaIndex (1,2,8),true,(43309/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[6, 78, 330, 333, 338, 7],⟨areaIndex (2,3,7),true,(150623/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 49, 0],⟨areaIndex (0,2,3),true,(407267/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 7, 332],⟨areaIndex (0,2,8),true,(91553/250000)⟩⟩, .regular ⟨.polynomial 23,[354, 5, 329],⟨areaIndex (0,3,5),true,(7397/15625)⟩⟩,
   .regular ⟨.polynomial 24,[4, 346, 3],⟨areaIndex (1,2,3),true,(376079/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 13, 335],⟨areaIndex (1,2,8),true,(346481/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[295, 5, 339],⟨areaIndex (3,4,7),false,(286871/500000)⟩⟩, .regular ⟨.polynomial 27,[23, 337, 4, 340, 13],⟨areaIndex (0,2,7),true,(65233/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 342, 17, 346, 300],⟨areaIndex (1,2,4),true,(98861/250000)⟩⟩, .regular ⟨.polynomial 40,[0, 339, 3, 342, 15],⟨areaIndex (1,2,7),true,(132463/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 336, 361, 347, 331],⟨areaIndex (2,3,8),true,(149639/1000000)⟩⟩, .regular ⟨.polynomial 29,[349, 337, 0, 339, 303],⟨areaIndex (3,4,8),true,(26817/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26817/250000)⟩, ⟨areaIndex (2,3,8),true,(149639/1000000)⟩, ⟨areaIndex (1,2,7),true,(132463/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98861/250000)⟩, ⟨areaIndex (0,2,7),true,(65233/500000)⟩, ⟨areaIndex (3,4,7),false,(286871/500000)⟩,
   ⟨areaIndex (1,2,8),true,(346481/1000000)⟩, ⟨areaIndex (1,2,3),true,(376079/1000000)⟩, ⟨areaIndex (0,3,5),true,(7397/15625)⟩,
   ⟨areaIndex (0,2,8),true,(91553/250000)⟩, ⟨areaIndex (0,2,3),true,(407267/1000000)⟩, ⟨areaIndex (2,3,7),true,(150623/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[7, 362, 349, 369, 21, 25, 327],⟨areaIndex (0,2,4),true,(7291/20000)⟩⟩, .regular ⟨.polynomial 45,[17, 348, 335, 351, 336, 12, 305],⟨areaIndex (4,7,9),true,(62949/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 62, 13],⟨areaIndex (0,2,3),true,(407271/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 357, 14],⟨areaIndex (1,2,3),true,(188043/500000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 24, 346],⟨areaIndex (1,2,8),true,(43311/125000)⟩⟩, .regular ⟨.polynomial 46,[350, 346, 3],⟨areaIndex (2,4,9),true,(155949/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 343, 96],⟨areaIndex (3,4,7),true,(47063/125000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(188043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[341, 346, 22, 371, 121, 362, 23],⟨areaIndex (1,7,8),true,(121027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[342, 347, 23, 372, 6, 358],⟨areaIndex (2,3,8),true,(3741/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[343, 348, 24, 373, 9, 311, 356],⟨areaIndex (2,4,8),false,(65111/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[0, 101, 353, 356, 361, 1],⟨areaIndex (2,3,7),true,(4707/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4707/31250)⟩, ⟨areaIndex (2,4,8),false,(65111/125000)⟩, ⟨areaIndex (2,3,8),true,(3741/25000)⟩,
   ⟨areaIndex (1,7,8),true,(121027/1000000)⟩, ⟨areaIndex (1,2,5),true,(188043/500000)⟩, ⟨areaIndex (3,4,7),true,(47063/125000)⟩,
   ⟨areaIndex (2,4,9),true,(155949/500000)⟩, ⟨areaIndex (1,2,8),true,(43311/125000)⟩, ⟨areaIndex (1,2,3),true,(188043/500000)⟩,
   ⟨areaIndex (0,2,3),true,(407271/1000000)⟩, ⟨areaIndex (4,7,9),true,(62949/500000)⟩, ⟨areaIndex (0,2,4),true,(7291/20000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[17, 102, 349, 12, 359, 6, 353],⟨areaIndex (2,8,9),true,(64241/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(64241/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(7397/15625)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(188043/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(188043/500000)⟩,
   ⟨areaIndex (1,2,8),true,(43311/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(121027/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(4707/31250)⟩,
   ⟨areaIndex (2,3,8),true,(3741/25000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(64241/500000)⟩,
   ⟨areaIndex (3,4,5),true,(16630973769/100000000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(47063/125000)⟩,
   ⟨areaIndex (3,4,8),true,(26817/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhlStage0
