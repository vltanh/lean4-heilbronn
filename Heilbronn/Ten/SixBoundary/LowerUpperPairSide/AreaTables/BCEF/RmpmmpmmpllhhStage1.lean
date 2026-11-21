module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(285999/1000000)), ((62633/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(285999/1000000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(787369/1000000)), ((212863/1000000),(568493/1000000)), ((352143/500000),(907/1000)), ((111057/200000),(833761/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,3,4),false,(857535683/1000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(356949/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(1487782677883/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(405094617093/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(62447096889/200000000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(418287/1000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(1495196978463/2000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(714001/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(639889206681/2000000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(151296060913/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(28530646793/125000000000)⟩, ⟨areaIndex (0,2,4),true,(726341121633/2000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(32609940277/250000000000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (857535683/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (405094617093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (418287/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1495196978463/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (714001/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (639889206681/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (151296060913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (28530646793/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (726341121633/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
  [.regular ⟨.polynomial 0,[40, 39, 16],⟨areaIndex (0,3,4),true,(63243/125000)⟩⟩, .regular ⟨.polynomial 1,[2, 31, 17],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 27, 18],⟨areaIndex (2,4,8),false,(41971/62500)⟩⟩, .regular ⟨.polynomial 3,[29, 22, 28, 26, 0],⟨areaIndex (2,3,7),true,(10899/100000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 21, 3, 35, 5],⟨areaIndex (0,3,7),true,(106039/1000000)⟩⟩, .regular ⟨.polynomial 5,[52, 21, 45, 38, 11],⟨areaIndex (1,3,8),true,(4967/50000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 0, 25, 39, 28, 37, 8],⟨areaIndex (4,7,8),true,(146379/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 1, 26, 39, 27, 38, 9],⟨areaIndex (5,7,8),true,(31067/200000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 43, 37, 4, 40, 31, 9],⟨areaIndex (2,5,7),true,(12537/125000)⟩⟩, .regular ⟨.polynomial 9,[42, 28, 25, 44, 3, 32, 7],⟨areaIndex (2,3,7),true,(59501/500000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 37, 39, 22, 42, 21, 11],⟨areaIndex (5,8,9),true,(29437/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 47, 24],⟨areaIndex (0,3,9),true,(292039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(292039/1000000)⟩, ⟨areaIndex (5,8,9),true,(29437/250000)⟩, ⟨areaIndex (2,3,7),true,(59501/500000)⟩,
   ⟨areaIndex (2,5,7),true,(12537/125000)⟩, ⟨areaIndex (5,7,8),true,(31067/200000)⟩, ⟨areaIndex (4,7,8),true,(146379/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(4967/50000)⟩, ⟨areaIndex (0,3,7),true,(106039/1000000)⟩, ⟨areaIndex (2,3,7),true,(10899/100000)⟩,
   ⟨areaIndex (2,4,8),false,(41971/62500)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,4),true,(63243/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 43, 2],⟨areaIndex (1,2,3),true,(152501/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 32, 6],⟨areaIndex (2,4,8),true,(332379/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 28, 7],⟨areaIndex (3,4,7),true,(332379/1000000)⟩⟩, .regular ⟨.polynomial 15,[30, 27, 4],⟨areaIndex (3,5,9),true,(75937/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(152501/500000)⟩⟩, .regular ⟨.polynomial 17,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[25, 37, 55, 60, 6, 42, 30],⟨areaIndex (3,7,9),true,(117883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[25, 35, 58, 59, 65, 20],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[26, 36, 59, 60, 64, 20],⟨areaIndex (2,4,8),false,(624321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[26, 36, 59, 61, 64, 3],⟨areaIndex (2,5,8),false,(345603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[26, 3, 58, 17, 70, 9, 56],⟨areaIndex (1,2,7),true,(118047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[25, 13, 54, 0, 68, 64, 63],⟨areaIndex (0,7,8),true,(63753/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(63753/500000)⟩, ⟨areaIndex (1,2,7),true,(118047/1000000)⟩, ⟨areaIndex (2,5,8),false,(345603/500000)⟩,
   ⟨areaIndex (2,4,8),false,(624321/1000000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(117883/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152501/500000)⟩, ⟨areaIndex (3,5,9),true,(75937/250000)⟩,
   ⟨areaIndex (3,4,7),true,(332379/1000000)⟩, ⟨areaIndex (2,4,8),true,(332379/1000000)⟩, ⟨areaIndex (1,2,3),true,(152501/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[25, 40, 52, 18, 72, 33, 32],⟨areaIndex (0,2,8),false,(370183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 10, 48, 15, 73, 72, 71],⟨areaIndex (0,1,7),true,(6453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 11, 49, 16, 9, 58, 55],⟨areaIndex (1,5,7),true,(3157/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 20, 46, 50, 71, 68],⟨areaIndex (0,2,7),true,(99173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 20, 47, 19, 52, 12, 40],⟨areaIndex (3,7,9),true,(24271/200000)⟩⟩, .regular ⟨.polynomial 18,[1, 5, 48],⟨areaIndex (0,2,8),true,(319679/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 49, 0, 53, 9],⟨areaIndex (0,2,7),true,(50859/500000)⟩⟩, .regular ⟨.polynomial 4,[78, 16, 30, 62, 32],⟨areaIndex (0,3,7),true,(116261/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 26, 51, 65, 18, 63, 34],⟨areaIndex (4,7,8),true,(153533/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 52, 49, 10, 27, 56, 13],⟨areaIndex (2,3,7),true,(127057/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 10, 53],⟨areaIndex (0,2,8),true,(20139/62500)⟩⟩, .regular ⟨.polynomial 11,[3, 71, 6],⟨areaIndex (0,3,9),true,(41327/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(41327/125000)⟩, ⟨areaIndex (0,2,8),true,(20139/62500)⟩, ⟨areaIndex (2,3,7),true,(127057/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(153533/1000000)⟩, ⟨areaIndex (0,3,7),true,(116261/1000000)⟩, ⟨areaIndex (0,2,7),true,(50859/500000)⟩,
   ⟨areaIndex (0,2,8),true,(319679/1000000)⟩, ⟨areaIndex (3,7,9),true,(24271/200000)⟩, ⟨areaIndex (0,2,7),true,(99173/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3157/12500)⟩, ⟨areaIndex (0,1,7),true,(6453/62500)⟩, ⟨areaIndex (0,2,8),false,(370183/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[13, 67, 2],⟨areaIndex (1,2,3),true,(42263/125000)⟩⟩, .regular ⟨.polynomial 13,[60, 56, 4],⟨areaIndex (2,4,8),true,(339533/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 52, 5],⟨areaIndex (3,4,7),true,(339533/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(42263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[15, 59, 16, 9, 4, 64, 52],⟨areaIndex (3,7,9),true,(122847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[46, 56, 79, 81, 15, 72, 14],⟨areaIndex (1,7,8),true,(55471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[46, 1, 78, 10, 90, 5, 76],⟨areaIndex (1,2,7),true,(60979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 9, 74, 0, 88, 8, 83],⟨areaIndex (0,7,8),true,(130571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 5, 67, 10, 92, 91, 90],⟨areaIndex (0,1,7),true,(103367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[45, 6, 68, 11, 5, 77, 74],⟨areaIndex (1,5,7),true,(267329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[25, 13, 65, 69, 90, 11],⟨areaIndex (0,2,7),true,(102097/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 3, 66],⟨areaIndex (0,2,8),true,(81417/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(81417/250000)⟩, ⟨areaIndex (0,2,7),true,(102097/1000000)⟩, ⟨areaIndex (1,5,7),true,(267329/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(103367/1000000)⟩, ⟨areaIndex (0,7,8),true,(130571/1000000)⟩, ⟨areaIndex (1,2,7),true,(60979/500000)⟩,
   ⟨areaIndex (1,7,8),true,(55471/500000)⟩, ⟨areaIndex (3,7,9),true,(122847/1000000)⟩, ⟨areaIndex (1,2,5),true,(42263/125000)⟩,
   ⟨areaIndex (3,4,7),true,(339533/1000000)⟩, ⟨areaIndex (2,4,8),true,(339533/1000000)⟩, ⟨areaIndex (1,2,3),true,(42263/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 21,[5, 6, 67],⟨areaIndex (1,2,8),true,(3259/10000)⟩⟩, .regular ⟨.polynomial 19,[93, 68, 1, 72, 28],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 44, 69, 83, 12, 81, 52],⟨areaIndex (4,7,8),true,(154491/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 70, 67, 8, 45, 74, 31],⟨areaIndex (2,3,7),true,(127591/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 8, 71],⟨areaIndex (0,2,8),true,(326181/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 84, 1],⟨areaIndex (1,2,3),true,(342549/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[77, 73, 3],⟨areaIndex (2,4,8),true,(340491/1000000)⟩⟩, .regular ⟨.polynomial 14,[71, 69, 4],⟨areaIndex (3,4,7),true,(340491/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(342549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[62, 72, 95, 97, 12, 88, 11],⟨areaIndex (1,7,8),true,(22503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[61, 68, 94, 14, 106, 9, 92],⟨areaIndex (1,2,7),true,(6167/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[61, 7, 90, 0, 104, 6, 99],⟨areaIndex (0,7,8),true,(13113/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13113/100000)⟩, ⟨areaIndex (1,2,7),true,(6167/50000)⟩, ⟨areaIndex (1,7,8),true,(22503/200000)⟩,
   ⟨areaIndex (1,2,5),true,(342549/1000000)⟩, ⟨areaIndex (3,4,7),true,(340491/1000000)⟩, ⟨areaIndex (2,4,8),true,(340491/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(342549/1000000)⟩, ⟨areaIndex (0,2,8),true,(326181/1000000)⟩, ⟨areaIndex (2,3,7),true,(127591/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(154491/1000000)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (1,2,8),true,(3259/10000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[60, 4, 83, 8, 108, 107, 106],⟨areaIndex (0,1,7),true,(827/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[61, 5, 84, 9, 4, 93, 90],⟨areaIndex (1,5,7),true,(134677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[41, 11, 81, 85, 106, 9],⟨areaIndex (0,2,7),true,(102687/1000000)⟩⟩, .regular ⟨.polynomial 18,[0, 3, 82],⟨areaIndex (0,2,8),true,(326817/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 6, 83],⟨areaIndex (1,2,8),true,(65771/200000)⟩⟩, .regular ⟨.polynomial 19,[109, 84, 1, 88, 44],⟨areaIndex (0,2,7),true,(102781/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[89, 60, 85, 99, 11, 97, 68],⟨areaIndex (4,7,8),true,(7731/50000)⟩⟩, .regular ⟨.polynomial 9,[100, 86, 83, 8, 61, 90, 47],⟨areaIndex (2,3,7),true,(127779/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 8, 87],⟨areaIndex (0,2,8),true,(326911/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 100, 1],⟨areaIndex (1,2,3),true,(344119/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 89, 3],⟨areaIndex (2,4,8),true,(17031/50000)⟩⟩, .regular ⟨.polynomial 14,[87, 85, 4],⟨areaIndex (3,4,7),true,(17031/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(17031/50000)⟩, ⟨areaIndex (2,4,8),true,(17031/50000)⟩, ⟨areaIndex (1,2,3),true,(344119/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(326911/1000000)⟩, ⟨areaIndex (2,3,7),true,(127779/1000000)⟩, ⟨areaIndex (4,7,8),true,(7731/50000)⟩,
   ⟨areaIndex (0,2,7),true,(102781/1000000)⟩, ⟨areaIndex (1,2,8),true,(65771/200000)⟩, ⟨areaIndex (0,2,8),true,(326817/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(102687/1000000)⟩, ⟨areaIndex (1,5,7),true,(134677/500000)⟩, ⟨areaIndex (0,1,7),true,(827/8000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(344119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[78, 88, 111, 113, 12, 104, 11],⟨areaIndex (1,7,8),true,(11273/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[77, 84, 110, 14, 122, 9, 108],⟨areaIndex (1,2,7),true,(30931/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[77, 7, 106, 0, 120, 6, 115],⟨areaIndex (0,7,8),true,(65619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[76, 4, 99, 8, 124, 123, 122],⟨areaIndex (0,1,7),true,(51689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[77, 5, 100, 9, 4, 109, 106],⟨areaIndex (1,5,7),true,(270013/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 4, 97],⟨areaIndex (1,2,8),true,(164727/500000)⟩⟩, .regular ⟨.polynomial 6,[102, 73, 98, 112, 8, 110, 81],⟨areaIndex (4,7,8),true,(154637/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[127, 103, 79, 5, 126, 12, 81],⟨areaIndex (0,2,7),true,(51453/500000)⟩⟩, .regular ⟨.polynomial 9,[114, 100, 97, 6, 75, 104, 61],⟨areaIndex (2,3,7),true,(15979/125000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 6, 101],⟨areaIndex (0,2,8),true,(40893/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 114, 1],⟨areaIndex (1,2,3),true,(86139/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(86139/250000)⟩, ⟨areaIndex (0,2,8),true,(40893/125000)⟩, ⟨areaIndex (2,3,7),true,(15979/125000)⟩,
   ⟨areaIndex (0,2,7),true,(51453/500000)⟩, ⟨areaIndex (4,7,8),true,(154637/1000000)⟩, ⟨areaIndex (1,2,8),true,(164727/500000)⟩,
   ⟨areaIndex (1,5,7),true,(270013/1000000)⟩, ⟨areaIndex (0,1,7),true,(51689/500000)⟩, ⟨areaIndex (0,7,8),true,(65619/500000)⟩,
   ⟨areaIndex (1,2,7),true,(30931/250000)⟩, ⟨areaIndex (1,7,8),true,(11273/100000)⟩, ⟨areaIndex (1,2,5),true,(344119/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[107, 103, 4],⟨areaIndex (2,4,8),true,(340637/1000000)⟩⟩, .regular ⟨.polynomial 14,[101, 99, 5],⟨areaIndex (3,4,7),true,(340637/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(86139/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[92, 102, 125, 127, 10, 118, 9],⟨areaIndex (1,7,8),true,(141/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[91, 98, 124, 12, 136, 9, 122],⟨areaIndex (1,2,7),true,(123803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[91, 7, 120, 0, 134, 6, 129],⟨areaIndex (0,7,8),true,(16409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[90, 4, 113, 8, 3, 122, 119],⟨areaIndex (1,5,7),true,(270191/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 3, 110],⟨areaIndex (1,2,8),true,(329603/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[115, 86, 111, 125, 7, 123, 94],⟨areaIndex (4,7,8),true,(154639/1000000)⟩⟩, .regular ⟨.polynomial 22,[140, 116, 92, 4, 139, 11, 94],⟨areaIndex (0,2,7),true,(102957/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[127, 113, 110, 5, 88, 117, 74],⟨areaIndex (2,3,7),true,(63921/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 5, 114],⟨areaIndex (0,2,8),true,(327229/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(327229/1000000)⟩, ⟨areaIndex (2,3,7),true,(63921/500000)⟩, ⟨areaIndex (0,2,7),true,(102957/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(154639/1000000)⟩, ⟨areaIndex (1,2,8),true,(329603/1000000)⟩, ⟨areaIndex (1,5,7),true,(270191/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16409/125000)⟩, ⟨areaIndex (1,2,7),true,(123803/1000000)⟩, ⟨areaIndex (1,7,8),true,(141/1250)⟩,
   ⟨areaIndex (1,2,5),true,(86139/250000)⟩, ⟨areaIndex (3,4,7),true,(340637/1000000)⟩, ⟨areaIndex (2,4,8),true,(340637/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[7, 127, 1],⟨areaIndex (1,2,3),true,(68929/200000)⟩⟩, .regular ⟨.polynomial 14,[113, 111, 4],⟨areaIndex (3,4,7),true,(340639/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(68929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[104, 114, 137, 139, 22, 130, 8],⟨areaIndex (1,7,8),true,(112819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[103, 110, 136, 10, 148, 8, 134],⟨areaIndex (1,2,7),true,(61911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[103, 6, 132, 0, 146, 5, 141],⟨areaIndex (0,7,8),true,(32821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[102, 4, 125, 7, 3, 134, 131],⟨areaIndex (1,5,7),true,(270227/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 3, 122],⟨areaIndex (1,2,8),true,(329641/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[151, 127, 103, 3, 150, 9, 105],⟨areaIndex (0,2,7),true,(12871/125000)⟩⟩, .regular ⟨.polynomial 9,[138, 124, 121, 4, 99, 128, 85],⟨areaIndex (2,3,7),true,(25569/200000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 4, 125],⟨areaIndex (0,2,8),true,(81813/250000)⟩⟩, .regular ⟨.polynomial 12,[6, 138, 1],⟨areaIndex (1,2,3),true,(344667/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(344667/1000000)⟩, ⟨areaIndex (0,2,8),true,(81813/250000)⟩, ⟨areaIndex (2,3,7),true,(25569/200000)⟩,
   ⟨areaIndex (0,2,7),true,(12871/125000)⟩, ⟨areaIndex (1,2,8),true,(329641/1000000)⟩, ⟨areaIndex (1,5,7),true,(270227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32821/250000)⟩, ⟨areaIndex (1,2,7),true,(61911/500000)⟩, ⟨areaIndex (1,7,8),true,(112819/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(68929/200000)⟩, ⟨areaIndex (3,4,7),true,(340639/1000000)⟩, ⟨areaIndex (1,2,3),true,(68929/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(344667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[114, 124, 147, 149, 32, 140, 6],⟨areaIndex (1,7,8),true,(112823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[113, 120, 146, 8, 158, 6, 144],⟨areaIndex (1,2,7),true,(123827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[113, 5, 142, 0, 156, 4, 151],⟨areaIndex (0,7,8),true,(16411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[112, 14, 135, 6, 160, 159, 158],⟨areaIndex (0,1,7),true,(103379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[113, 15, 136, 7, 4, 145, 142],⟨areaIndex (1,5,7),true,(67559/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 4, 133],⟨areaIndex (1,2,8),true,(6593/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[120, 130, 153, 155, 2, 146, 1],⟨areaIndex (1,7,8),true,(14103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[119, 126, 152, 4, 164, 1, 150],⟨areaIndex (1,2,7),true,(30957/250000)⟩⟩, .regular ⟨.polynomial 21,[0, 1, 136],⟨areaIndex (1,2,8),true,(82413/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(82413/250000)⟩, ⟨areaIndex (1,2,7),true,(30957/250000)⟩, ⟨areaIndex (1,7,8),true,(14103/125000)⟩,
   ⟨areaIndex (1,2,8),true,(6593/20000)⟩, ⟨areaIndex (1,5,7),true,(67559/250000)⟩, ⟨areaIndex (0,1,7),true,(103379/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16411/125000)⟩, ⟨areaIndex (1,2,7),true,(123827/1000000)⟩, ⟨areaIndex (1,7,8),true,(112823/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(344667/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(82413/250000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhStage1
