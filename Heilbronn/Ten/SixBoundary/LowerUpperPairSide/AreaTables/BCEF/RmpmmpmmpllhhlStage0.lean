module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmmpmmpLLHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(285999/1000000)), ((250537/500000),(1382651/2000000)), ((606061/1000000),(907/1000)), ((21139/200000),(285999/1000000)), ((321717/400000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(787369/1000000)), ((212863/1000000),(568493/1000000)), ((352143/500000),(907/1000)), ((111057/200000),(833761/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,3,4),false,(857534753/1000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(976551742621/2000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(1171261/2000000)⟩, ⟨areaIndex (1,2,3),false,(1062333727/2000000000)⟩, ⟨areaIndex (0,8,9),false,(356949/500000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,8),false,(2606485436329/4000000000000)⟩, ⟨areaIndex (0,2,3),false,(2938756387507/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(315445370571/800000000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1495196978463/2000000000000)⟩, ⟨areaIndex (1,3,4),true,(714001/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(639889206681/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(151298238023/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(726354146203/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(90871044163/250000000000)⟩, ⟨areaIndex (0,1,8),true,(32609940277/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (857534753/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (976551742621/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1171261/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (1062333727/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2606485436329/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2938756387507/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (315445370571/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (151298238023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (726354146203/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (90871044163/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 7 0 2 3 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 8 1 3 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 4 1 2 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 7 0 1 2 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 2 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 3 2 7 8 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 39, 15],⟨areaIndex (0,3,4),true,(63243/125000)⟩⟩, .regular ⟨.polynomial 1,[2, 32, 16],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 27, 17],⟨areaIndex (2,4,8),false,(134307/200000)⟩⟩, .regular ⟨.polynomial 3,[29, 22, 28, 26, 0],⟨areaIndex (2,3,7),true,(10899/100000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 19, 45, 38, 12],⟨areaIndex (1,3,8),true,(4967/50000)⟩⟩, .regular ⟨.polynomial 5,[50, 20, 46, 31, 13],⟨areaIndex (2,3,8),true,(29667/250000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 22, 46, 32, 14],⟨areaIndex (2,4,5),true,(118633/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 2, 26, 41, 29, 39, 11],⟨areaIndex (4,7,8),true,(191253/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 3, 27, 41, 28, 40, 12],⟨areaIndex (5,7,8),true,(54331/250000)⟩⟩, .regular ⟨.polynomial 9,[35, 56, 8, 45, 53, 41, 19],⟨areaIndex (1,4,7),true,(98933/500000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 46, 39, 6, 43, 33, 11],⟨areaIndex (2,5,7),true,(12537/125000)⟩⟩, .regular ⟨.polynomial 11,[45, 30, 26, 47, 6, 34, 9],⟨areaIndex (2,3,7),true,(59501/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(59501/500000)⟩, ⟨areaIndex (2,5,7),true,(12537/125000)⟩, ⟨areaIndex (1,4,7),true,(98933/500000)⟩,
   ⟨areaIndex (5,7,8),true,(54331/250000)⟩, ⟨areaIndex (4,7,8),true,(191253/1000000)⟩, ⟨areaIndex (2,4,5),true,(118633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29667/250000)⟩, ⟨areaIndex (1,3,8),true,(4967/50000)⟩, ⟨areaIndex (2,3,7),true,(10899/100000)⟩,
   ⟨areaIndex (2,4,8),false,(134307/200000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,4),true,(63243/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 29, 39, 6, 42, 31, 14],⟨areaIndex (3,7,9),true,(18691/200000)⟩⟩, .regular ⟨.polynomial 13,[49, 28, 32, 47, 41, 39, 15],⟨areaIndex (3,4,7),true,(285889/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 0, 58, 46, 63, 2, 17],⟨areaIndex (0,3,7),true,(124551/1000000)⟩⟩, .regular ⟨.polynomial 15,[66, 7, 59, 43, 64, 34, 18],⟨areaIndex (0,7,8),true,(104829/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 53, 3],⟨areaIndex (0,3,9),true,(155503/500000)⟩⟩, .regular ⟨.polynomial 17,[53, 49, 5],⟨areaIndex (1,2,3),true,(152501/500000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 45, 5],⟨areaIndex (1,3,9),true,(55891/200000)⟩⟩, .regular ⟨.polynomial 19,[42, 38, 11],⟨areaIndex (2,4,8),true,(377253/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 39, 11],⟨areaIndex (2,5,8),true,(20531/50000)⟩⟩, .regular ⟨.polynomial 21,[10, 39, 32],⟨areaIndex (2,5,9),true,(35787/125000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 35, 14],⟨areaIndex (3,4,7),true,(377253/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(152501/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(152501/500000)⟩, ⟨areaIndex (3,4,7),true,(377253/1000000)⟩, ⟨areaIndex (2,5,9),true,(35787/125000)⟩,
   ⟨areaIndex (2,5,8),true,(20531/50000)⟩, ⟨areaIndex (2,4,8),true,(377253/1000000)⟩, ⟨areaIndex (1,3,9),true,(55891/200000)⟩,
   ⟨areaIndex (1,2,3),true,(152501/500000)⟩, ⟨areaIndex (0,3,9),true,(155503/500000)⟩, ⟨areaIndex (0,7,8),true,(104829/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(124551/1000000)⟩, ⟨areaIndex (3,4,7),true,(285889/1000000)⟩, ⟨areaIndex (3,7,9),true,(18691/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 44, 9, 68, 8, 49, 37],⟨areaIndex (3,7,9),true,(62057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[34, 41, 65, 67, 75, 27],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[35, 42, 66, 68, 74, 59, 17],⟨areaIndex (1,7,8),true,(104767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[36, 43, 67, 69, 72, 28],⟨areaIndex (2,4,8),false,(1951/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 3, 66, 14, 80, 11, 64],⟨areaIndex (1,2,7),true,(118047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 18, 62, 0, 76, 72, 71],⟨areaIndex (0,7,8),true,(27617/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[33, 50, 3, 1, 12, 55, 43],⟨areaIndex (3,7,9),true,(128513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[32, 9, 55, 20, 83, 82, 81],⟨areaIndex (0,1,7),true,(6453/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[33, 10, 56, 21, 9, 66, 62],⟨areaIndex (1,5,7),true,(26299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[34, 11, 57, 22, 9, 50],⟨areaIndex (3,5,7),false,(83733/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 27, 54, 58, 79, 77],⟨areaIndex (0,2,7),true,(3967/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3967/40000)⟩, ⟨areaIndex (3,5,7),false,(83733/125000)⟩, ⟨areaIndex (1,5,7),true,(26299/100000)⟩,
   ⟨areaIndex (0,1,7),true,(6453/62500)⟩, ⟨areaIndex (3,7,9),true,(128513/1000000)⟩, ⟨areaIndex (0,7,8),true,(27617/200000)⟩,
   ⟨areaIndex (1,2,7),true,(118047/1000000)⟩, ⟨areaIndex (2,4,8),false,(1951/3125)⟩, ⟨areaIndex (1,7,8),true,(104767/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(62057/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 28, 55, 59, 62, 30],⟨areaIndex (2,3,7),true,(3783/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 28, 50, 51, 61, 15, 55],⟨areaIndex (2,8,9),true,(29959/250000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 7, 57],⟨areaIndex (0,2,8),true,(16513/50000)⟩⟩, .regular ⟨.polynomial 26,[9, 71, 2],⟨areaIndex (1,2,3),true,(332103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 12, 59],⟨areaIndex (1,2,8),true,(157907/500000)⟩⟩, .regular ⟨.polynomial 28,[73, 68, 9],⟨areaIndex (1,3,9),true,(314513/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[93, 76, 91, 2, 45],⟨areaIndex (0,1,3),true,(173323/1000000)⟩⟩, .regular ⟨.polynomial 30,[87, 62, 4, 66, 14],⟨areaIndex (0,2,7),true,(20659/200000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 59, 85, 78, 52],⟨areaIndex (1,3,8),true,(99573/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 0, 64, 79, 25, 77, 49],⟨areaIndex (4,7,8),true,(208497/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 1, 65, 79, 25, 78, 50],⟨areaIndex (5,7,8),true,(221589/1000000)⟩⟩, .regular ⟨.polynomial 31,[66, 5, 9, 79, 65, 2, 51],⟨areaIndex (7,8,9),true,(46741/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(46741/500000)⟩, ⟨areaIndex (5,7,8),true,(221589/1000000)⟩, ⟨areaIndex (4,7,8),true,(208497/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(99573/1000000)⟩, ⟨areaIndex (0,2,7),true,(20659/200000)⟩, ⟨areaIndex (0,1,3),true,(173323/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(314513/1000000)⟩, ⟨areaIndex (1,2,8),true,(157907/500000)⟩, ⟨areaIndex (1,2,3),true,(332103/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(16513/50000)⟩, ⟨areaIndex (2,8,9),true,(29959/250000)⟩, ⟨areaIndex (2,3,7),true,(3783/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[64, 18, 77, 11, 81, 71, 49],⟨areaIndex (2,5,7),true,(52163/500000)⟩⟩, .regular ⟨.polynomial 11,[83, 68, 64, 19, 4, 72, 22],⟨areaIndex (2,3,7),true,(127089/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[101, 27, 94, 82, 99, 0, 53],⟨areaIndex (0,3,7),true,(140519/1000000)⟩⟩, .regular ⟨.polynomial 32,[77, 62, 67, 69, 44, 19, 26],⟨areaIndex (4,7,9),true,(3047/31250)⟩⟩,
   .regular ⟨.polynomial 33,[8, 1, 2],⟨areaIndex (0,2,3),true,(370903/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 22, 72],⟨areaIndex (0,2,8),true,(16719/50000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 86, 4],⟨areaIndex (1,2,3),true,(42267/125000)⟩⟩, .regular ⟨.polynomial 35,[55, 5, 78],⟨areaIndex (3,4,7),false,(318723/500000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 75, 10],⟨areaIndex (2,4,8),true,(394497/1000000)⟩⟩, .regular ⟨.polynomial 36,[80, 75, 5],⟨areaIndex (2,4,9),true,(17719/62500)⟩⟩,
   .regular ⟨.polynomial 20,[9, 77, 11],⟨areaIndex (2,5,8),true,(83783/200000)⟩⟩, .regular ⟨.polynomial 22,[74, 72, 13],⟨areaIndex (3,4,7),true,(394497/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(394497/1000000)⟩, ⟨areaIndex (2,5,8),true,(83783/200000)⟩, ⟨areaIndex (2,4,9),true,(17719/62500)⟩,
   ⟨areaIndex (2,4,8),true,(394497/1000000)⟩, ⟨areaIndex (3,4,7),false,(318723/500000)⟩, ⟨areaIndex (1,2,3),true,(42267/125000)⟩,
   ⟨areaIndex (0,2,8),true,(16719/50000)⟩, ⟨areaIndex (0,2,3),true,(370903/1000000)⟩, ⟨areaIndex (4,7,9),true,(3047/31250)⟩,
   ⟨areaIndex (0,3,7),true,(140519/1000000)⟩, ⟨areaIndex (2,3,7),true,(127089/1000000)⟩, ⟨areaIndex (2,5,7),true,(52163/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[17],⟨areaIndex (0,3,4),false,(826677/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(42267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 77, 101, 103, 111, 63],⟨areaIndex (1,4,8),false,(681199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[2, 78, 102, 104, 10, 89],⟨areaIndex (2,3,8),true,(599/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[3, 79, 103, 105, 108, 64],⟨areaIndex (2,4,8),false,(124747/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[72, 79, 103, 106, 32, 97, 31],⟨areaIndex (1,7,8),true,(28011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[71, 18, 103, 35, 117, 25, 101],⟨areaIndex (1,2,7),true,(61013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[71, 17, 99, 0, 113, 13, 108],⟨areaIndex (0,7,8),true,(7211/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[70, 87, 2, 1, 26, 92, 80],⟨areaIndex (3,7,9),true,(13519/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[69, 9, 92, 19, 120, 26, 118],⟨areaIndex (0,1,7),true,(12949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[70, 10, 93, 20, 8, 103, 99],⟨areaIndex (1,5,7),true,(882/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[71, 86, 14, 7, 122, 28, 120],⟨areaIndex (0,1,8),true,(5269/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(5269/40000)⟩, ⟨areaIndex (1,5,7),true,(882/3125)⟩, ⟨areaIndex (0,1,7),true,(12949/125000)⟩,
   ⟨areaIndex (3,7,9),true,(13519/100000)⟩, ⟨areaIndex (0,7,8),true,(7211/50000)⟩, ⟨areaIndex (1,2,7),true,(61013/500000)⟩,
   ⟨areaIndex (1,7,8),true,(28011/250000)⟩, ⟨areaIndex (2,4,8),false,(124747/200000)⟩, ⟨areaIndex (2,3,8),true,(599/5000)⟩,
   ⟨areaIndex (1,4,8),false,(681199/1000000)⟩, ⟨areaIndex (1,2,5),true,(42267/125000)⟩, ⟨areaIndex (0,3,4),false,(826677/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[7, 26, 91, 95, 116, 18],⟨areaIndex (0,2,7),true,(104007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[17, 27, 86, 88, 97, 15, 91],⟨areaIndex (2,8,9),true,(120793/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 6, 93],⟨areaIndex (0,2,8),true,(341227/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 107, 25],⟨areaIndex (1,2,3),true,(68423/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 10, 95],⟨areaIndex (1,2,8),true,(32707/100000)⟩⟩, .regular ⟨.polynomial 28,[109, 104, 8],⟨areaIndex (1,3,9),true,(32119/100000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 112, 127, 2, 81],⟨areaIndex (0,1,3),true,(17513/100000)⟩⟩, .regular ⟨.polynomial 30,[123, 98, 4, 102, 14],⟨areaIndex (0,2,7),true,(105027/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 95, 121, 114, 19],⟨areaIndex (1,3,8),true,(4001/40000)⟩⟩, .regular ⟨.polynomial 7,[104, 0, 100, 115, 24, 113, 85],⟨areaIndex (4,7,8),true,(42319/200000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 1, 101, 115, 23, 114, 86],⟨areaIndex (5,7,8),true,(111943/500000)⟩⟩, .regular ⟨.polynomial 31,[102, 5, 9, 115, 101, 2, 87],⟨areaIndex (7,8,9),true,(47449/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(47449/500000)⟩, ⟨areaIndex (5,7,8),true,(111943/500000)⟩, ⟨areaIndex (4,7,8),true,(42319/200000)⟩,
   ⟨areaIndex (1,3,8),true,(4001/40000)⟩, ⟨areaIndex (0,2,7),true,(105027/1000000)⟩, ⟨areaIndex (0,1,3),true,(17513/100000)⟩,
   ⟨areaIndex (1,3,9),true,(32119/100000)⟩, ⟨areaIndex (1,2,8),true,(32707/100000)⟩, ⟨areaIndex (1,2,3),true,(68423/200000)⟩,
   ⟨areaIndex (0,2,8),true,(341227/1000000)⟩, ⟨areaIndex (2,8,9),true,(120793/1000000)⟩, ⟨areaIndex (0,2,7),true,(104007/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[100, 17, 113, 34, 117, 107, 85],⟨areaIndex (2,5,7),true,(105453/1000000)⟩⟩, .regular ⟨.polynomial 11,[119, 104, 100, 18, 4, 108, 22],⟨areaIndex (2,3,7),true,(127793/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[137, 26, 130, 118, 135, 0, 89],⟨areaIndex (0,3,7),true,(28677/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 0, 1],⟨areaIndex (0,2,3),true,(75241/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 20, 107],⟨areaIndex (0,2,8),true,(342247/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 121, 3],⟨areaIndex (1,2,3),true,(342819/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[113, 109, 8],⟨areaIndex (2,4,8),true,(79519/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 110, 8],⟨areaIndex (2,5,8),true,(422339/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 110, 103],⟨areaIndex (2,5,9),true,(291453/1000000)⟩⟩, .regular ⟨.polynomial 22,[108, 106, 11],⟨areaIndex (3,4,7),true,(79519/200000)⟩⟩,
   .regular ⟨.polynomial 37,[15],⟨areaIndex (0,3,4),false,(82487/100000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(342819/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(342819/1000000)⟩, ⟨areaIndex (0,3,4),false,(82487/100000)⟩, ⟨areaIndex (3,4,7),true,(79519/200000)⟩,
   ⟨areaIndex (2,5,9),true,(291453/1000000)⟩, ⟨areaIndex (2,5,8),true,(422339/1000000)⟩, ⟨areaIndex (2,4,8),true,(79519/200000)⟩,
   ⟨areaIndex (1,2,3),true,(342819/1000000)⟩, ⟨areaIndex (0,2,8),true,(342247/1000000)⟩, ⟨areaIndex (0,2,3),true,(75241/200000)⟩,
   ⟨areaIndex (0,3,7),true,(28677/200000)⟩, ⟨areaIndex (2,3,7),true,(127793/1000000)⟩, ⟨areaIndex (2,5,7),true,(105453/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 111, 135, 137, 145, 97],⟨areaIndex (1,4,8),false,(170183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[2, 112, 136, 138, 9, 123],⟨areaIndex (2,3,8),true,(6033/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[3, 113, 137, 139, 142, 98],⟨areaIndex (2,4,8),false,(623223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[106, 113, 137, 140, 29, 131, 28],⟨areaIndex (1,7,8),true,(22823/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[105, 16, 137, 32, 151, 23, 135],⟨areaIndex (1,2,7),true,(30873/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[105, 15, 133, 0, 29, 12, 142],⟨areaIndex (0,7,8),true,(36489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[104, 121, 2, 1, 24, 126, 114],⟨areaIndex (3,7,9),true,(68231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[103, 9, 126, 17, 154, 24, 152],⟨areaIndex (0,1,7),true,(51899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[104, 10, 127, 18, 8, 137, 133],⟨areaIndex (1,5,7),true,(285251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[105, 11, 128, 19, 80, 121],⟨areaIndex (3,5,7),false,(164903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[106, 121, 15, 8, 157, 27, 155],⟨areaIndex (0,1,8),true,(26573/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 25, 126, 130, 151, 18],⟨areaIndex (0,2,7),true,(52633/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(52633/500000)⟩, ⟨areaIndex (0,1,8),true,(26573/200000)⟩, ⟨areaIndex (3,5,7),false,(164903/250000)⟩,
   ⟨areaIndex (1,5,7),true,(285251/1000000)⟩, ⟨areaIndex (0,1,7),true,(51899/500000)⟩, ⟨areaIndex (3,7,9),true,(68231/500000)⟩,
   ⟨areaIndex (0,7,8),true,(36489/250000)⟩, ⟨areaIndex (1,2,7),true,(30873/250000)⟩, ⟨areaIndex (1,7,8),true,(22823/200000)⟩,
   ⟨areaIndex (2,4,8),false,(623223/1000000)⟩, ⟨areaIndex (2,3,8),true,(6033/50000)⟩, ⟨areaIndex (1,4,8),false,(170183/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 25, 121, 122, 132, 15, 126],⟨areaIndex (2,8,9),true,(6049/50000)⟩⟩, .regular ⟨.polynomial 25,[1, 7, 128],⟨areaIndex (0,2,8),true,(172111/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 142, 24],⟨areaIndex (1,2,3),true,(68857/200000)⟩⟩, .regular ⟨.polynomial 27,[10, 11, 130],⟨areaIndex (1,2,8),true,(330607/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[144, 139, 9],⟨areaIndex (1,3,9),true,(161231/500000)⟩⟩, .regular ⟨.polynomial 29,[164, 147, 162, 2, 116],⟨areaIndex (0,1,3),true,(87761/500000)⟩⟩,
   .regular ⟨.polynomial 30,[158, 133, 4, 137, 15],⟨areaIndex (0,2,7),true,(105561/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 130, 156, 149, 20],⟨areaIndex (1,3,8),true,(100289/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 0, 135, 150, 25, 148, 120],⟨areaIndex (4,7,8),true,(26523/125000)⟩⟩, .regular ⟨.polynomial 8,[32, 1, 136, 150, 25, 149, 121],⟨areaIndex (5,7,8),true,(899/4000)⟩⟩,
   .regular ⟨.polynomial 31,[137, 5, 9, 150, 136, 2, 122],⟨areaIndex (7,8,9),true,(95199/1000000)⟩⟩, .regular ⟨.polynomial 10,[135, 18, 148, 33, 152, 142, 120],⟨areaIndex (2,5,7),true,(105689/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(105689/1000000)⟩, ⟨areaIndex (7,8,9),true,(95199/1000000)⟩, ⟨areaIndex (5,7,8),true,(899/4000)⟩,
   ⟨areaIndex (4,7,8),true,(26523/125000)⟩, ⟨areaIndex (1,3,8),true,(100289/1000000)⟩, ⟨areaIndex (0,2,7),true,(105561/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(87761/500000)⟩, ⟨areaIndex (1,3,9),true,(161231/500000)⟩, ⟨areaIndex (1,2,8),true,(330607/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68857/200000)⟩, ⟨areaIndex (0,2,8),true,(172111/500000)⟩, ⟨areaIndex (2,8,9),true,(6049/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[154, 139, 135, 19, 4, 143, 23],⟨areaIndex (2,3,7),true,(128117/1000000)⟩⟩, .regular ⟨.polynomial 14,[172, 27, 165, 153, 170, 0, 124],⟨areaIndex (0,3,7),true,(28787/200000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 0, 1],⟨areaIndex (0,2,3),true,(377613/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 21, 142],⟨areaIndex (0,2,8),true,(344517/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 156, 3],⟨areaIndex (1,2,3),true,(344609/1000000)⟩⟩, .regular ⟨.polynomial 19,[148, 144, 8],⟨areaIndex (2,4,8),true,(49773/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 145, 8],⟨areaIndex (2,5,8),true,(423439/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 145, 138],⟨areaIndex (2,5,9),true,(291689/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[143, 141, 11],⟨areaIndex (3,4,7),true,(49773/125000)⟩⟩, .regular ⟨.polynomial 37,[15],⟨areaIndex (0,3,4),false,(412239/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(344609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 146, 170, 172, 180, 132],⟨areaIndex (1,4,8),false,(68063/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(68063/100000)⟩, ⟨areaIndex (1,2,5),true,(344609/1000000)⟩, ⟨areaIndex (0,3,4),false,(412239/500000)⟩,
   ⟨areaIndex (3,4,7),true,(49773/125000)⟩, ⟨areaIndex (2,5,9),true,(291689/1000000)⟩, ⟨areaIndex (2,5,8),true,(423439/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(49773/125000)⟩, ⟨areaIndex (1,2,3),true,(344609/1000000)⟩, ⟨areaIndex (0,2,8),true,(344517/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(377613/1000000)⟩, ⟨areaIndex (0,3,7),true,(28787/200000)⟩, ⟨areaIndex (2,3,7),true,(128117/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[2, 147, 171, 173, 9, 158],⟨areaIndex (2,3,8),true,(30219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[3, 148, 172, 174, 177, 133],⟨areaIndex (2,4,8),false,(77889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[141, 148, 172, 175, 30, 166, 29],⟨areaIndex (1,7,8),true,(22891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[140, 16, 172, 33, 186, 23, 170],⟨areaIndex (1,2,7),true,(123953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[140, 15, 168, 0, 29, 12, 177],⟨areaIndex (0,7,8),true,(36663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[139, 156, 2, 1, 24, 161, 149],⟨areaIndex (3,7,9),true,(2136/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[138, 9, 161, 17, 189, 24, 187],⟨areaIndex (0,1,7),true,(51923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[139, 10, 162, 18, 8, 172, 168],⟨areaIndex (1,5,7),true,(57249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[140, 11, 163, 19, 115, 156],⟨areaIndex (3,5,7),false,(329617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[141, 156, 15, 8, 192, 27, 190],⟨areaIndex (0,1,8),true,(133107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 25, 161, 165, 186, 18],⟨areaIndex (0,2,7),true,(105623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 25, 156, 157, 167, 15, 161],⟨areaIndex (2,8,9),true,(121029/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(121029/1000000)⟩, ⟨areaIndex (0,2,7),true,(105623/1000000)⟩, ⟨areaIndex (0,1,8),true,(133107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(329617/500000)⟩, ⟨areaIndex (1,5,7),true,(57249/200000)⟩, ⟨areaIndex (0,1,7),true,(51923/500000)⟩,
   ⟨areaIndex (3,7,9),true,(2136/15625)⟩, ⟨areaIndex (0,7,8),true,(36663/250000)⟩, ⟨areaIndex (1,2,7),true,(123953/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22891/200000)⟩, ⟨areaIndex (2,4,8),false,(77889/125000)⟩, ⟨areaIndex (2,3,8),true,(30219/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[1, 7, 163],⟨areaIndex (0,2,8),true,(13811/40000)⟩⟩, .regular ⟨.polynomial 26,[9, 177, 24],⟨areaIndex (1,2,3),true,(34507/100000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 11, 165],⟨areaIndex (1,2,8),true,(20713/62500)⟩⟩, .regular ⟨.polynomial 28,[179, 174, 9],⟨areaIndex (1,3,9),true,(20169/62500)⟩⟩,
   .regular ⟨.polynomial 29,[199, 182, 197, 2, 151],⟨areaIndex (0,1,3),true,(10979/62500)⟩⟩, .regular ⟨.polynomial 30,[193, 168, 4, 172, 15],⟨areaIndex (0,2,7),true,(105737/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 165, 191, 184, 20],⟨areaIndex (1,3,8),true,(100353/1000000)⟩⟩, .regular ⟨.polynomial 7,[174, 0, 170, 185, 25, 183, 155],⟨areaIndex (4,7,8),true,(106149/500000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 1, 171, 185, 25, 184, 156],⟨areaIndex (5,7,8),true,(9/40)⟩⟩, .regular ⟨.polynomial 31,[172, 5, 9, 185, 171, 2, 157],⟨areaIndex (7,8,9),true,(95261/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[170, 18, 183, 33, 187, 177, 155],⟨areaIndex (2,5,7),true,(4231/40000)⟩⟩, .regular ⟨.polynomial 11,[189, 174, 170, 19, 4, 178, 23],⟨areaIndex (2,3,7),true,(8013/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8013/62500)⟩, ⟨areaIndex (2,5,7),true,(4231/40000)⟩, ⟨areaIndex (7,8,9),true,(95261/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(9/40)⟩, ⟨areaIndex (4,7,8),true,(106149/500000)⟩, ⟨areaIndex (1,3,8),true,(100353/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(105737/1000000)⟩, ⟨areaIndex (0,1,3),true,(10979/62500)⟩, ⟨areaIndex (1,3,9),true,(20169/62500)⟩,
   ⟨areaIndex (1,2,8),true,(20713/62500)⟩, ⟨areaIndex (1,2,3),true,(34507/100000)⟩, ⟨areaIndex (0,2,8),true,(13811/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[207, 27, 200, 188, 205, 0, 159],⟨areaIndex (0,3,7),true,(28809/200000)⟩⟩, .regular ⟨.polynomial 33,[7, 0, 1],⟨areaIndex (0,2,3),true,(37799/100000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 21, 177],⟨areaIndex (0,2,8),true,(345389/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 191, 3],⟨areaIndex (1,2,3),true,(345161/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[183, 179, 8],⟨areaIndex (2,4,8),true,(199149/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 180, 8],⟨areaIndex (2,5,8),true,(16951/40000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 180, 173],⟨areaIndex (2,5,9),true,(11671/40000)⟩⟩, .regular ⟨.polynomial 22,[178, 176, 11],⟨areaIndex (3,4,7),true,(199149/500000)⟩⟩,
   .regular ⟨.polynomial 37,[15],⟨areaIndex (0,3,4),false,(51521/62500)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(345161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 181, 205, 207, 215, 167],⟨areaIndex (1,4,8),false,(340297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[2, 182, 206, 208, 9, 193],⟨areaIndex (2,3,8),true,(120939/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(120939/1000000)⟩, ⟨areaIndex (1,4,8),false,(340297/500000)⟩, ⟨areaIndex (1,2,5),true,(345161/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(51521/62500)⟩, ⟨areaIndex (3,4,7),true,(199149/500000)⟩, ⟨areaIndex (2,5,9),true,(11671/40000)⟩,
   ⟨areaIndex (2,5,8),true,(16951/40000)⟩, ⟨areaIndex (2,4,8),true,(199149/500000)⟩, ⟨areaIndex (1,2,3),true,(345161/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(345389/1000000)⟩, ⟨areaIndex (0,2,3),true,(37799/100000)⟩, ⟨areaIndex (0,3,7),true,(28809/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[3, 183, 207, 209, 212, 168],⟨areaIndex (2,4,8),false,(623071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[176, 183, 207, 210, 30, 201, 29],⟨areaIndex (1,7,8),true,(22913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[175, 16, 207, 33, 221, 23, 205],⟨areaIndex (1,2,7),true,(124057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[175, 15, 203, 0, 29, 12, 212],⟨areaIndex (0,7,8),true,(14687/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[174, 191, 2, 1, 24, 196, 184],⟨areaIndex (3,7,9),true,(547/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[173, 9, 196, 17, 224, 24, 222],⟨areaIndex (0,1,7),true,(51931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[174, 10, 197, 18, 8, 207, 203],⟨areaIndex (1,5,7),true,(143267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[175, 11, 198, 19, 150, 191],⟨areaIndex (3,5,7),false,(82391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[176, 191, 15, 8, 227, 27, 225],⟨areaIndex (0,1,8),true,(26637/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 25, 196, 200, 221, 18],⟨areaIndex (0,2,7),true,(105761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 25, 191, 192, 202, 15, 196],⟨areaIndex (2,8,9),true,(60523/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 7, 198],⟨areaIndex (0,2,8),true,(345631/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(345631/1000000)⟩, ⟨areaIndex (2,8,9),true,(60523/500000)⟩, ⟨areaIndex (0,2,7),true,(105761/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26637/200000)⟩, ⟨areaIndex (3,5,7),false,(82391/125000)⟩, ⟨areaIndex (1,5,7),true,(143267/500000)⟩,
   ⟨areaIndex (0,1,7),true,(51931/500000)⟩, ⟨areaIndex (3,7,9),true,(547/4000)⟩, ⟨areaIndex (0,7,8),true,(14687/100000)⟩,
   ⟨areaIndex (1,2,7),true,(124057/1000000)⟩, ⟨areaIndex (1,7,8),true,(22913/200000)⟩, ⟨areaIndex (2,4,8),false,(623071/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[9, 212, 24],⟨areaIndex (1,2,3),true,(69053/200000)⟩⟩, .regular ⟨.polynomial 27,[10, 11, 200],⟨areaIndex (1,2,8),true,(165811/500000)⟩⟩,
   .regular ⟨.polynomial 28,[214, 209, 9],⟨areaIndex (1,3,9),true,(1291/4000)⟩⟩, .regular ⟨.polynomial 29,[234, 217, 232, 2, 186],⟨areaIndex (0,1,3),true,(175699/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[228, 203, 4, 207, 15],⟨areaIndex (0,2,7),true,(105797/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 200, 226, 219, 20],⟨areaIndex (1,3,8),true,(50187/500000)⟩⟩,
   .regular ⟨.polynomial 7,[209, 0, 205, 220, 25, 218, 190],⟨areaIndex (4,7,8),true,(106161/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 1, 206, 220, 25, 219, 191],⟨areaIndex (5,7,8),true,(225079/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[207, 5, 9, 220, 206, 2, 192],⟨areaIndex (7,8,9),true,(23819/250000)⟩⟩, .regular ⟨.polynomial 10,[205, 18, 218, 33, 222, 212, 190],⟨areaIndex (2,5,7),true,(105797/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[224, 209, 205, 19, 4, 213, 23],⟨areaIndex (2,3,7),true,(16029/125000)⟩⟩, .regular ⟨.polynomial 14,[242, 27, 235, 223, 240, 0, 194],⟨areaIndex (0,3,7),true,(36017/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(36017/250000)⟩, ⟨areaIndex (2,3,7),true,(16029/125000)⟩, ⟨areaIndex (2,5,7),true,(105797/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(23819/250000)⟩, ⟨areaIndex (5,7,8),true,(225079/1000000)⟩, ⟨areaIndex (4,7,8),true,(106161/500000)⟩,
   ⟨areaIndex (1,3,8),true,(50187/500000)⟩, ⟨areaIndex (0,2,7),true,(105797/1000000)⟩, ⟨areaIndex (0,1,3),true,(175699/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1291/4000)⟩, ⟨areaIndex (1,2,8),true,(165811/500000)⟩, ⟨areaIndex (1,2,3),true,(69053/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[7, 0, 1],⟨areaIndex (0,2,3),true,(378097/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 21, 212],⟨areaIndex (0,2,8),true,(345667/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 226, 3],⟨areaIndex (1,2,3),true,(345289/1000000)⟩⟩, .regular ⟨.polynomial 19,[218, 214, 8],⟨areaIndex (2,4,8),true,(199161/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 215, 8],⟨areaIndex (2,5,8),true,(105969/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 215, 208],⟨areaIndex (2,5,9),true,(291797/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[213, 211, 11],⟨areaIndex (3,4,7),true,(199161/500000)⟩⟩, .regular ⟨.polynomial 37,[15],⟨areaIndex (0,3,4),false,(824301/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(345289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 216, 240, 242, 250, 202],⟨areaIndex (1,4,8),false,(136117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[2, 217, 241, 243, 9, 228],⟨areaIndex (2,3,8),true,(120957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[3, 218, 242, 244, 247, 203],⟨areaIndex (2,4,8),false,(311531/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(311531/500000)⟩, ⟨areaIndex (2,3,8),true,(120957/1000000)⟩, ⟨areaIndex (1,4,8),false,(136117/200000)⟩,
   ⟨areaIndex (1,2,5),true,(345289/1000000)⟩, ⟨areaIndex (0,3,4),false,(824301/1000000)⟩, ⟨areaIndex (3,4,7),true,(199161/500000)⟩,
   ⟨areaIndex (2,5,9),true,(291797/1000000)⟩, ⟨areaIndex (2,5,8),true,(105969/250000)⟩, ⟨areaIndex (2,4,8),true,(199161/500000)⟩,
   ⟨areaIndex (1,2,3),true,(345289/1000000)⟩, ⟨areaIndex (0,2,8),true,(345667/1000000)⟩, ⟨areaIndex (0,2,3),true,(378097/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[211, 218, 242, 245, 30, 236, 29],⟨areaIndex (1,7,8),true,(114597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[210, 16, 242, 33, 256, 23, 240],⟨areaIndex (1,2,7),true,(24817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 15, 238, 0, 29, 12, 247],⟨areaIndex (0,7,8),true,(146939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[209, 226, 2, 1, 24, 231, 219],⟨areaIndex (3,7,9),true,(136759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[208, 9, 231, 17, 259, 24, 257],⟨areaIndex (0,1,7),true,(103867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[209, 10, 232, 18, 8, 242, 238],⟨areaIndex (1,5,7),true,(1433/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[210, 11, 233, 19, 185, 226],⟨areaIndex (3,5,7),false,(6591/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[211, 226, 15, 8, 262, 27, 260],⟨areaIndex (0,1,8),true,(33301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 25, 231, 235, 256, 18],⟨areaIndex (0,2,7),true,(26451/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 25, 226, 227, 237, 15, 231],⟨areaIndex (2,8,9),true,(2421/20000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 7, 233],⟨areaIndex (0,2,8),true,(345743/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 247, 24],⟨areaIndex (1,2,3),true,(345317/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(345317/1000000)⟩, ⟨areaIndex (0,2,8),true,(345743/1000000)⟩, ⟨areaIndex (2,8,9),true,(2421/20000)⟩,
   ⟨areaIndex (0,2,7),true,(26451/250000)⟩, ⟨areaIndex (0,1,8),true,(33301/250000)⟩, ⟨areaIndex (3,5,7),false,(6591/10000)⟩,
   ⟨areaIndex (1,5,7),true,(1433/5000)⟩, ⟨areaIndex (0,1,7),true,(103867/1000000)⟩, ⟨areaIndex (3,7,9),true,(136759/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(146939/1000000)⟩, ⟨areaIndex (1,2,7),true,(24817/200000)⟩, ⟨areaIndex (1,7,8),true,(114597/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[10, 11, 235],⟨areaIndex (1,2,8),true,(165841/500000)⟩⟩, .regular ⟨.polynomial 28,[249, 244, 9],⟨areaIndex (1,3,9),true,(322759/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[269, 252, 267, 2, 221],⟨areaIndex (0,1,3),true,(43927/250000)⟩⟩, .regular ⟨.polynomial 30,[263, 238, 4, 242, 15],⟨areaIndex (0,2,7),true,(21163/200000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 235, 261, 254, 20],⟨areaIndex (1,3,8),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 7,[244, 0, 240, 255, 25, 253, 225],⟨areaIndex (4,7,8),true,(212327/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 1, 241, 255, 25, 254, 226],⟨areaIndex (5,7,8),true,(112551/500000)⟩⟩, .regular ⟨.polynomial 31,[242, 5, 9, 255, 241, 2, 227],⟨areaIndex (7,8,9),true,(95279/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[240, 18, 253, 33, 257, 247, 225],⟨areaIndex (2,5,7),true,(52901/500000)⟩⟩, .regular ⟨.polynomial 11,[259, 244, 240, 19, 4, 248, 23],⟨areaIndex (2,3,7),true,(64119/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 19, 245],⟨areaIndex (0,2,8),true,(172877/500000)⟩⟩, .regular ⟨.polynomial 19,[250, 246, 5],⟨areaIndex (2,4,8),true,(398327/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(398327/1000000)⟩, ⟨areaIndex (0,2,8),true,(172877/500000)⟩, ⟨areaIndex (2,3,7),true,(64119/500000)⟩,
   ⟨areaIndex (2,5,7),true,(52901/500000)⟩, ⟨areaIndex (7,8,9),true,(95279/1000000)⟩, ⟨areaIndex (5,7,8),true,(112551/500000)⟩,
   ⟨areaIndex (4,7,8),true,(212327/1000000)⟩, ⟨areaIndex (1,3,8),true,(100379/1000000)⟩, ⟨areaIndex (0,2,7),true,(21163/200000)⟩,
   ⟨areaIndex (0,1,3),true,(43927/250000)⟩, ⟨areaIndex (1,3,9),true,(322759/1000000)⟩, ⟨areaIndex (1,2,8),true,(165841/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[3, 246, 239],⟨areaIndex (2,5,9),true,(145901/500000)⟩⟩, .regular ⟨.polynomial 22,[244, 242, 7],⟨areaIndex (3,4,7),true,(398327/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11],⟨areaIndex (0,3,4),false,(206073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[0, 246, 270, 272, 12, 265],⟨areaIndex (1,3,8),true,(5019/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[1, 247, 271, 273, 281, 233],⟨areaIndex (1,4,8),false,(340291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[240, 247, 271, 274, 24, 265, 23],⟨areaIndex (1,7,8),true,(22921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[239, 10, 271, 27, 285, 17, 269],⟨areaIndex (1,2,7),true,(124093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[239, 9, 267, 0, 23, 8, 276],⟨areaIndex (0,7,8),true,(1837/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[238, 255, 2, 1, 18, 260, 248],⟨areaIndex (3,7,9),true,(136761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[237, 7, 260, 11, 288, 18, 286],⟨areaIndex (0,1,7),true,(25967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[238, 8, 261, 12, 213, 254],⟨areaIndex (3,5,7),false,(659093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[0, 16, 252, 253, 263, 10, 257],⟨areaIndex (2,8,9),true,(121051/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(121051/1000000)⟩, ⟨areaIndex (3,5,7),false,(659093/1000000)⟩, ⟨areaIndex (0,1,7),true,(25967/250000)⟩,
   ⟨areaIndex (3,7,9),true,(136761/1000000)⟩, ⟨areaIndex (0,7,8),true,(1837/12500)⟩, ⟨areaIndex (1,2,7),true,(124093/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22921/200000)⟩, ⟨areaIndex (1,4,8),false,(340291/500000)⟩, ⟨areaIndex (1,3,8),true,(5019/50000)⟩,
   ⟨areaIndex (0,3,4),false,(206073/250000)⟩, ⟨areaIndex (3,4,7),true,(398327/1000000)⟩, ⟨areaIndex (2,5,9),true,(145901/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 27,[5, 6, 259],⟨areaIndex (1,2,8),true,(165849/500000)⟩⟩, .regular ⟨.polynomial 28,[273, 268, 4],⟨areaIndex (1,3,9),true,(322761/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[265, 10, 261, 276, 14, 274, 246],⟨areaIndex (4,7,8),true,(26541/125000)⟩⟩, .regular ⟨.polynomial 31,[262, 1, 3, 275, 261, 11, 247],⟨areaIndex (7,8,9),true,(1191/12500)⟩⟩,
   .regular ⟨.polynomial 11,[278, 263, 259, 9, 12, 267, 11],⟨areaIndex (2,3,7),true,(1603/12500)⟩⟩, .regular ⟨.polynomial 17,[10, 277, 0],⟨areaIndex (1,2,3),true,(345333/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[261, 259, 3],⟨areaIndex (3,4,7),true,(49791/125000)⟩⟩, .regular ⟨.polynomial 23,[1],⟨areaIndex (1,2,5),true,(345333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[253, 4, 285, 12, 299, 7, 283],⟨areaIndex (1,2,7),true,(24819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[249, 2, 272, 4, 1, 282, 278],⟨areaIndex (1,5,7),true,(143311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[257, 264, 288, 291, 12, 282, 0],⟨areaIndex (1,7,8),true,(114607/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 0, 270],⟨areaIndex (1,2,8),true,(165851/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(165851/500000)⟩, ⟨areaIndex (1,7,8),true,(114607/1000000)⟩, ⟨areaIndex (1,5,7),true,(143311/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24819/200000)⟩, ⟨areaIndex (1,2,5),true,(345333/1000000)⟩, ⟨areaIndex (3,4,7),true,(49791/125000)⟩,
   ⟨areaIndex (1,2,3),true,(345333/1000000)⟩, ⟨areaIndex (2,3,7),true,(1603/12500)⟩, ⟨areaIndex (7,8,9),true,(1191/12500)⟩,
   ⟨areaIndex (4,7,8),true,(26541/125000)⟩, ⟨areaIndex (1,3,9),true,(322761/1000000)⟩, ⟨areaIndex (1,2,8),true,(165849/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(1171261/2000000)⟩, ⟨areaIndex (1,2,7),true,(24819/200000)⟩,
   ⟨areaIndex (1,2,8),true,(165851/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(114607/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(1603/12500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(49791/125000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhlStage0
