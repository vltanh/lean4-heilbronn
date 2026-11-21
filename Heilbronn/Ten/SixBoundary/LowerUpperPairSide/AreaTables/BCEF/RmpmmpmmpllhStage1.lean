module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(286363/1000000)), ((497519/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(286363/1000000)), ((38033/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(196859/250000)), ((212863/1000000),(285341/500000)), ((352143/500000),(907/1000)), ((111057/200000),(833761/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,3,4),false,(107233171/125000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(356949/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(1487782677883/2000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(405116432159/500000000000)⟩, ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(417923/1000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(607821542479/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(713637/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(182942866359/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(25581445373/80000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(75262137709/250000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(45107744473/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(32609940277/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107233171/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (405116432159/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (417923/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (607821542479/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (713637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (182942866359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (25581445373/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (75262137709/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45107744473/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 2 4 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 1 3 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,2,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 0 1 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 36, 17],⟨areaIndex (0,3,4),true,(63221/125000)⟩⟩, .regular ⟨.polynomial 1,[39, 36, 16],⟨areaIndex (0,3,5),true,(184471/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 29, 19],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[48, 21, 2, 31, 4],⟨areaIndex (0,3,7),true,(106021/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 21, 42, 34, 11],⟨areaIndex (1,3,8),true,(99299/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 0, 24, 35, 25, 33, 8],⟨areaIndex (4,7,8),true,(5853/40000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 31, 21, 50, 44, 32, 7],⟨areaIndex (0,5,8),true,(38879/200000)⟩⟩, .regular ⟨.polynomial 7,[37, 26, 24, 39, 2, 28, 4],⟨areaIndex (2,3,7),true,(29737/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 1, 23],⟨areaIndex (0,3,5),true,(76079/200000)⟩⟩, .regular ⟨.polynomial 9,[5, 42, 22],⟨areaIndex (0,3,9),true,(292021/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 38, 2],⟨areaIndex (1,2,3),true,(76237/250000)⟩⟩, .regular ⟨.polynomial 11,[32, 30, 5],⟨areaIndex (2,4,8),true,(13293/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13293/40000)⟩, ⟨areaIndex (1,2,3),true,(76237/250000)⟩, ⟨areaIndex (0,3,9),true,(292021/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(76079/200000)⟩, ⟨areaIndex (2,3,7),true,(29737/250000)⟩, ⟨areaIndex (0,5,8),true,(38879/200000)⟩,
   ⟨areaIndex (4,7,8),true,(5853/40000)⟩, ⟨areaIndex (1,3,8),true,(99299/1000000)⟩, ⟨areaIndex (0,3,7),true,(106021/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,5),true,(184471/500000)⟩, ⟨areaIndex (0,3,4),true,(63221/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 26, 6],⟨areaIndex (3,4,7),true,(13293/40000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(76237/250000)⟩⟩,
   .regular ⟨.polynomial 14,[37],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[23, 34, 49, 55, 5, 37, 27],⟨areaIndex (3,7,9),true,(117881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[23, 33, 52, 54, 60, 17],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[24, 34, 53, 55, 58, 17],⟨areaIndex (2,4,8),false,(156209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[23, 2, 51, 14, 64, 7, 49],⟨areaIndex (1,2,7),true,(118041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[22, 11, 47, 0, 61, 58, 57],⟨areaIndex (0,7,8),true,(1989/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[21, 37, 45, 15, 66, 30, 29],⟨areaIndex (0,2,8),false,(185093/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[22, 38, 46, 16, 64, 12, 58],⟨areaIndex (0,5,8),true,(28413/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 9, 43, 14, 68, 67, 66],⟨areaIndex (0,1,7),true,(103243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[23, 10, 44, 15, 9, 52, 49],⟨areaIndex (1,5,7),true,(237317/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(237317/1000000)⟩, ⟨areaIndex (0,1,7),true,(103243/1000000)⟩, ⟨areaIndex (0,5,8),true,(28413/125000)⟩,
   ⟨areaIndex (0,2,8),false,(185093/250000)⟩, ⟨areaIndex (0,7,8),true,(1989/15625)⟩, ⟨areaIndex (1,2,7),true,(118041/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(156209/250000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(117881/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(76237/250000)⟩, ⟨areaIndex (3,4,7),true,(13293/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 18, 43, 45, 65, 63],⟨areaIndex (0,2,7),true,(49259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[7, 19, 44, 46, 47, 41, 37],⟨areaIndex (3,7,9),true,(30171/250000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 6, 45],⟨areaIndex (0,2,8),true,(159407/500000)⟩⟩, .regular ⟨.polynomial 1,[65, 5, 42],⟨areaIndex (0,3,5),true,(51663/125000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 47, 1, 49, 10],⟨areaIndex (0,2,7),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 3,[74, 16, 28, 57, 30],⟨areaIndex (0,3,7),true,(14529/125000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 25, 49, 60, 18, 58, 33],⟨areaIndex (4,7,8),true,(153471/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 50, 48, 12, 26, 52, 14],⟨areaIndex (2,3,7),true,(127001/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 12, 51],⟨areaIndex (0,2,8),true,(160729/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 66, 7],⟨areaIndex (0,3,9),true,(82479/250000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 62, 2],⟨areaIndex (1,2,3),true,(169021/500000)⟩⟩, .regular ⟨.polynomial 11,[56, 54, 4],⟨areaIndex (2,4,8),true,(339471/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(339471/1000000)⟩, ⟨areaIndex (1,2,3),true,(169021/500000)⟩, ⟨areaIndex (0,3,9),true,(82479/250000)⟩,
   ⟨areaIndex (0,2,8),true,(160729/500000)⟩, ⟨areaIndex (2,3,7),true,(127001/1000000)⟩, ⟨areaIndex (4,7,8),true,(153471/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(14529/125000)⟩, ⟨areaIndex (0,2,7),true,(50581/500000)⟩, ⟨areaIndex (0,3,5),true,(51663/125000)⟩,
   ⟨areaIndex (0,2,8),true,(159407/500000)⟩, ⟨areaIndex (3,7,9),true,(30171/250000)⟩, ⟨areaIndex (0,2,7),true,(49259/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[53, 50, 5],⟨areaIndex (3,4,7),true,(339471/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(169021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 57, 18, 9, 4, 60, 50],⟨areaIndex (3,7,9),true,(122759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[45, 54, 17, 77, 16, 67, 15],⟨areaIndex (1,7,8),true,(109331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 1, 73, 10, 86, 5, 71],⟨areaIndex (1,2,7),true,(121951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 9, 69, 0, 83, 8, 79],⟨areaIndex (0,7,8),true,(65233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[43, 59, 67, 37, 85, 14, 79],⟨areaIndex (0,5,8),true,(242683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 6, 64, 11, 89, 88, 87],⟨areaIndex (0,1,7),true,(51681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 7, 65, 12, 6, 73, 70],⟨areaIndex (1,5,7),true,(252073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[27, 14, 64, 66, 86, 12],⟨areaIndex (0,2,7),true,(20311/200000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 4, 65],⟨areaIndex (0,2,8),true,(325021/1000000)⟩⟩, .regular ⟨.polynomial 1,[85, 4, 62],⟨areaIndex (0,3,5),true,(428683/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(428683/1000000)⟩, ⟨areaIndex (0,2,8),true,(325021/1000000)⟩, ⟨areaIndex (0,2,7),true,(20311/200000)⟩,
   ⟨areaIndex (1,5,7),true,(252073/1000000)⟩, ⟨areaIndex (0,1,7),true,(51681/500000)⟩, ⟨areaIndex (0,5,8),true,(242683/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(65233/500000)⟩, ⟨areaIndex (1,2,7),true,(121951/1000000)⟩, ⟨areaIndex (1,7,8),true,(109331/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122759/1000000)⟩, ⟨areaIndex (1,2,5),true,(169021/500000)⟩, ⟨areaIndex (3,4,7),true,(339471/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[7, 8, 67],⟨areaIndex (1,2,8),true,(162141/500000)⟩⟩, .regular ⟨.polynomial 16,[90, 68, 2, 70, 31],⟨areaIndex (0,2,7),true,(51043/500000)⟩⟩,
   .regular ⟨.polynomial 5,[71, 45, 69, 80, 14, 78, 53],⟨areaIndex (4,7,8),true,(154429/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 70, 68, 10, 46, 72, 34],⟨areaIndex (2,3,7),true,(63767/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 10, 71],⟨areaIndex (0,2,8),true,(20347/62500)⟩⟩, .regular ⟨.polynomial 10,[12, 81, 1],⟨areaIndex (1,2,3),true,(68497/200000)⟩⟩,
   .regular ⟨.polynomial 11,[75, 73, 3],⟨areaIndex (2,4,8),true,(340429/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 69, 4],⟨areaIndex (3,4,7),true,(340429/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(68497/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 72, 14, 95, 13, 85, 12],⟨areaIndex (1,7,8),true,(110903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[62, 69, 91, 16, 104, 9, 89],⟨areaIndex (1,2,7),true,(123129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[62, 7, 87, 0, 101, 6, 97],⟨areaIndex (0,7,8),true,(131043/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(131043/1000000)⟩, ⟨areaIndex (1,2,7),true,(123129/1000000)⟩, ⟨areaIndex (1,7,8),true,(110903/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(68497/200000)⟩, ⟨areaIndex (3,4,7),true,(340429/1000000)⟩, ⟨areaIndex (2,4,8),true,(340429/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68497/200000)⟩, ⟨areaIndex (0,2,8),true,(20347/62500)⟩, ⟨areaIndex (2,3,7),true,(63767/500000)⟩,
   ⟨areaIndex (4,7,8),true,(154429/1000000)⟩, ⟨areaIndex (0,2,7),true,(51043/500000)⟩, ⟨areaIndex (1,2,8),true,(162141/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[61, 77, 85, 55, 103, 12, 97],⟨areaIndex (0,5,8),true,(24987/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[61, 5, 82, 9, 107, 106, 105],⟨areaIndex (0,1,7),true,(10337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[62, 6, 83, 10, 5, 91, 88],⟨areaIndex (1,5,7),true,(50819/200000)⟩⟩, .regular ⟨.polynomial 1,[101, 2, 78],⟨areaIndex (0,3,5),true,(43587/100000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 6, 83],⟨areaIndex (1,2,8),true,(40879/125000)⟩⟩, .regular ⟨.polynomial 5,[86, 60, 84, 95, 10, 93, 68],⟨areaIndex (4,7,8),true,(154557/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[111, 87, 65, 7, 110, 14, 67],⟨areaIndex (0,2,7),true,(25629/250000)⟩⟩, .regular ⟨.polynomial 7,[97, 86, 84, 8, 62, 88, 50],⟨areaIndex (2,3,7),true,(25539/200000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 8, 87],⟨areaIndex (0,2,8),true,(326559/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 97, 1],⟨areaIndex (1,2,3),true,(21489/62500)⟩⟩,
   .regular ⟨.polynomial 11,[91, 89, 4],⟨areaIndex (2,4,8),true,(340557/1000000)⟩⟩, .regular ⟨.polynomial 12,[88, 85, 5],⟨areaIndex (3,4,7),true,(340557/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(340557/1000000)⟩, ⟨areaIndex (2,4,8),true,(340557/1000000)⟩, ⟨areaIndex (1,2,3),true,(21489/62500)⟩,
   ⟨areaIndex (0,2,8),true,(326559/1000000)⟩, ⟨areaIndex (2,3,7),true,(25539/200000)⟩, ⟨areaIndex (0,2,7),true,(25629/250000)⟩,
   ⟨areaIndex (4,7,8),true,(154557/1000000)⟩, ⟨areaIndex (1,2,8),true,(40879/125000)⟩, ⟨areaIndex (0,3,5),true,(43587/100000)⟩,
   ⟨areaIndex (1,5,7),true,(50819/200000)⟩, ⟨areaIndex (0,1,7),true,(10337/100000)⟩, ⟨areaIndex (0,5,8),true,(24987/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(21489/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[79, 88, 12, 111, 11, 101, 10],⟨areaIndex (1,7,8),true,(111117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[78, 85, 107, 14, 120, 9, 105],⟨areaIndex (1,2,7),true,(123487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[78, 7, 103, 0, 117, 6, 113],⟨areaIndex (0,7,8),true,(131187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[77, 93, 101, 71, 119, 12, 113],⟨areaIndex (0,5,8),true,(63307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[77, 5, 98, 9, 123, 122, 121],⟨areaIndex (0,1,7),true,(25843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[78, 6, 99, 10, 5, 107, 104],⟨areaIndex (1,5,7),true,(127331/500000)⟩⟩, .regular ⟨.polynomial 1,[117, 2, 94],⟨areaIndex (0,3,5),true,(109807/250000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 6, 99],⟨areaIndex (1,2,8),true,(81901/250000)⟩⟩, .regular ⟨.polynomial 5,[102, 76, 100, 111, 10, 109, 84],⟨areaIndex (4,7,8),true,(77287/500000)⟩⟩,
   .regular ⟨.polynomial 19,[127, 103, 81, 7, 126, 14, 83],⟨areaIndex (0,2,7),true,(102737/1000000)⟩⟩, .regular ⟨.polynomial 7,[113, 102, 100, 8, 78, 104, 66],⟨areaIndex (2,3,7),true,(1996/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1996/15625)⟩, ⟨areaIndex (0,2,7),true,(102737/1000000)⟩, ⟨areaIndex (4,7,8),true,(77287/500000)⟩,
   ⟨areaIndex (1,2,8),true,(81901/250000)⟩, ⟨areaIndex (0,3,5),true,(109807/250000)⟩, ⟨areaIndex (1,5,7),true,(127331/500000)⟩,
   ⟨areaIndex (0,1,7),true,(25843/250000)⟩, ⟨areaIndex (0,5,8),true,(63307/250000)⟩, ⟨areaIndex (0,7,8),true,(131187/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123487/1000000)⟩, ⟨areaIndex (1,7,8),true,(111117/1000000)⟩, ⟨areaIndex (1,2,5),true,(21489/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[1, 8, 103],⟨areaIndex (0,2,8),true,(81731/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 113, 1],⟨areaIndex (1,2,3),true,(344231/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[107, 105, 4],⟨areaIndex (2,4,8),true,(170287/500000)⟩⟩, .regular ⟨.polynomial 12,[104, 101, 5],⟨areaIndex (3,4,7),true,(170287/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(344231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[95, 104, 12, 127, 11, 117, 10],⟨areaIndex (1,7,8),true,(55589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[94, 101, 123, 14, 136, 9, 121],⟨areaIndex (1,2,7),true,(61781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 7, 119, 0, 133, 6, 129],⟨areaIndex (0,7,8),true,(65619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[93, 109, 117, 87, 135, 12, 129],⟨areaIndex (0,5,8),true,(254797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[93, 5, 114, 9, 139, 138, 137],⟨areaIndex (0,1,7),true,(103373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[94, 6, 115, 10, 5, 123, 120],⟨areaIndex (1,5,7),true,(254829/1000000)⟩⟩, .regular ⟨.polynomial 1,[133, 2, 110],⟨areaIndex (0,3,5),true,(440797/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(440797/1000000)⟩, ⟨areaIndex (1,5,7),true,(254829/1000000)⟩, ⟨areaIndex (0,1,7),true,(103373/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(254797/1000000)⟩, ⟨areaIndex (0,7,8),true,(65619/500000)⟩, ⟨areaIndex (1,2,7),true,(61781/500000)⟩,
   ⟨areaIndex (1,7,8),true,(55589/500000)⟩, ⟨areaIndex (1,2,5),true,(344231/1000000)⟩, ⟨areaIndex (3,4,7),true,(170287/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170287/500000)⟩, ⟨areaIndex (1,2,3),true,(344231/1000000)⟩, ⟨areaIndex (0,2,8),true,(81731/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[5, 6, 115],⟨areaIndex (1,2,8),true,(16387/50000)⟩⟩, .regular ⟨.polynomial 5,[118, 92, 116, 127, 10, 125, 100],⟨areaIndex (4,7,8),true,(9661/62500)⟩⟩,
   .regular ⟨.polynomial 19,[143, 119, 97, 7, 142, 14, 99],⟨areaIndex (0,2,7),true,(20557/200000)⟩⟩, .regular ⟨.polynomial 7,[129, 118, 116, 8, 94, 120, 82],⟨areaIndex (2,3,7),true,(63877/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 8, 119],⟨areaIndex (0,2,8),true,(327023/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 129, 1],⟨areaIndex (1,2,3),true,(86079/250000)⟩⟩,
   .regular ⟨.polynomial 11,[123, 121, 4],⟨areaIndex (2,4,8),true,(10643/31250)⟩⟩, .regular ⟨.polynomial 12,[120, 117, 5],⟨areaIndex (3,4,7),true,(10643/31250)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(86079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[111, 120, 12, 143, 11, 133, 10],⟨areaIndex (1,7,8),true,(22239/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[110, 117, 139, 14, 152, 9, 137],⟨areaIndex (1,2,7),true,(123579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[110, 7, 135, 0, 149, 6, 145],⟨areaIndex (0,7,8),true,(32813/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32813/250000)⟩, ⟨areaIndex (1,2,7),true,(123579/1000000)⟩, ⟨areaIndex (1,7,8),true,(22239/200000)⟩,
   ⟨areaIndex (1,2,5),true,(86079/250000)⟩, ⟨areaIndex (3,4,7),true,(10643/31250)⟩, ⟨areaIndex (2,4,8),true,(10643/31250)⟩,
   ⟨areaIndex (1,2,3),true,(86079/250000)⟩, ⟨areaIndex (0,2,8),true,(327023/1000000)⟩, ⟨areaIndex (2,3,7),true,(63877/500000)⟩,
   ⟨areaIndex (0,2,7),true,(20557/200000)⟩, ⟨areaIndex (4,7,8),true,(9661/62500)⟩, ⟨areaIndex (1,2,8),true,(16387/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[109, 125, 133, 103, 151, 12, 145],⟨areaIndex (0,5,8),true,(255531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[109, 5, 130, 9, 4, 138, 135],⟨areaIndex (1,5,7),true,(254863/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[148, 1, 125],⟨areaIndex (0,3,5),true,(441531/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 5, 130],⟨areaIndex (1,2,8),true,(163887/500000)⟩⟩,
   .regular ⟨.polynomial 5,[133, 107, 131, 142, 9, 140, 115],⟨areaIndex (4,7,8),true,(154577/1000000)⟩⟩, .regular ⟨.polynomial 19,[158, 134, 112, 6, 157, 13, 114],⟨areaIndex (0,2,7),true,(25699/250000)⟩⟩,
   .regular ⟨.polynomial 7,[144, 133, 131, 7, 109, 135, 97],⟨areaIndex (2,3,7),true,(31939/250000)⟩⟩, .regular ⟨.polynomial 17,[1, 7, 134],⟨areaIndex (0,2,8),true,(40881/125000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 144, 1],⟨areaIndex (1,2,3),true,(68867/200000)⟩⟩, .regular ⟨.polynomial 12,[134, 131, 4],⟨areaIndex (3,4,7),true,(340577/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(68867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 134, 10, 157, 25, 147, 9],⟨areaIndex (1,7,8),true,(111199/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(111199/1000000)⟩, ⟨areaIndex (1,2,5),true,(68867/200000)⟩, ⟨areaIndex (3,4,7),true,(340577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68867/200000)⟩, ⟨areaIndex (0,2,8),true,(40881/125000)⟩, ⟨areaIndex (2,3,7),true,(31939/250000)⟩,
   ⟨areaIndex (0,2,7),true,(25699/250000)⟩, ⟨areaIndex (4,7,8),true,(154577/1000000)⟩, ⟨areaIndex (1,2,8),true,(163887/500000)⟩,
   ⟨areaIndex (0,3,5),true,(441531/1000000)⟩, ⟨areaIndex (1,5,7),true,(254863/1000000)⟩, ⟨areaIndex (0,5,8),true,(255531/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[124, 131, 153, 12, 166, 8, 151],⟨areaIndex (1,2,7),true,(1931/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[124, 6, 149, 0, 163, 5, 159],⟨areaIndex (0,7,8),true,(26251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[123, 139, 147, 117, 165, 11, 159],⟨areaIndex (0,5,8),true,(127937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[123, 5, 144, 8, 4, 152, 149],⟨areaIndex (1,5,7),true,(254871/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 4, 143],⟨areaIndex (1,2,8),true,(327783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 140, 2, 163, 31, 153, 1],⟨areaIndex (1,7,8),true,(139/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[130, 137, 159, 4, 172, 1, 157],⟨areaIndex (1,2,7),true,(24717/200000)⟩⟩, .regular ⟨.polynomial 18,[0, 1, 146],⟨areaIndex (1,2,8),true,(65557/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(65557/200000)⟩, ⟨areaIndex (1,2,7),true,(24717/200000)⟩, ⟨areaIndex (1,7,8),true,(139/1250)⟩,
   ⟨areaIndex (1,2,8),true,(327783/1000000)⟩, ⟨areaIndex (1,5,7),true,(254871/1000000)⟩, ⟨areaIndex (0,5,8),true,(127937/500000)⟩,
   ⟨areaIndex (0,7,8),true,(26251/200000)⟩, ⟨areaIndex (1,2,7),true,(1931/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(65557/200000)⟩, ⟨areaIndex (1,7,8),true,(139/1250)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhStage1
