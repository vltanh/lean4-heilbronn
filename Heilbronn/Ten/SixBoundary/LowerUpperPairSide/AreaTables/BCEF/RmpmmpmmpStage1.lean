module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(28959/50000)), ((21139/200000),(17963/62500)), ((487599/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(17963/62500)), ((608091/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((6031/15625),(163803/200000)), ((45081/250000),(148003/250000)), ((500817/1000000),(907/1000)), ((456337/1000000),(34197/40000)), ((71/100),(1)), ((119863/1000000),(560909/1000000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(107348491/125000000)⟩, ⟨areaIndex (1,4,5),false,(17963/62500)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(367531/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(153681341973/200000000000)⟩, ⟨areaIndex (0,1,4),false,(17963/62500)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(3796922261/6250000000)⟩,
   ⟨areaIndex (1,3,4),true,(44537/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(1020630967/3125000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(104065563/390625000)⟩, ⟨areaIndex (0,2,3),true,(178466329301/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(95593047501/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (107348491/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (17963/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (367531/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (153681341973/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (17963/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (3796922261/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (44537/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1020630967/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (104065563/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (178466329301/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (95593047501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 4 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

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

def terms15 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation16 : Relation := .fan (0,2,8) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,3,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 5 0 2 4 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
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
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27, 17],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 36, 47, 44, 12],⟨areaIndex (0,2,5),true,(116297/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 19, 39, 32, 11],⟨areaIndex (1,3,8),true,(49591/500000)⟩⟩, .regular ⟨.polynomial 3,[47, 20, 40, 27, 12],⟨areaIndex (2,3,8),true,(29483/250000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 22, 39, 28, 13],⟨areaIndex (2,4,5),true,(53887/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 22, 45, 25, 5],⟨areaIndex (0,4,8),true,(26991/200000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 3, 25, 36, 26, 34, 11],⟨areaIndex (4,7,8),true,(14617/100000)⟩⟩, .regular ⟨.polynomial 7,[46, 27, 22, 50, 44, 2, 7],⟨areaIndex (0,5,8),true,(131161/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 27, 25, 40, 5, 29, 7],⟨areaIndex (2,3,7),true,(29699/250000)⟩⟩, .regular ⟨.polynomial 9,[46, 1, 24],⟨areaIndex (0,3,5),true,(317161/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 38, 1],⟨areaIndex (1,2,3),true,(76199/250000)⟩⟩, .regular ⟨.polynomial 11,[32, 30, 4],⟨areaIndex (2,4,8),true,(33217/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(33217/100000)⟩, ⟨areaIndex (1,2,3),true,(76199/250000)⟩, ⟨areaIndex (0,3,5),true,(317161/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29699/250000)⟩, ⟨areaIndex (0,5,8),true,(131161/1000000)⟩, ⟨areaIndex (4,7,8),true,(14617/100000)⟩,
   ⟨areaIndex (0,4,8),true,(26991/200000)⟩, ⟨areaIndex (2,4,5),true,(53887/500000)⟩, ⟨areaIndex (2,3,8),true,(29483/250000)⟩,
   ⟨areaIndex (1,3,8),true,(49591/500000)⟩, ⟨areaIndex (0,2,5),true,(116297/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[29, 26, 5],⟨areaIndex (3,4,7),true,(33217/100000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(76199/250000)⟩⟩,
   .regular ⟨.polynomial 14,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[38],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 35, 50, 58, 52, 38, 29],⟨areaIndex (3,7,9),true,(115511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[26, 34, 11, 54, 64, 20],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[27, 35, 12, 55, 61, 18],⟨areaIndex (2,4,8),false,(636151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[26, 2, 52, 57, 68, 8, 50],⟨areaIndex (1,2,7),true,(118023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[25, 11, 48, 0, 65, 61, 57],⟨areaIndex (0,7,8),true,(3699/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[21, 8, 42, 12, 70, 69, 68],⟨areaIndex (0,1,7),true,(10323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[22, 9, 43, 13, 8, 51, 48],⟨areaIndex (1,5,7),true,(237047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[23, 40, 11, 19, 72, 71, 70],⟨areaIndex (0,1,8),true,(12501/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(12501/100000)⟩, ⟨areaIndex (1,5,7),true,(237047/1000000)⟩, ⟨areaIndex (0,1,7),true,(10323/100000)⟩,
   ⟨areaIndex (0,7,8),true,(3699/31250)⟩, ⟨areaIndex (1,2,7),true,(118023/1000000)⟩, ⟨areaIndex (2,4,8),false,(636151/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(115511/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(76199/250000)⟩, ⟨areaIndex (3,4,7),true,(33217/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[24, 41, 12, 20, 67, 64],⟨areaIndex (0,4,8),true,(19397/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[25, 42, 13, 21, 23, 15, 60],⟨areaIndex (0,5,8),true,(7289/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[26, 43, 14, 22, 31, 30],⟨areaIndex (1,2,8),false,(660189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[8, 20, 46, 48, 49, 43, 40],⟨areaIndex (3,7,9),true,(120191/1000000)⟩⟩,
   .support 15 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 29] ⟨areaIndex (1,2,4),true,(68299/250000)⟩, .regular ⟨.polynomial 16,[71, 8, 48],⟨areaIndex (0,2,8),true,(19023/62500)⟩⟩,
   .regular ⟨.polynomial 17,[67, 5, 47],⟨areaIndex (0,3,4),true,(42647/125000)⟩⟩, .regular ⟨.polynomial 18,[68, 5, 46],⟨areaIndex (0,3,5),true,(14729/40000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 57, 4],⟨areaIndex (1,3,9),true,(306191/1000000)⟩⟩, .regular ⟨.polynomial 20,[81, 20, 2, 61, 36],⟨areaIndex (0,3,7),true,(99087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 52, 60, 58, 37],⟨areaIndex (2,4,5),true,(110431/1000000)⟩⟩, .regular ⟨.polynomial 22,[81, 58, 3, 21, 37],⟨areaIndex (0,2,5),true,(17853/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(17853/100000)⟩, ⟨areaIndex (2,4,5),true,(110431/1000000)⟩, ⟨areaIndex (0,3,7),true,(99087/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(306191/1000000)⟩, ⟨areaIndex (0,3,5),true,(14729/40000)⟩, ⟨areaIndex (0,3,4),true,(42647/125000)⟩,
   ⟨areaIndex (0,2,8),true,(19023/62500)⟩, ⟨areaIndex (1,2,4),true,(68299/250000)⟩, ⟨areaIndex (3,7,9),true,(120191/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(660189/1000000)⟩, ⟨areaIndex (0,5,8),true,(7289/40000)⟩, ⟨areaIndex (0,4,8),true,(19397/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 6,[57, 33, 55, 66, 24, 64, 41],⟨areaIndex (4,7,8),true,(30659/200000)⟩⟩, .regular ⟨.polynomial 7,[5, 25, 52, 80, 74, 2, 37],⟨areaIndex (0,5,8),true,(91617/500000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 57, 55, 18, 35, 59, 20],⟨areaIndex (2,3,7),true,(3171/25000)⟩⟩, .regular ⟨.polynomial 23,[82, 54, 27, 7, 9, 57, 24],⟨areaIndex (0,4,8),true,(193379/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[77, 0, 57],⟨areaIndex (0,3,4),true,(379379/1000000)⟩⟩, .regular ⟨.polynomial 9,[78, 3, 56],⟨areaIndex (0,3,5),true,(184617/500000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 70, 3],⟨areaIndex (1,2,3),true,(337863/1000000)⟩⟩, .regular ⟨.polynomial 25,[43, 4, 64],⟨areaIndex (3,4,7),false,(159737/250000)⟩⟩,
   .regular ⟨.polynomial 11,[65, 63, 7],⟨areaIndex (2,4,8),true,(67859/200000)⟩⟩, .regular ⟨.polynomial 12,[62, 59, 8],⟨areaIndex (3,4,7),true,(67859/200000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(337863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[55, 62, 9, 84, 25, 75, 24],⟨areaIndex (1,7,8),true,(109301/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(109301/1000000)⟩, ⟨areaIndex (1,2,5),true,(337863/1000000)⟩, ⟨areaIndex (3,4,7),true,(67859/200000)⟩,
   ⟨areaIndex (2,4,8),true,(67859/200000)⟩, ⟨areaIndex (3,4,7),false,(159737/250000)⟩, ⟨areaIndex (1,2,3),true,(337863/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(184617/500000)⟩, ⟨areaIndex (0,3,4),true,(379379/1000000)⟩, ⟨areaIndex (0,4,8),true,(193379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3171/25000)⟩, ⟨areaIndex (0,5,8),true,(91617/500000)⟩, ⟨areaIndex (4,7,8),true,(30659/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[55, 20, 81, 14, 97, 5, 79],⟨areaIndex (1,2,7),true,(12193/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 10, 77, 0, 25, 19, 86],⟨areaIndex (0,7,8),true,(63587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[23, 69, 2, 1, 17, 72, 63],⟨areaIndex (3,7,9),true,(123031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[51, 5, 72, 12, 100, 99, 98],⟨areaIndex (0,1,7),true,(103349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[52, 6, 73, 13, 5, 81, 78],⟨areaIndex (1,5,7),true,(251763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[53, 70, 8, 49, 102, 101, 100],⟨areaIndex (0,1,8),true,(125659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[54, 71, 9, 50, 18, 12, 89],⟨areaIndex (0,5,8),true,(105699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[55, 72, 10, 51, 60, 59],⟨areaIndex (1,2,8),false,(65951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 19, 70, 73, 80, 17],⟨areaIndex (2,3,8),true,(59737/500000)⟩⟩, .regular ⟨.polynomial 16,[99, 7, 76],⟨areaIndex (0,2,8),true,(156587/500000)⟩⟩,
   .regular ⟨.polynomial 18,[95, 3, 73],⟨areaIndex (0,3,5),true,(198699/500000)⟩⟩, .regular ⟨.polynomial 19,[87, 84, 8],⟨areaIndex (1,3,9),true,(309031/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(309031/1000000)⟩, ⟨areaIndex (0,3,5),true,(198699/500000)⟩, ⟨areaIndex (0,2,8),true,(156587/500000)⟩,
   ⟨areaIndex (2,3,8),true,(59737/500000)⟩, ⟨areaIndex (1,2,8),false,(65951/100000)⟩, ⟨areaIndex (0,5,8),true,(105699/500000)⟩,
   ⟨areaIndex (0,1,8),true,(125659/1000000)⟩, ⟨areaIndex (1,5,7),true,(251763/1000000)⟩, ⟨areaIndex (0,1,7),true,(103349/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(123031/1000000)⟩, ⟨areaIndex (0,7,8),true,(63587/500000)⟩, ⟨areaIndex (1,2,7),true,(12193/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[108, 14, 19, 88, 63],⟨areaIndex (0,3,7),true,(13053/125000)⟩⟩, .regular ⟨.polynomial 22,[107, 84, 2, 14, 63],⟨areaIndex (0,2,5),true,(200781/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 59, 81, 92, 17, 90, 67],⟨areaIndex (4,7,8),true,(154249/1000000)⟩⟩, .regular ⟨.polynomial 8,[93, 82, 80, 14, 60, 84, 45],⟨areaIndex (2,3,7),true,(127373/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[107, 79, 19, 5, 6, 82, 49],⟨areaIndex (0,4,8),true,(26011/125000)⟩⟩, .regular ⟨.polynomial 24,[102, 0, 82],⟨areaIndex (0,3,4),true,(49261/125000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 94, 2],⟨areaIndex (1,2,3),true,(342303/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 3, 88],⟨areaIndex (3,4,7),false,(127683/200000)⟩⟩,
   .regular ⟨.polynomial 11,[89, 87, 5],⟨areaIndex (2,4,8),true,(340249/1000000)⟩⟩, .regular ⟨.polynomial 12,[86, 83, 6],⟨areaIndex (3,4,7),true,(340249/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(342303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[79, 86, 16, 108, 19, 99, 18],⟨areaIndex (1,7,8),true,(110869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(110869/1000000)⟩, ⟨areaIndex (1,2,5),true,(342303/1000000)⟩, ⟨areaIndex (3,4,7),true,(340249/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(340249/1000000)⟩, ⟨areaIndex (3,4,7),false,(127683/200000)⟩, ⟨areaIndex (1,2,3),true,(342303/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(49261/125000)⟩, ⟨areaIndex (0,4,8),true,(26011/125000)⟩, ⟨areaIndex (2,3,7),true,(127373/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(154249/1000000)⟩, ⟨areaIndex (0,2,5),true,(200781/1000000)⟩, ⟨areaIndex (0,3,7),true,(13053/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[79, 21, 105, 11, 121, 5, 103],⟨areaIndex (1,2,7),true,(24491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[78, 9, 101, 0, 19, 15, 110],⟨areaIndex (0,7,8),true,(64249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[18, 93, 2, 1, 14, 96, 87],⟨areaIndex (3,7,9),true,(123463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[75, 5, 96, 11, 124, 123, 122],⟨areaIndex (0,1,7),true,(25839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[76, 6, 97, 12, 5, 105, 102],⟨areaIndex (1,5,7),true,(12689/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[77, 94, 8, 20, 126, 125, 124],⟨areaIndex (0,1,8),true,(125769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[78, 95, 9, 21, 16, 19, 113],⟨areaIndex (0,5,8),true,(225273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[79, 96, 10, 22, 84, 83],⟨areaIndex (1,2,8),false,(659419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 17, 94, 97, 104, 16],⟨areaIndex (2,3,8),true,(29913/250000)⟩⟩, .regular ⟨.polynomial 16,[123, 7, 100],⟨areaIndex (0,2,8),true,(157249/500000)⟩⟩,
   .regular ⟨.polynomial 18,[119, 3, 97],⟨areaIndex (0,3,5),true,(411273/1000000)⟩⟩, .regular ⟨.polynomial 19,[111, 108, 8],⟨areaIndex (1,3,9),true,(309463/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(309463/1000000)⟩, ⟨areaIndex (0,3,5),true,(411273/1000000)⟩, ⟨areaIndex (0,2,8),true,(157249/500000)⟩,
   ⟨areaIndex (2,3,8),true,(29913/250000)⟩, ⟨areaIndex (1,2,8),false,(659419/1000000)⟩, ⟨areaIndex (0,5,8),true,(225273/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125769/1000000)⟩, ⟨areaIndex (1,5,7),true,(12689/50000)⟩, ⟨areaIndex (0,1,7),true,(25839/250000)⟩,
   ⟨areaIndex (3,7,9),true,(123463/1000000)⟩, ⟨areaIndex (0,7,8),true,(64249/500000)⟩, ⟨areaIndex (1,2,7),true,(24491/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[132, 14, 18, 112, 87],⟨areaIndex (0,3,7),true,(13267/125000)⟩⟩, .regular ⟨.polynomial 22,[131, 108, 2, 14, 87],⟨areaIndex (0,2,5),true,(648/3125)⟩⟩,
   .regular ⟨.polynomial 6,[107, 83, 105, 116, 17, 114, 91],⟨areaIndex (4,7,8),true,(154377/1000000)⟩⟩, .regular ⟨.polynomial 8,[117, 106, 104, 14, 84, 108, 69],⟨areaIndex (2,3,7),true,(25489/200000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 116, 0],⟨areaIndex (1,2,3),true,(3429/10000)⟩⟩, .regular ⟨.polynomial 25,[89, 1, 110],⟨areaIndex (3,4,7),false,(638343/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 109, 3],⟨areaIndex (2,4,8),true,(340377/1000000)⟩⟩, .regular ⟨.polynomial 12,[108, 105, 4],⟨areaIndex (3,4,7),true,(340377/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(3429/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[101, 108, 14, 130, 17, 121, 16],⟨areaIndex (1,7,8),true,(111083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[101, 19, 127, 9, 143, 5, 125],⟨areaIndex (1,2,7),true,(4901/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[100, 7, 123, 0, 17, 13, 132],⟨areaIndex (0,7,8),true,(128699/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(128699/1000000)⟩, ⟨areaIndex (1,2,7),true,(4901/40000)⟩, ⟨areaIndex (1,7,8),true,(111083/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3429/10000)⟩, ⟨areaIndex (3,4,7),true,(340377/1000000)⟩, ⟨areaIndex (2,4,8),true,(340377/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(638343/1000000)⟩, ⟨areaIndex (1,2,3),true,(3429/10000)⟩, ⟨areaIndex (2,3,7),true,(25489/200000)⟩,
   ⟨areaIndex (4,7,8),true,(154377/1000000)⟩, ⟨areaIndex (0,2,5),true,(648/3125)⟩, ⟨areaIndex (0,3,7),true,(13267/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 115, 2, 1, 12, 118, 109],⟨areaIndex (3,7,9),true,(15441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[97, 5, 118, 9, 146, 145, 144],⟨areaIndex (0,1,7),true,(103357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[98, 6, 119, 10, 5, 127, 124],⟨areaIndex (1,5,7),true,(63513/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[99, 116, 8, 18, 148, 147, 146],⟨areaIndex (0,1,8),true,(125783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[100, 117, 9, 19, 14, 17, 135],⟨areaIndex (0,5,8),true,(23153/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[101, 118, 10, 20, 106, 105],⟨areaIndex (1,2,8),false,(659407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 15, 116, 119, 126, 14],⟨areaIndex (2,3,8),true,(29919/250000)⟩⟩, .regular ⟨.polynomial 16,[145, 7, 122],⟨areaIndex (0,2,8),true,(314699/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 3, 119],⟨areaIndex (0,3,5),true,(41753/100000)⟩⟩, .regular ⟨.polynomial 26,[10, 11, 124],⟨areaIndex (1,2,8),true,(20413/62500)⟩⟩,
   .regular ⟨.polynomial 19,[134, 131, 9],⟨areaIndex (1,3,9),true,(38691/125000)⟩⟩, .regular ⟨.polynomial 22,[153, 130, 2, 14, 109],⟨areaIndex (0,2,5),true,(8391/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(8391/40000)⟩, ⟨areaIndex (1,3,9),true,(38691/125000)⟩, ⟨areaIndex (1,2,8),true,(20413/62500)⟩,
   ⟨areaIndex (0,3,5),true,(41753/100000)⟩, ⟨areaIndex (0,2,8),true,(314699/1000000)⟩, ⟨areaIndex (2,3,8),true,(29919/250000)⟩,
   ⟨areaIndex (1,2,8),false,(659407/1000000)⟩, ⟨areaIndex (0,5,8),true,(23153/100000)⟩, ⟨areaIndex (0,1,8),true,(125783/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(63513/250000)⟩, ⟨areaIndex (0,1,7),true,(103357/1000000)⟩, ⟨areaIndex (3,7,9),true,(15441/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[129, 105, 127, 138, 17, 136, 113],⟨areaIndex (4,7,8),true,(77197/500000)⟩⟩, .regular ⟨.polynomial 8,[139, 128, 126, 14, 106, 130, 91],⟨areaIndex (2,3,7),true,(63727/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 138, 0],⟨areaIndex (1,2,3),true,(342979/1000000)⟩⟩, .regular ⟨.polynomial 25,[111, 1, 132],⟨areaIndex (3,4,7),false,(319167/500000)⟩⟩,
   .regular ⟨.polynomial 11,[133, 131, 3],⟨areaIndex (2,4,8),true,(170197/500000)⟩⟩, .regular ⟨.polynomial 12,[130, 127, 4],⟨areaIndex (3,4,7),true,(170197/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(342979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[123, 130, 14, 152, 17, 143, 16],⟨areaIndex (1,7,8),true,(111111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[122, 128, 149, 20, 165, 10, 147],⟨areaIndex (1,2,7),true,(30639/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 7, 145, 0, 17, 13, 154],⟨areaIndex (0,7,8),true,(128729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 137, 2, 1, 11, 140, 131],⟨areaIndex (3,7,9),true,(61769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[119, 5, 140, 9, 168, 167, 166],⟨areaIndex (0,1,7),true,(51679/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51679/500000)⟩, ⟨areaIndex (3,7,9),true,(61769/500000)⟩, ⟨areaIndex (0,7,8),true,(128729/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30639/250000)⟩, ⟨areaIndex (1,7,8),true,(111111/1000000)⟩, ⟨areaIndex (1,2,5),true,(342979/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(170197/500000)⟩, ⟨areaIndex (2,4,8),true,(170197/500000)⟩, ⟨areaIndex (3,4,7),false,(319167/500000)⟩,
   ⟨areaIndex (1,2,3),true,(342979/1000000)⟩, ⟨areaIndex (2,3,7),true,(63727/500000)⟩, ⟨areaIndex (4,7,8),true,(77197/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[120, 6, 141, 10, 5, 149, 146],⟨areaIndex (1,5,7),true,(31761/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[121, 138, 8, 18, 170, 169, 168],⟨areaIndex (0,1,8),true,(25157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[122, 139, 9, 19, 14, 17, 157],⟨areaIndex (0,5,8),true,(117139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[123, 140, 10, 20, 128, 127],⟨areaIndex (1,2,8),false,(131881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 15, 138, 141, 148, 14],⟨areaIndex (2,3,8),true,(119679/1000000)⟩⟩, .regular ⟨.polynomial 16,[167, 7, 144],⟨areaIndex (0,2,8),true,(314729/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[163, 3, 141],⟨areaIndex (0,3,5),true,(210139/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 11, 146],⟨areaIndex (1,2,8),true,(326667/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[156, 153, 9],⟨areaIndex (1,3,9),true,(154769/500000)⟩⟩, .regular ⟨.polynomial 22,[175, 152, 2, 14, 131],⟨areaIndex (0,2,5),true,(5269/25000)⟩⟩,
   .regular ⟨.polynomial 6,[151, 127, 149, 160, 17, 158, 135],⟨areaIndex (4,7,8),true,(154397/1000000)⟩⟩, .regular ⟨.polynomial 8,[161, 150, 148, 14, 128, 152, 113],⟨areaIndex (2,3,7),true,(63729/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(63729/500000)⟩, ⟨areaIndex (4,7,8),true,(154397/1000000)⟩, ⟨areaIndex (0,2,5),true,(5269/25000)⟩,
   ⟨areaIndex (1,3,9),true,(154769/500000)⟩, ⟨areaIndex (1,2,8),true,(326667/1000000)⟩, ⟨areaIndex (0,3,5),true,(210139/500000)⟩,
   ⟨areaIndex (0,2,8),true,(314729/1000000)⟩, ⟨areaIndex (2,3,8),true,(119679/1000000)⟩, ⟨areaIndex (1,2,8),false,(131881/200000)⟩,
   ⟨areaIndex (0,5,8),true,(117139/500000)⟩, ⟨areaIndex (0,1,8),true,(25157/200000)⟩, ⟨areaIndex (1,5,7),true,(31761/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 10,[15, 160, 0],⟨areaIndex (1,2,3),true,(171507/500000)⟩⟩, .regular ⟨.polynomial 25,[133, 1, 154],⟨areaIndex (3,4,7),false,(63833/100000)⟩⟩,
   .regular ⟨.polynomial 11,[155, 153, 3],⟨areaIndex (2,4,8),true,(340397/1000000)⟩⟩, .regular ⟨.polynomial 12,[152, 149, 4],⟨areaIndex (3,4,7),true,(340397/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(171507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[145, 152, 14, 174, 17, 165, 16],⟨areaIndex (1,7,8),true,(22223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[144, 150, 171, 20, 187, 10, 169],⟨areaIndex (1,2,7),true,(122563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[144, 7, 167, 0, 17, 13, 176],⟨areaIndex (0,7,8),true,(64367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[16, 159, 2, 1, 11, 162, 153],⟨areaIndex (3,7,9),true,(123539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[141, 5, 162, 9, 4, 170, 167],⟨areaIndex (1,5,7),true,(254103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[142, 159, 7, 17, 12, 15, 177],⟨areaIndex (0,5,8),true,(9419/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 12, 157, 160, 167, 11],⟨areaIndex (2,3,8),true,(374/3125)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(374/3125)⟩, ⟨areaIndex (0,5,8),true,(9419/40000)⟩, ⟨areaIndex (1,5,7),true,(254103/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(123539/1000000)⟩, ⟨areaIndex (0,7,8),true,(64367/500000)⟩, ⟨areaIndex (1,2,7),true,(122563/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(22223/200000)⟩, ⟨areaIndex (1,2,5),true,(171507/500000)⟩, ⟨areaIndex (3,4,7),true,(340397/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(340397/1000000)⟩, ⟨areaIndex (3,4,7),false,(63833/100000)⟩, ⟨areaIndex (1,2,3),true,(171507/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[181, 1, 159],⟨areaIndex (0,3,5),true,(16859/40000)⟩⟩, .regular ⟨.polynomial 26,[6, 7, 164],⟨areaIndex (1,2,8),true,(163339/500000)⟩⟩,
   .regular ⟨.polynomial 19,[174, 171, 5],⟨areaIndex (1,3,9),true,(309539/1000000)⟩⟩, .regular ⟨.polynomial 22,[193, 170, 2, 10, 149],⟨areaIndex (0,2,5),true,(211189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[178, 167, 165, 9, 145, 169, 130],⟨areaIndex (2,3,7),true,(127459/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 177, 0],⟨areaIndex (1,2,3),true,(171511/500000)⟩⟩,
   .regular ⟨.polynomial 13,[0],⟨areaIndex (1,2,5),true,(171511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[159, 166, 8, 188, 31, 179, 9],⟨areaIndex (1,7,8),true,(111117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[158, 164, 185, 12, 201, 6, 183],⟨areaIndex (1,2,7),true,(30641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[153, 170, 18, 9, 5, 8, 188],⟨areaIndex (0,5,8),true,(58999/250000)⟩⟩,
   .regular ⟨.polynomial 18,[191, 0, 169],⟨areaIndex (0,3,5),true,(105499/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 3, 174],⟨areaIndex (1,2,8),true,(326681/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(326681/1000000)⟩, ⟨areaIndex (0,3,5),true,(105499/250000)⟩, ⟨areaIndex (0,5,8),true,(58999/250000)⟩,
   ⟨areaIndex (1,2,7),true,(30641/250000)⟩, ⟨areaIndex (1,7,8),true,(111117/1000000)⟩, ⟨areaIndex (1,2,5),true,(171511/500000)⟩,
   ⟨areaIndex (1,2,3),true,(171511/500000)⟩, ⟨areaIndex (2,3,7),true,(127459/1000000)⟩, ⟨areaIndex (0,2,5),true,(211189/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(309539/1000000)⟩, ⟨areaIndex (1,2,8),true,(163339/500000)⟩, ⟨areaIndex (0,3,5),true,(16859/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[202, 179, 1, 5, 158],⟨areaIndex (0,2,5),true,(211373/1000000)⟩⟩, .regular ⟨.polynomial 8,[187, 176, 174, 4, 154, 178, 139],⟨areaIndex (2,3,7),true,(6373/50000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 186, 0],⟨areaIndex (1,2,3),true,(21439/62500)⟩⟩, .regular ⟨.polynomial 25,[159, 1, 180],⟨areaIndex (3,4,7),false,(79791/125000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(21439/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[167, 173, 194, 21, 210, 5, 192],⟨areaIndex (1,2,7),true,(24513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[162, 179, 27, 18, 5, 7, 197],⟨areaIndex (0,5,8),true,(118111/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 32, 177, 180, 187, 5],⟨areaIndex (2,3,8),true,(119681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[201, 1, 179],⟨areaIndex (0,3,5),true,(211111/500000)⟩⟩, .regular ⟨.polynomial 26,[3, 13, 184],⟨areaIndex (1,2,8),true,(163341/500000)⟩⟩,
   .regular ⟨.polynomial 22,[212, 189, 1, 5, 168],⟨areaIndex (0,2,5),true,(52863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[167, 184, 32, 3, 0, 2, 202],⟨areaIndex (0,5,8),true,(1477/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1477/6250)⟩, ⟨areaIndex (0,2,5),true,(52863/250000)⟩, ⟨areaIndex (1,2,8),true,(163341/500000)⟩,
   ⟨areaIndex (0,3,5),true,(211111/500000)⟩, ⟨areaIndex (2,3,8),true,(119681/1000000)⟩, ⟨areaIndex (0,5,8),true,(118111/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24513/200000)⟩, ⟨areaIndex (1,2,5),true,(21439/62500)⟩, ⟨areaIndex (3,4,7),false,(79791/125000)⟩,
   ⟨areaIndex (1,2,3),true,(21439/62500)⟩, ⟨areaIndex (2,3,7),true,(6373/50000)⟩, ⟨areaIndex (0,2,5),true,(211373/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[205, 0, 183],⟨areaIndex (0,3,5),true,(5279/12500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5279/12500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5279/12500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(163341/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(309539/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(6373/50000)⟩, ⟨areaIndex (2,4,8),true,(340397/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(340397/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpStage1
