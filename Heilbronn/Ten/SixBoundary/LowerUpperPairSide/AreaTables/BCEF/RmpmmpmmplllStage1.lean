module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(57089/200000)), ((50647/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(57089/200000)), ((38057/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(182147/250000)), ((212863/1000000),(8246/15625)), ((504389/1000000),(352143/500000)), ((477083/1000000),(213637/250000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(5402974747/10000000000)⟩, ⟨areaIndex (2,3,4),false,(34281317/40000000)⟩, ⟨areaIndex (1,4,8),false,(598591/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(732099231063/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(57089/200000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121619639261/200000000000)⟩, ⟨areaIndex (1,3,4),true,(142911/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(262424013309/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(196753986327/400000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(29335288167/80000000000)⟩, ⟨areaIndex (0,2,3),true,(18305385053/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (5402974747/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (34281317/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (598591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (732099231063/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (57089/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121619639261/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (142911/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (262424013309/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (196753986327/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (29335288167/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18305385053/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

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

def relation18 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (1,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 34, 15],⟨areaIndex (0,3,5),true,(79303/250000)⟩⟩, .regular ⟨.polynomial 1,[45, 36, 42, 40, 12],⟨areaIndex (0,2,5),true,(14977/100000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 22, 40, 24, 2],⟨areaIndex (0,2,7),true,(111141/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 21, 40, 30, 7],⟨areaIndex (0,3,7),true,(104577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 21, 40, 33, 13],⟨areaIndex (1,3,8),true,(49701/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 22, 41, 30, 14],⟨areaIndex (2,3,8),true,(59481/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 25, 41, 31, 15],⟨areaIndex (2,4,5),true,(29757/250000)⟩⟩, .regular ⟨.polynomial 7,[29, 2, 27, 36, 28, 34, 13],⟨areaIndex (4,7,8),true,(73231/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 29, 23, 47, 44, 1, 9],⟨areaIndex (0,5,8),true,(155973/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 29, 26, 40, 4, 31, 11],⟨areaIndex (2,3,7),true,(140909/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 1, 25],⟨areaIndex (0,3,5),true,(341973/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 43, 24],⟨areaIndex (0,3,9),true,(290577/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(290577/1000000)⟩, ⟨areaIndex (0,3,5),true,(341973/1000000)⟩, ⟨areaIndex (2,3,7),true,(140909/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(155973/1000000)⟩, ⟨areaIndex (4,7,8),true,(73231/500000)⟩, ⟨areaIndex (2,4,5),true,(29757/250000)⟩,
   ⟨areaIndex (2,3,8),true,(59481/500000)⟩, ⟨areaIndex (1,3,8),true,(49701/500000)⟩, ⟨areaIndex (0,3,7),true,(104577/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(111141/1000000)⟩, ⟨areaIndex (0,2,5),true,(14977/100000)⟩, ⟨areaIndex (0,3,5),true,(79303/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 39, 2],⟨areaIndex (1,2,3),true,(326909/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 3, 35],⟨areaIndex (3,4,7),false,(155781/250000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 34, 6],⟨areaIndex (2,4,8),true,(166231/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 29, 7],⟨areaIndex (3,4,7),true,(166231/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(326909/1000000)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 38, 51, 15, 6, 41, 30],⟨areaIndex (3,7,9),true,(59049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[26, 0, 51, 15, 63, 6, 49],⟨areaIndex (1,2,7),true,(30159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[21, 37, 5, 14, 18, 9, 55],⟨areaIndex (0,5,8),true,(97871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[21, 13, 41, 43, 44, 37, 33],⟨areaIndex (3,7,9),true,(25003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[8, 14, 36, 39, 47, 12],⟨areaIndex (2,3,8),true,(1947/15625)⟩⟩, .regular ⟨.polynomial 0,[59, 2, 38],⟨areaIndex (0,3,5),true,(190871/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(190871/500000)⟩, ⟨areaIndex (2,3,8),true,(1947/15625)⟩, ⟨areaIndex (3,7,9),true,(25003/200000)⟩,
   ⟨areaIndex (0,5,8),true,(97871/500000)⟩, ⟨areaIndex (1,2,7),true,(30159/250000)⟩, ⟨areaIndex (3,7,9),true,(59049/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(326909/1000000)⟩, ⟨areaIndex (3,4,7),true,(166231/500000)⟩,
   ⟨areaIndex (2,4,8),true,(166231/500000)⟩, ⟨areaIndex (3,4,7),false,(155781/250000)⟩, ⟨areaIndex (1,2,3),true,(326909/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 3,[67, 8, 61, 51, 28],⟨areaIndex (0,3,7),true,(22963/200000)⟩⟩, .regular ⟨.polynomial 18,[66, 49, 1, 8, 28],⟨areaIndex (0,2,5),true,(11951/62500)⟩⟩,
   .regular ⟨.polynomial 7,[48, 21, 46, 55, 11, 53, 32],⟨areaIndex (4,7,8),true,(76813/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 12, 42, 66, 63, 20, 28],⟨areaIndex (0,5,8),true,(200793/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 48, 45, 8, 23, 50, 30],⟨areaIndex (2,3,7),true,(72601/500000)⟩⟩, .regular ⟨.polynomial 10,[65, 1, 44],⟨areaIndex (0,3,5),true,(386793/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 57, 1],⟨areaIndex (1,2,3),true,(179419/500000)⟩⟩, .regular ⟨.polynomial 13,[32, 2, 53],⟨areaIndex (3,4,7),false,(618831/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 52, 5],⟨areaIndex (2,4,8),true,(169813/500000)⟩⟩, .regular ⟨.polynomial 15,[50, 47, 6],⟨areaIndex (3,4,7),true,(169813/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(179419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 13, 67, 10, 79, 4, 65],⟨areaIndex (1,2,7),true,(15551/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(15551/125000)⟩, ⟨areaIndex (1,2,5),true,(179419/500000)⟩, ⟨areaIndex (3,4,7),true,(169813/500000)⟩,
   ⟨areaIndex (2,4,8),true,(169813/500000)⟩, ⟨areaIndex (3,4,7),false,(618831/1000000)⟩, ⟨areaIndex (1,2,3),true,(179419/500000)⟩,
   ⟨areaIndex (0,3,5),true,(386793/1000000)⟩, ⟨areaIndex (2,3,7),true,(72601/500000)⟩, ⟨areaIndex (0,5,8),true,(200793/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(76813/500000)⟩, ⟨areaIndex (0,2,5),true,(11951/62500)⟩, ⟨areaIndex (0,3,7),true,(22963/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[37, 53, 3, 13, 10, 6, 71],⟨areaIndex (0,5,8),true,(110041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 10, 51, 54, 62, 8],⟨areaIndex (2,3,8),true,(63059/500000)⟩⟩,
   .regular ⟨.polynomial 0,[74, 1, 53],⟨areaIndex (0,3,5),true,(203041/500000)⟩⟩, .regular ⟨.polynomial 3,[82, 5, 76, 66, 43],⟨areaIndex (0,3,7),true,(116187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 64, 1, 5, 43],⟨areaIndex (0,2,5),true,(106173/500000)⟩⟩, .regular ⟨.polynomial 7,[63, 36, 61, 70, 8, 68, 47],⟨areaIndex (4,7,8),true,(77293/500000)⟩⟩,
   .regular ⟨.polynomial 9,[71, 62, 59, 6, 37, 64, 44],⟨areaIndex (2,3,7),true,(36447/250000)⟩⟩, .regular ⟨.polynomial 12,[7, 70, 0],⟨areaIndex (1,2,3),true,(90799/250000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 1, 66],⟨areaIndex (3,4,7),false,(123649/200000)⟩⟩, .regular ⟨.polynomial 14,[67, 65, 3],⟨areaIndex (2,4,8),true,(170293/500000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 60, 4],⟨areaIndex (3,4,7),true,(170293/500000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(90799/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(90799/250000)⟩, ⟨areaIndex (3,4,7),true,(170293/500000)⟩, ⟨areaIndex (2,4,8),true,(170293/500000)⟩,
   ⟨areaIndex (3,4,7),false,(123649/200000)⟩, ⟨areaIndex (1,2,3),true,(90799/250000)⟩, ⟨areaIndex (2,3,7),true,(36447/250000)⟩,
   ⟨areaIndex (4,7,8),true,(77293/500000)⟩, ⟨areaIndex (0,2,5),true,(106173/500000)⟩, ⟨areaIndex (0,3,7),true,(116187/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(203041/500000)⟩, ⟨areaIndex (2,3,8),true,(63059/500000)⟩, ⟨areaIndex (0,5,8),true,(110041/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[55, 26, 80, 8, 92, 4, 78],⟨areaIndex (1,2,7),true,(124923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[50, 66, 3, 11, 8, 10, 84],⟨areaIndex (0,5,8),true,(230369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 8, 64, 67, 75, 7],⟨areaIndex (2,3,8),true,(5053/40000)⟩⟩, .regular ⟨.polynomial 0,[87, 1, 66],⟨areaIndex (0,3,5),true,(416369/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[95, 5, 89, 79, 56],⟨areaIndex (0,3,7),true,(116371/1000000)⟩⟩, .regular ⟨.polynomial 18,[94, 77, 1, 5, 56],⟨areaIndex (0,2,5),true,(217907/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[76, 49, 74, 83, 8, 81, 60],⟨areaIndex (4,7,8),true,(30943/200000)⟩⟩, .regular ⟨.polynomial 9,[84, 75, 72, 6, 50, 77, 57],⟨areaIndex (2,3,7),true,(36467/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 83, 0],⟨areaIndex (1,2,3),true,(363791/1000000)⟩⟩, .regular ⟨.polynomial 13,[58, 1, 79],⟨areaIndex (3,4,7),false,(123633/200000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 78, 3],⟨areaIndex (2,4,8),true,(68143/200000)⟩⟩, .regular ⟨.polynomial 15,[76, 73, 4],⟨areaIndex (3,4,7),true,(68143/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(68143/200000)⟩, ⟨areaIndex (2,4,8),true,(68143/200000)⟩, ⟨areaIndex (3,4,7),false,(123633/200000)⟩,
   ⟨areaIndex (1,2,3),true,(363791/1000000)⟩, ⟨areaIndex (2,3,7),true,(36467/250000)⟩, ⟨areaIndex (4,7,8),true,(30943/200000)⟩,
   ⟨areaIndex (0,2,5),true,(217907/1000000)⟩, ⟨areaIndex (0,3,7),true,(116371/1000000)⟩, ⟨areaIndex (0,3,5),true,(416369/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5053/40000)⟩, ⟨areaIndex (0,5,8),true,(230369/1000000)⟩, ⟨areaIndex (1,2,7),true,(124923/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(363791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[68, 39, 93, 8, 105, 4, 91],⟨areaIndex (1,2,7),true,(124993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[63, 2, 84, 6, 106, 105, 104],⟨areaIndex (0,1,7),true,(25913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[64, 80, 4, 12, 9, 11, 98],⟨areaIndex (0,5,8),true,(23511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 9, 78, 81, 89, 8],⟨areaIndex (2,3,8),true,(63177/500000)⟩⟩, .regular ⟨.polynomial 0,[101, 1, 80],⟨areaIndex (0,3,5),true,(42111/100000)⟩⟩,
   .regular ⟨.polynomial 3,[109, 6, 103, 93, 70],⟨areaIndex (0,3,7),true,(23279/200000)⟩⟩, .regular ⟨.polynomial 18,[108, 91, 1, 6, 70],⟨areaIndex (0,2,5),true,(219899/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[90, 63, 88, 97, 9, 95, 74],⟨areaIndex (4,7,8),true,(38683/250000)⟩⟩, .regular ⟨.polynomial 9,[98, 89, 86, 7, 64, 91, 71],⟨areaIndex (2,3,7),true,(145879/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 97, 0],⟨areaIndex (1,2,3),true,(11371/31250)⟩⟩, .regular ⟨.polynomial 13,[72, 1, 93],⟨areaIndex (3,4,7),false,(309077/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(309077/500000)⟩, ⟨areaIndex (1,2,3),true,(11371/31250)⟩, ⟨areaIndex (2,3,7),true,(145879/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(38683/250000)⟩, ⟨areaIndex (0,2,5),true,(219899/1000000)⟩, ⟨areaIndex (0,3,7),true,(23279/200000)⟩,
   ⟨areaIndex (0,3,5),true,(42111/100000)⟩, ⟨areaIndex (2,3,8),true,(63177/500000)⟩, ⟨areaIndex (0,5,8),true,(23511/100000)⟩,
   ⟨areaIndex (0,1,7),true,(25913/250000)⟩, ⟨areaIndex (1,2,7),true,(124993/1000000)⟩, ⟨areaIndex (1,2,5),true,(363791/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[94, 92, 3],⟨areaIndex (2,4,8),true,(85183/250000)⟩⟩, .regular ⟨.polynomial 15,[90, 87, 4],⟨areaIndex (3,4,7),true,(85183/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(11371/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[82, 53, 107, 8, 119, 4, 105],⟨areaIndex (1,2,7),true,(125003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[77, 93, 3, 11, 8, 10, 111],⟨areaIndex (0,5,8),true,(237217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 8, 91, 94, 102, 7],⟨areaIndex (2,3,8),true,(63179/500000)⟩⟩,
   .regular ⟨.polynomial 0,[114, 1, 93],⟨areaIndex (0,3,5),true,(423217/1000000)⟩⟩, .regular ⟨.polynomial 3,[122, 5, 116, 106, 83],⟨areaIndex (0,3,7),true,(116399/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 104, 1, 5, 83],⟨areaIndex (0,2,5),true,(55177/250000)⟩⟩, .regular ⟨.polynomial 7,[103, 76, 101, 110, 8, 108, 87],⟨areaIndex (4,7,8),true,(77367/500000)⟩⟩,
   .regular ⟨.polynomial 9,[111, 102, 99, 6, 77, 104, 84],⟨areaIndex (2,3,7),true,(145881/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 110, 0],⟨areaIndex (1,2,3),true,(90971/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(90971/250000)⟩, ⟨areaIndex (2,3,7),true,(145881/1000000)⟩, ⟨areaIndex (4,7,8),true,(77367/500000)⟩,
   ⟨areaIndex (0,2,5),true,(55177/250000)⟩, ⟨areaIndex (0,3,7),true,(116399/1000000)⟩, ⟨areaIndex (0,3,5),true,(423217/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(63179/500000)⟩, ⟨areaIndex (0,5,8),true,(237217/1000000)⟩, ⟨areaIndex (1,2,7),true,(125003/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11371/31250)⟩, ⟨areaIndex (3,4,7),true,(85183/250000)⟩, ⟨areaIndex (2,4,8),true,(85183/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[106, 104, 2],⟨areaIndex (2,4,8),true,(170367/500000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(90971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 64, 118, 6, 130, 2, 116],⟨areaIndex (1,2,7),true,(31251/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[88, 104, 2, 9, 6, 8, 122],⟨areaIndex (0,5,8),true,(238143/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[124, 0, 103],⟨areaIndex (0,3,5),true,(424143/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 116, 6],⟨areaIndex (1,2,3),true,(72777/200000)⟩⟩,
   .regular ⟨.polynomial 18,[131, 114, 1, 4, 93],⟨areaIndex (0,2,5),true,(221053/1000000)⟩⟩, .regular ⟨.polynomial 7,[113, 86, 111, 120, 6, 118, 97],⟨areaIndex (4,7,8),true,(30947/200000)⟩⟩,
   .regular ⟨.polynomial 14,[114, 112, 0],⟨areaIndex (2,4,8),true,(68147/200000)⟩⟩, .regular ⟨.polynomial 15,[110, 107, 1],⟨areaIndex (3,4,7),true,(68147/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(72777/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[96, 1, 117, 12, 0, 123, 121],⟨areaIndex (1,5,7),true,(131431/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(131431/500000)⟩, ⟨areaIndex (1,2,5),true,(72777/200000)⟩, ⟨areaIndex (3,4,7),true,(68147/200000)⟩,
   ⟨areaIndex (2,4,8),true,(68147/200000)⟩, ⟨areaIndex (4,7,8),true,(30947/200000)⟩, ⟨areaIndex (0,2,5),true,(221053/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(72777/200000)⟩, ⟨areaIndex (0,3,5),true,(424143/1000000)⟩, ⟨areaIndex (0,5,8),true,(238143/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31251/250000)⟩, ⟨areaIndex (1,2,5),true,(90971/250000)⟩, ⟨areaIndex (2,4,8),true,(170367/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[97, 113, 3, 18, 5, 7, 131],⟨areaIndex (0,5,8),true,(238549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[105, 112, 0, 133, 34, 124, 1],⟨areaIndex (1,7,8),true,(56037/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(56037/500000)⟩, ⟨areaIndex (0,5,8),true,(238549/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72777/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,7,8),true,(56037/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(68147/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllStage1
