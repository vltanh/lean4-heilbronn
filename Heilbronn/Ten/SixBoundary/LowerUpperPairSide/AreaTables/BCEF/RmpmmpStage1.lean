module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(613837/1000000)), ((21139/200000),(292409/1000000)), ((444017/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(292409/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((331983/1000000),(832879/1000000)), ((119863/1000000),(605431/1000000)), ((110149/250000),(907/1000)), ((426601/1000000),(172257/200000)), ((616383/1000000),(1)), ((119863/1000000),(185261/250000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(958706419/1000000000)⟩, ⟨areaIndex (2,3,4),false,(431420527/500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,4),false,(292409/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(707591/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(118171219243/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(167871588683/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958706419/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (431420527/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292409/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (118171219243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (167871588683/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation4 : Relation := .six 1 3 2 4 7 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 4 0 3 5 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 7 1 3 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 0 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,3,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,2,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (0,3,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 22, 12],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[39, 28, 36, 33, 9],⟨areaIndex (0,2,5),true,(52373/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 14, 30, 27, 9],⟨areaIndex (1,3,8),true,(98621/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 15, 31, 23, 10],⟨areaIndex (2,3,8),true,(23111/200000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 1, 18, 29, 19, 27, 9],⟨areaIndex (4,7,8),true,(9089/62500)⟩⟩, .regular ⟨.polynomial 5,[34, 20, 16, 37, 33, 22, 6],⟨areaIndex (0,5,8),true,(3177/25000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 20, 18, 32, 3, 22, 5],⟨areaIndex (2,3,7),true,(23613/200000)⟩⟩, .regular ⟨.polynomial 7,[39, 18, 22, 36, 37, 20, 7],⟨areaIndex (0,4,8),true,(8199/62500)⟩⟩,
   .regular ⟨.polynomial 8,[36, 2, 19],⟨areaIndex (0,3,5),true,(7827/25000)⟩⟩, .regular ⟨.polynomial 9,[35, 32, 2],⟨areaIndex (1,2,3),true,(60813/200000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 3, 26],⟨areaIndex (3,4,7),false,(651777/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 25, 6],⟨areaIndex (2,4,8),true,(10357/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(10357/31250)⟩, ⟨areaIndex (3,4,7),false,(651777/1000000)⟩, ⟨areaIndex (1,2,3),true,(60813/200000)⟩,
   ⟨areaIndex (0,3,5),true,(7827/25000)⟩, ⟨areaIndex (0,4,8),true,(8199/62500)⟩, ⟨areaIndex (2,3,7),true,(23613/200000)⟩,
   ⟨areaIndex (0,5,8),true,(3177/25000)⟩, ⟨areaIndex (4,7,8),true,(9089/62500)⟩, ⟨areaIndex (2,3,8),true,(23111/200000)⟩,
   ⟨areaIndex (1,3,8),true,(98621/1000000)⟩, ⟨areaIndex (0,2,5),true,(52373/500000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2],⟨areaIndex (1,2,5),true,(60813/200000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 13,[33],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[22, 27, 7, 43, 51, 18],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[21, 9, 39, 42, 50, 46, 44],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[18, 29, 5, 13, 55, 54, 53],⟨areaIndex (0,1,8),true,(124757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[19, 30, 6, 14, 16, 9, 45],⟨areaIndex (0,5,8),true,(447/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[8, 14, 29, 31, 39, 12],⟨areaIndex (2,3,8),true,(11587/100000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 3, 34],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 15,[49, 2, 32],⟨areaIndex (0,3,5),true,(228/625)⟩⟩,
   .regular ⟨.polynomial 16,[57, 41, 0, 9, 24],⟨areaIndex (0,2,5),true,(88603/500000)⟩⟩, .regular ⟨.polynomial 4,[39, 20, 37, 48, 11, 46, 28],⟨areaIndex (4,7,8),true,(152449/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(152449/1000000)⟩, ⟨areaIndex (0,2,5),true,(88603/500000)⟩, ⟨areaIndex (0,3,5),true,(228/625)⟩,
   ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,8),true,(11587/100000)⟩, ⟨areaIndex (0,5,8),true,(447/2500)⟩,
   ⟨areaIndex (0,1,8),true,(124757/1000000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(60813/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 6,[49, 38, 36, 50, 21, 40, 8],⟨areaIndex (2,3,7),true,(30667/250000)⟩⟩, .regular ⟨.polynomial 9,[51, 48, 0],⟨areaIndex (1,2,3),true,(77167/250000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 1, 42],⟨areaIndex (3,4,7),false,(323587/500000)⟩⟩, .regular ⟨.polynomial 11,[43, 41, 3],⟨areaIndex (2,4,8),true,(338449/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 38, 4],⟨areaIndex (3,4,7),true,(338449/1000000)⟩⟩, .regular ⟨.polynomial 12,[3],⟨areaIndex (1,2,5),true,(77167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[35, 5, 53, 56, 12, 9, 58],⟨areaIndex (0,7,8),true,(63439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[32, 2, 47, 6, 69, 68, 67],⟨areaIndex (0,1,7),true,(103239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[33, 44, 4, 12, 70, 69, 68],⟨areaIndex (0,1,8),true,(62699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[34, 45, 5, 13, 10, 11, 60],⟨areaIndex (0,5,8),true,(208689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 10, 44, 46, 54, 9],⟨areaIndex (2,3,8),true,(29339/250000)⟩⟩, .regular ⟨.polynomial 14,[66, 4, 49],⟨areaIndex (0,2,8),true,(156439/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(156439/500000)⟩, ⟨areaIndex (2,3,8),true,(29339/250000)⟩, ⟨areaIndex (0,5,8),true,(208689/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(62699/500000)⟩, ⟨areaIndex (0,1,7),true,(103239/1000000)⟩, ⟨areaIndex (0,7,8),true,(63439/500000)⟩,
   ⟨areaIndex (1,2,5),true,(77167/250000)⟩, ⟨areaIndex (3,4,7),true,(338449/1000000)⟩, ⟨areaIndex (2,4,8),true,(338449/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(323587/500000)⟩, ⟨areaIndex (1,2,3),true,(77167/250000)⟩, ⟨areaIndex (2,3,7),true,(30667/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 15,[64, 2, 47],⟨areaIndex (0,3,5),true,(394689/1000000)⟩⟩, .regular ⟨.polynomial 16,[72, 56, 0, 7, 39],⟨areaIndex (0,2,5),true,(188219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 35, 52, 63, 10, 61, 43],⟨areaIndex (4,7,8),true,(153391/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 53, 0],⟨areaIndex (2,4,8),true,(339391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 15, 63, 66, 7, 4, 68],⟨areaIndex (0,7,8),true,(128191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[42, 53, 1, 6, 79, 78, 77],⟨areaIndex (0,1,8),true,(62753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[43, 54, 2, 7, 4, 5, 69],⟨areaIndex (0,5,8),true,(221929/1000000)⟩⟩, .regular ⟨.polynomial 14,[74, 2, 57],⟨areaIndex (0,2,8),true,(314191/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[72, 1, 55],⟨areaIndex (0,3,5),true,(407929/1000000)⟩⟩, .regular ⟨.polynomial 16,[80, 64, 0, 15, 47],⟨areaIndex (0,2,5),true,(192347/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 43, 60, 71, 6, 69, 51],⟨areaIndex (4,7,8),true,(153517/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 61, 0],⟨areaIndex (2,4,8),true,(339517/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(339517/1000000)⟩, ⟨areaIndex (4,7,8),true,(153517/1000000)⟩, ⟨areaIndex (0,2,5),true,(192347/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(407929/1000000)⟩, ⟨areaIndex (0,2,8),true,(314191/1000000)⟩, ⟨areaIndex (0,5,8),true,(221929/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(62753/500000)⟩, ⟨areaIndex (0,7,8),true,(128191/1000000)⟩, ⟨areaIndex (2,4,8),true,(339391/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(153391/1000000)⟩, ⟨areaIndex (0,2,5),true,(188219/1000000)⟩, ⟨areaIndex (0,3,5),true,(394689/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[60, 58, 1],⟨areaIndex (3,4,7),true,(339517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 24, 72, 75, 7, 5, 77],⟨areaIndex (0,7,8),true,(64193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[51, 1, 66, 25, 20, 74, 71],⟨areaIndex (1,5,7),true,(239493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[52, 63, 3, 16, 89, 88, 87],⟨areaIndex (0,1,8),true,(125517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[53, 64, 4, 17, 6, 7, 79],⟨areaIndex (0,5,8),true,(56907/250000)⟩⟩, .regular ⟨.polynomial 14,[84, 3, 67],⟨areaIndex (0,2,8),true,(157193/500000)⟩⟩,
   .regular ⟨.polynomial 15,[82, 1, 65],⟨areaIndex (0,3,5),true,(103407/250000)⟩⟩, .regular ⟨.polynomial 16,[90, 74, 0, 25, 57],⟨areaIndex (0,2,5),true,(194123/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 53, 70, 81, 8, 79, 61],⟨areaIndex (4,7,8),true,(76767/500000)⟩⟩, .regular ⟨.polynomial 11,[73, 71, 0],⟨areaIndex (2,4,8),true,(169767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[64, 69, 5, 86, 26, 81, 7],⟨areaIndex (1,7,8),true,(109561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[64, 34, 82, 85, 7, 5, 87],⟨areaIndex (0,7,8),true,(64207/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(64207/500000)⟩, ⟨areaIndex (1,7,8),true,(109561/1000000)⟩, ⟨areaIndex (2,4,8),true,(169767/500000)⟩,
   ⟨areaIndex (4,7,8),true,(76767/500000)⟩, ⟨areaIndex (0,2,5),true,(194123/1000000)⟩, ⟨areaIndex (0,3,5),true,(103407/250000)⟩,
   ⟨areaIndex (0,2,8),true,(157193/500000)⟩, ⟨areaIndex (0,5,8),true,(56907/250000)⟩, ⟨areaIndex (0,1,8),true,(125517/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(239493/1000000)⟩, ⟨areaIndex (0,7,8),true,(64193/500000)⟩, ⟨areaIndex (3,4,7),true,(339517/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[61, 72, 2, 25, 98, 97, 96],⟨areaIndex (0,1,8),true,(125519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[62, 73, 3, 26, 5, 6, 88],⟨areaIndex (0,5,8),true,(57517/250000)⟩⟩,
   .regular ⟨.polynomial 14,[93, 2, 76],⟨areaIndex (0,2,8),true,(157207/500000)⟩⟩, .regular ⟨.polynomial 15,[91, 1, 74],⟨areaIndex (0,3,5),true,(104017/250000)⟩⟩,
   .regular ⟨.polynomial 18,[90, 5, 78],⟨areaIndex (1,2,8),true,(295561/1000000)⟩⟩, .regular ⟨.polynomial 16,[100, 84, 1, 35, 67],⟨areaIndex (0,2,5),true,(48721/250000)⟩⟩,
   .regular ⟨.polynomial 4,[82, 63, 80, 91, 8, 89, 71],⟨areaIndex (4,7,8),true,(2399/15625)⟩⟩, .regular ⟨.polynomial 11,[83, 81, 0],⟨areaIndex (2,4,8),true,(21221/62500)⟩⟩,
   .regular ⟨.polynomial 17,[80, 78, 1],⟨areaIndex (3,4,7),true,(21221/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 44, 92, 95, 8, 6, 97],⟨areaIndex (0,7,8),true,(64209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[71, 82, 2, 35, 4, 6, 97],⟨areaIndex (0,5,8),true,(231111/1000000)⟩⟩, .regular ⟨.polynomial 14,[102, 1, 85],⟨areaIndex (0,2,8),true,(157209/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(157209/500000)⟩, ⟨areaIndex (0,5,8),true,(231111/1000000)⟩, ⟨areaIndex (0,7,8),true,(64209/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21221/62500)⟩, ⟨areaIndex (2,4,8),true,(21221/62500)⟩, ⟨areaIndex (4,7,8),true,(2399/15625)⟩,
   ⟨areaIndex (0,2,5),true,(48721/250000)⟩, ⟨areaIndex (1,2,8),true,(295561/1000000)⟩, ⟨areaIndex (0,3,5),true,(104017/250000)⟩,
   ⟨areaIndex (0,2,8),true,(157207/500000)⟩, ⟨areaIndex (0,5,8),true,(57517/250000)⟩, ⟨areaIndex (0,1,8),true,(125519/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[100, 1, 83],⟨areaIndex (0,3,5),true,(417111/1000000)⟩⟩, .regular ⟨.polynomial 16,[108, 92, 0, 43, 75],⟨areaIndex (0,2,5),true,(195209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[79, 49, 97, 100, 13, 2, 102],⟨areaIndex (0,7,8),true,(128419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[76, 87, 7, 40, 1, 2, 102],⟨areaIndex (0,5,8),true,(231557/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[107, 1, 90],⟨areaIndex (0,2,8),true,(314419/1000000)⟩⟩, .regular ⟨.polynomial 15,[105, 1, 88],⟨areaIndex (0,3,5),true,(417557/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 97, 0, 48, 80],⟨areaIndex (0,2,5),true,(48837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[80, 91, 11, 44, 0, 1, 106],⟨areaIndex (0,5,8),true,(231747/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[108, 0, 91],⟨areaIndex (0,3,5),true,(417747/1000000)⟩⟩, .regular ⟨.polynomial 16,[116, 100, 0, 51, 83],⟨areaIndex (0,2,5),true,(195407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[83, 94, 14, 47, 0, 1, 109],⟨areaIndex (0,5,8),true,(57957/250000)⟩⟩, .regular ⟨.polynomial 15,[111, 0, 94],⟨areaIndex (0,3,5),true,(104457/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(104457/250000)⟩, ⟨areaIndex (0,5,8),true,(57957/250000)⟩, ⟨areaIndex (0,2,5),true,(195407/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(417747/1000000)⟩, ⟨areaIndex (0,5,8),true,(231747/1000000)⟩, ⟨areaIndex (0,2,5),true,(48837/250000)⟩,
   ⟨areaIndex (0,3,5),true,(417557/1000000)⟩, ⟨areaIndex (0,2,8),true,(314419/1000000)⟩, ⟨areaIndex (0,5,8),true,(231557/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128419/1000000)⟩, ⟨areaIndex (0,2,5),true,(195209/1000000)⟩, ⟨areaIndex (0,3,5),true,(417111/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[116, 95, 16, 0, 7, 97, 70],⟨areaIndex (0,4,8),true,(106443/500000)⟩⟩, .regular ⟨.polynomial 19,[113, 0, 97],⟨areaIndex (0,3,4),true,(199443/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(199443/500000)⟩, ⟨areaIndex (0,4,8),true,(106443/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(199443/500000)⟩, ⟨areaIndex (0,3,5),true,(104457/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(77167/250000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,8),true,(295561/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109561/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(30667/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(21221/62500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(21221/62500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpStage1
