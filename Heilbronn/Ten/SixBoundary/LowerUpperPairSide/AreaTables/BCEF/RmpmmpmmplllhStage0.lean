module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(142701/500000)), ((506891/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(142701/500000)), ((160893/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(182147/250000)), ((212863/1000000),(8246/15625)), ((504801/1000000),(352143/500000)), ((477173/1000000),(854507/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,4,8),false,(135054947593/250000000000)⟩, ⟨areaIndex (2,3,4),false,(214248443/250000000)⟩, ⟨areaIndex (1,4,8),false,(598591/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(366031543203/500000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(93480012699/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(357299/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(911387/2000000)⟩, ⟨areaIndex (0,3,4),true,(491908969643/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(183482634643/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (135054947593/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (214248443/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (366031543203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (93480012699/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (357299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (911387/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (491908969643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (183482634643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 3 2 4 7 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 7 1 3 4 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (0,3,7,9)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,2,3,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,4,7,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (3,4,7,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .fan (1,2,3) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[37, 18, 36, 20, 0],⟨areaIndex (0,2,7),true,(27801/250000)⟩⟩, .regular ⟨.polynomial 1,[41, 18, 36, 26, 5],⟨areaIndex (0,3,7),true,(5229/50000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 18, 35, 29, 11],⟨areaIndex (1,3,8),true,(99407/1000000)⟩⟩, .regular ⟨.polynomial 3,[23, 0, 21, 30, 22, 28, 9],⟨areaIndex (4,7,8),true,(36617/250000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 22, 20, 33, 1, 24, 6],⟨areaIndex (2,3,7),true,(35229/250000)⟩⟩, .regular ⟨.polynomial 5,[3, 35, 17],⟨areaIndex (0,3,9),true,(14529/50000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 31, 1],⟨areaIndex (1,2,3),true,(81729/250000)⟩⟩, .regular ⟨.polynomial 7,[27, 25, 3],⟨areaIndex (2,4,8),true,(83117/250000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 21, 4],⟨areaIndex (3,4,7),true,(83117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 27, 40, 8, 3, 30, 20],⟨areaIndex (3,7,9),true,(1181/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[17, 0, 40, 8, 51, 3, 38],⟨areaIndex (1,2,7),true,(120637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 7, 29, 31, 32, 26, 22],⟨areaIndex (3,7,9),true,(6251/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(6251/50000)⟩, ⟨areaIndex (1,2,7),true,(120637/1000000)⟩, ⟨areaIndex (3,7,9),true,(1181/10000)⟩,
   ⟨areaIndex (3,4,7),true,(83117/250000)⟩, ⟨areaIndex (2,4,8),true,(83117/250000)⟩, ⟨areaIndex (1,2,3),true,(81729/250000)⟩,
   ⟨areaIndex (0,3,9),true,(14529/50000)⟩, ⟨areaIndex (2,3,7),true,(35229/250000)⟩, ⟨areaIndex (4,7,8),true,(36617/250000)⟩,
   ⟨areaIndex (1,3,8),true,(99407/1000000)⟩, ⟨areaIndex (0,3,7),true,(5229/50000)⟩, ⟨areaIndex (0,2,7),true,(27801/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 1,[52, 3, 47, 37, 16],⟨areaIndex (0,3,7),true,(114819/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 10, 31, 40, 5, 38, 19],⟨areaIndex (4,7,8),true,(153633/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 32, 30, 3, 11, 34, 16],⟨areaIndex (2,3,7),true,(14521/100000)⟩⟩, .regular ⟨.polynomial 6,[4, 40, 0],⟨areaIndex (1,2,3),true,(358847/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 34, 2],⟨areaIndex (2,4,8),true,(339633/1000000)⟩⟩, .regular ⟨.polynomial 8,[33, 30, 3],⟨areaIndex (3,4,7),true,(339633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[25, 6, 48, 5, 59, 2, 46],⟨areaIndex (1,2,7),true,(124409/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 1, 54, 44, 23],⟨areaIndex (0,3,7),true,(116191/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[40, 17, 38, 47, 3, 45, 26],⟨areaIndex (4,7,8),true,(77297/500000)⟩⟩, .regular ⟨.polynomial 4,[48, 39, 37, 2, 18, 41, 23],⟨areaIndex (2,3,7),true,(36449/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 47, 0],⟨areaIndex (1,2,3),true,(72641/200000)⟩⟩, .regular ⟨.polynomial 7,[43, 41, 2],⟨areaIndex (2,4,8),true,(170297/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170297/500000)⟩, ⟨areaIndex (1,2,3),true,(72641/200000)⟩, ⟨areaIndex (2,3,7),true,(36449/250000)⟩,
   ⟨areaIndex (4,7,8),true,(77297/500000)⟩, ⟨areaIndex (0,3,7),true,(116191/1000000)⟩, ⟨areaIndex (1,2,7),true,(124409/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(339633/1000000)⟩, ⟨areaIndex (2,4,8),true,(339633/1000000)⟩, ⟨areaIndex (1,2,3),true,(358847/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14521/100000)⟩, ⟨areaIndex (4,7,8),true,(153633/1000000)⟩, ⟨areaIndex (0,3,7),true,(114819/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 8,[40, 37, 3],⟨areaIndex (3,4,7),true,(170297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 13, 55, 5, 66, 2, 53],⟨areaIndex (1,2,7),true,(31231/250000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 1, 61, 51, 30],⟨areaIndex (0,3,7),true,(931/8000)⟩⟩, .regular ⟨.polynomial 3,[47, 24, 45, 54, 3, 52, 33],⟨areaIndex (4,7,8),true,(77361/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 46, 44, 2, 25, 48, 30],⟨areaIndex (2,3,7),true,(36469/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 54, 0],⟨areaIndex (1,2,3),true,(1819/5000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 1, 50],⟨areaIndex (3,4,7),false,(309059/500000)⟩⟩, .regular ⟨.polynomial 7,[51, 49, 3],⟨areaIndex (2,4,8),true,(170361/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 45, 4],⟨areaIndex (3,4,7),true,(170361/500000)⟩⟩, .regular ⟨.polynomial 10,[3],⟨areaIndex (1,2,5),true,(1819/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 22, 64, 7, 75, 4, 62],⟨areaIndex (1,2,7),true,(62497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[36, 2, 55, 6, 76, 75, 74],⟨areaIndex (0,1,7),true,(25913/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25913/250000)⟩, ⟨areaIndex (1,2,7),true,(62497/500000)⟩, ⟨areaIndex (1,2,5),true,(1819/5000)⟩,
   ⟨areaIndex (3,4,7),true,(170361/500000)⟩, ⟨areaIndex (2,4,8),true,(170361/500000)⟩, ⟨areaIndex (3,4,7),false,(309059/500000)⟩,
   ⟨areaIndex (1,2,3),true,(1819/5000)⟩, ⟨areaIndex (2,3,7),true,(36469/250000)⟩, ⟨areaIndex (4,7,8),true,(77361/500000)⟩,
   ⟨areaIndex (0,3,7),true,(931/8000)⟩, ⟨areaIndex (1,2,7),true,(31231/250000)⟩, ⟨areaIndex (3,4,7),true,(170297/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 8, 49, 52, 59, 7],⟨areaIndex (2,3,8),true,(31591/250000)⟩⟩, .regular ⟨.polynomial 1,[77, 4, 72, 62, 41],⟨areaIndex (0,3,7),true,(116399/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[76, 60, 72, 4, 41],⟨areaIndex (0,2,5),true,(232609/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 36, 57, 66, 7, 64, 45],⟨areaIndex (4,7,8),true,(7737/50000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 58, 56, 5, 37, 60, 42],⟨areaIndex (2,3,7),true,(145887/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 66, 0],⟨areaIndex (1,2,3),true,(363881/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 60, 2],⟨areaIndex (2,4,8),true,(17037/50000)⟩⟩, .regular ⟨.polynomial 8,[59, 56, 3],⟨areaIndex (3,4,7),true,(17037/50000)⟩⟩,
   .regular ⟨.polynomial 10,[2],⟨areaIndex (1,2,5),true,(363881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 33, 75, 7, 86, 3, 73],⟨areaIndex (1,2,7),true,(31251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[47, 2, 66, 5, 1, 72, 70],⟨areaIndex (1,5,7),true,(139017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[48, 63, 4, 10, 8, 81, 79],⟨areaIndex (0,5,8),true,(63089/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63089/250000)⟩, ⟨areaIndex (1,5,7),true,(139017/500000)⟩, ⟨areaIndex (1,2,7),true,(31251/250000)⟩,
   ⟨areaIndex (1,2,5),true,(363881/1000000)⟩, ⟨areaIndex (3,4,7),true,(17037/50000)⟩, ⟨areaIndex (2,4,8),true,(17037/50000)⟩,
   ⟨areaIndex (1,2,3),true,(363881/1000000)⟩, ⟨areaIndex (2,3,7),true,(145887/1000000)⟩, ⟨areaIndex (4,7,8),true,(7737/50000)⟩,
   ⟨areaIndex (0,2,5),true,(232609/1000000)⟩, ⟨areaIndex (0,3,7),true,(116399/1000000)⟩, ⟨areaIndex (2,3,8),true,(31591/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[88, 4, 83, 73, 52],⟨areaIndex (0,3,7),true,(116403/1000000)⟩⟩, .regular ⟨.polynomial 4,[76, 67, 65, 3, 46, 69, 51],⟨areaIndex (2,3,7),true,(4559/31250)⟩⟩,
   .regular ⟨.polynomial 6,[4, 75, 0],⟨areaIndex (1,2,3),true,(90973/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[59, 65, 3, 84, 15, 76, 4],⟨areaIndex (1,7,8),true,(113677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[59, 40, 82, 3, 93, 1, 80],⟨areaIndex (1,2,7),true,(25001/200000)⟩⟩, .regular ⟨.polynomial 4,[80, 71, 69, 0, 50, 73, 55],⟨areaIndex (2,3,7),true,(145889/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 79, 0],⟨areaIndex (1,2,3),true,(181947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[62, 43, 85, 6, 96, 0, 83],⟨areaIndex (1,2,7),true,(62503/500000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 81, 2],⟨areaIndex (1,2,3),true,(72779/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72779/200000)⟩, ⟨areaIndex (1,2,7),true,(62503/500000)⟩, ⟨areaIndex (1,2,3),true,(181947/500000)⟩,
   ⟨areaIndex (2,3,7),true,(145889/1000000)⟩, ⟨areaIndex (1,2,7),true,(25001/200000)⟩, ⟨areaIndex (1,7,8),true,(113677/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(90973/250000)⟩, ⟨areaIndex (2,3,7),true,(4559/31250)⟩, ⟨areaIndex (0,3,7),true,(116403/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72779/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,7,8),true,(113677/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhStage0
