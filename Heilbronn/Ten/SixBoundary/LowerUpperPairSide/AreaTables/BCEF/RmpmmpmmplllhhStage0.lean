module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(142701/500000)), ((1388479/2000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(142701/500000)), ((160893/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(182147/250000)), ((212863/1000000),(8246/15625)), ((504801/1000000),(352143/500000)), ((479239/1000000),(854507/1000000)), ((71/100),(1)), ((119863/1000000),(680741/2000000))]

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
  [⟨areaIndex (2,4,8),false,(1025923790123/2000000000000)⟩, ⟨areaIndex (2,3,4),false,(1679140723/2000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(274840361519/2000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(93480012699/125000000000)⟩, ⟨areaIndex (1,3,4),true,(357299/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(32707/80000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(911387/2000000)⟩, ⟨areaIndex (0,3,4),true,(491908969643/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(1265441710373/4000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(1955887807673/4000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (1025923790123/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1679140723/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (274840361519/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (32707/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1265441710373/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1955887807673/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 7 1 3 4 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,2,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,7,8)

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (2,4,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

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

def relation14 : Relation := .fan (1,2,8) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[26, 11, 25, 15, 0],⟨areaIndex (1,2,7),true,(3897/31250)⟩⟩, .regular ⟨.polynomial 1,[19, 12, 18, 16, 1],⟨areaIndex (2,3,7),true,(9421/62500)⟩⟩,
   .regular ⟨.polynomial 2,[39, 10, 31, 25, 7],⟨areaIndex (1,3,8),true,(99407/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 11, 34, 17, 4],⟨areaIndex (0,4,8),true,(217631/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 13, 27, 19, 5],⟨areaIndex (1,4,7),true,(107509/500000)⟩⟩, .regular ⟨.polynomial 5,[20, 2, 16, 28, 19, 26, 8],⟨areaIndex (4,7,8),true,(36617/250000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 3, 17, 28, 18, 27, 9],⟨areaIndex (5,7,8),true,(150923/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 6, 27, 5, 29, 22, 9],⟨areaIndex (2,5,7),true,(13569/125000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 29, 6],⟨areaIndex (1,2,3),true,(9211/25000)⟩⟩, .regular ⟨.polynomial 9,[8, 28, 20],⟨areaIndex (1,2,8),true,(19419/62500)⟩⟩,
   .regular ⟨.polynomial 10,[25, 21, 4],⟨areaIndex (2,4,8),true,(83117/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 22, 4],⟨areaIndex (2,5,8),true,(14099/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(14099/40000)⟩, ⟨areaIndex (2,4,8),true,(83117/250000)⟩, ⟨areaIndex (1,2,8),true,(19419/62500)⟩,
   ⟨areaIndex (1,2,3),true,(9211/25000)⟩, ⟨areaIndex (2,5,7),true,(13569/125000)⟩, ⟨areaIndex (5,7,8),true,(150923/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(36617/250000)⟩, ⟨areaIndex (1,4,7),true,(107509/500000)⟩, ⟨areaIndex (0,4,8),true,(217631/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(99407/1000000)⟩, ⟨areaIndex (2,3,7),true,(9421/62500)⟩, ⟨areaIndex (1,2,7),true,(3897/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[20, 18, 6],⟨areaIndex (3,4,7),true,(83117/250000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (1,2,5),true,(9211/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[19, 22, 10, 43, 48, 35, 9],⟨areaIndex (1,7,8),true,(26673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[16, 2, 30, 13, 53, 52, 51],⟨areaIndex (0,1,7),true,(103947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 3, 31, 14, 2, 38, 36],⟨areaIndex (1,5,7),true,(35109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[18, 25, 6, 34, 49, 47, 45],⟨areaIndex (0,5,8),true,(261367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[18, 12, 29, 33, 44, 8],⟨areaIndex (1,2,7),true,(32613/250000)⟩⟩, .regular ⟨.polynomial 14,[0, 4, 30],⟨areaIndex (1,2,8),true,(10317/31250)⟩⟩,
   .regular ⟨.polynomial 0,[46, 31, 0, 35, 20],⟨areaIndex (1,2,7),true,(133977/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 18, 32, 44, 10, 42, 24],⟨areaIndex (4,7,8),true,(153633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 19, 33, 44, 10, 43, 25],⟨areaIndex (5,7,8),true,(162997/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 2, 43, 21, 45, 38, 25],⟨areaIndex (2,5,7),true,(27379/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27379/250000)⟩, ⟨areaIndex (5,7,8),true,(162997/1000000)⟩, ⟨areaIndex (4,7,8),true,(153633/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(133977/1000000)⟩, ⟨areaIndex (1,2,8),true,(10317/31250)⟩, ⟨areaIndex (1,2,7),true,(32613/250000)⟩,
   ⟨areaIndex (0,5,8),true,(261367/1000000)⟩, ⟨areaIndex (1,5,7),true,(35109/125000)⟩, ⟨areaIndex (0,1,7),true,(103947/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26673/250000)⟩, ⟨areaIndex (1,2,5),true,(9211/25000)⟩, ⟨areaIndex (3,4,7),true,(83117/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 8,[3, 45, 22],⟨areaIndex (1,2,3),true,(377713/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 10, 36],⟨areaIndex (1,2,8),true,(333669/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 37, 4],⟨areaIndex (2,4,8),true,(339633/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 38, 4],⟨areaIndex (2,5,8),true,(365513/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 34, 6],⟨areaIndex (3,4,7),true,(339633/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (1,2,5),true,(377713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[34, 37, 12, 59, 14, 51, 13],⟨areaIndex (1,7,8),true,(14251/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[32, 2, 46, 29, 1, 53, 51],⟨areaIndex (1,5,7),true,(57373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[33, 40, 5, 49, 64, 62, 60],⟨areaIndex (0,5,8),true,(132231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[33, 11, 44, 48, 59, 7],⟨areaIndex (1,2,7),true,(16827/125000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 3, 45],⟨areaIndex (1,2,8),true,(42703/125000)⟩⟩, .regular ⟨.polynomial 0,[61, 46, 0, 50, 35],⟨areaIndex (1,2,7),true,(68029/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(68029/500000)⟩, ⟨areaIndex (1,2,8),true,(42703/125000)⟩, ⟨areaIndex (1,2,7),true,(16827/125000)⟩,
   ⟨areaIndex (0,5,8),true,(132231/500000)⟩, ⟨areaIndex (1,5,7),true,(57373/200000)⟩, ⟨areaIndex (1,7,8),true,(14251/125000)⟩,
   ⟨areaIndex (1,2,5),true,(377713/1000000)⟩, ⟨areaIndex (3,4,7),true,(339633/1000000)⟩, ⟨areaIndex (2,5,8),true,(365513/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(339633/1000000)⟩, ⟨areaIndex (1,2,8),true,(333669/1000000)⟩, ⟨areaIndex (1,2,3),true,(377713/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 5,[51, 33, 47, 59, 9, 57, 39],⟨areaIndex (4,7,8),true,(77297/500000)⟩⟩, .regular ⟨.polynomial 6,[13, 34, 48, 59, 9, 58, 40],⟨areaIndex (5,7,8),true,(82441/500000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 2, 58, 36, 60, 53, 40],⟨areaIndex (2,5,7),true,(27433/250000)⟩⟩, .regular ⟨.polynomial 8,[3, 60, 37],⟨areaIndex (1,2,3),true,(189897/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 9, 51],⟨areaIndex (1,2,8),true,(171533/500000)⟩⟩, .regular ⟨.polynomial 10,[56, 52, 4],⟨areaIndex (2,4,8),true,(170297/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 53, 4],⟨areaIndex (2,5,8),true,(183807/500000)⟩⟩, .regular ⟨.polynomial 12,[51, 49, 6],⟨areaIndex (3,4,7),true,(170297/500000)⟩⟩,
   .regular ⟨.polynomial 13,[4],⟨areaIndex (1,2,5),true,(189897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[49, 52, 12, 74, 29, 66, 13],⟨areaIndex (1,7,8),true,(114641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[47, 2, 61, 44, 1, 68, 66],⟨areaIndex (1,5,7),true,(288021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[48, 55, 5, 64, 79, 77, 75],⟨areaIndex (0,5,8),true,(132439/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(132439/500000)⟩, ⟨areaIndex (1,5,7),true,(288021/1000000)⟩, ⟨areaIndex (1,7,8),true,(114641/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(189897/500000)⟩, ⟨areaIndex (3,4,7),true,(170297/500000)⟩, ⟨areaIndex (2,5,8),true,(183807/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170297/500000)⟩, ⟨areaIndex (1,2,8),true,(171533/500000)⟩, ⟨areaIndex (1,2,3),true,(189897/500000)⟩,
   ⟨areaIndex (2,5,7),true,(27433/250000)⟩, ⟨areaIndex (5,7,8),true,(82441/500000)⟩, ⟨areaIndex (4,7,8),true,(77297/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[48, 11, 59, 63, 74, 7],⟨areaIndex (1,2,7),true,(426/3125)⟩⟩, .regular ⟨.polynomial 14,[0, 3, 60],⟨areaIndex (1,2,8),true,(343961/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[76, 61, 0, 65, 50],⟨areaIndex (1,2,7),true,(68241/500000)⟩⟩, .regular ⟨.polynomial 5,[66, 48, 62, 74, 9, 72, 54],⟨areaIndex (4,7,8),true,(77361/500000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 49, 63, 74, 9, 73, 55],⟨areaIndex (5,7,8),true,(33039/200000)⟩⟩, .regular ⟨.polynomial 7,[63, 2, 73, 51, 75, 68, 55],⟨areaIndex (2,5,7),true,(6861/62500)⟩⟩,
   .regular ⟨.polynomial 8,[3, 75, 52],⟨areaIndex (1,2,3),true,(190109/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 9, 66],⟨areaIndex (1,2,8),true,(344123/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 67, 4],⟨areaIndex (2,4,8),true,(170361/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 68, 4],⟨areaIndex (2,5,8),true,(367971/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[66, 64, 6],⟨areaIndex (3,4,7),true,(170361/500000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (1,2,5),true,(190109/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(190109/500000)⟩, ⟨areaIndex (3,4,7),true,(170361/500000)⟩, ⟨areaIndex (2,5,8),true,(367971/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170361/500000)⟩, ⟨areaIndex (1,2,8),true,(344123/1000000)⟩, ⟨areaIndex (1,2,3),true,(190109/500000)⟩,
   ⟨areaIndex (2,5,7),true,(6861/62500)⟩, ⟨areaIndex (5,7,8),true,(33039/200000)⟩, ⟨areaIndex (4,7,8),true,(77361/500000)⟩,
   ⟨areaIndex (1,2,7),true,(68241/500000)⟩, ⟨areaIndex (1,2,8),true,(343961/1000000)⟩, ⟨areaIndex (1,2,7),true,(426/3125)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[64, 67, 12, 89, 44, 81, 13],⟨areaIndex (1,7,8),true,(114763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[62, 2, 76, 59, 1, 83, 81],⟨areaIndex (1,5,7),true,(57647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[63, 70, 5, 79, 94, 92, 90],⟨areaIndex (0,5,8),true,(264933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[63, 11, 74, 78, 89, 7],⟨areaIndex (1,2,7),true,(136511/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 3, 75],⟨areaIndex (1,2,8),true,(172137/500000)⟩⟩, .regular ⟨.polynomial 0,[91, 76, 0, 80, 65],⟨areaIndex (1,2,7),true,(136539/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[81, 63, 77, 89, 9, 87, 69],⟨areaIndex (4,7,8),true,(7737/50000)⟩⟩, .regular ⟨.polynomial 6,[13, 64, 78, 89, 9, 88, 70],⟨areaIndex (5,7,8),true,(165249/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 2, 88, 66, 90, 83, 70],⟨areaIndex (2,5,7),true,(54891/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 8, 80],⟨areaIndex (1,2,8),true,(172151/500000)⟩⟩,
   .regular ⟨.polynomial 10,[85, 81, 3],⟨areaIndex (2,4,8),true,(17037/50000)⟩⟩, .regular ⟨.polynomial 11,[2, 82, 3],⟨areaIndex (2,5,8),true,(368031/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(368031/1000000)⟩, ⟨areaIndex (2,4,8),true,(17037/50000)⟩, ⟨areaIndex (1,2,8),true,(172151/500000)⟩,
   ⟨areaIndex (2,5,7),true,(54891/500000)⟩, ⟨areaIndex (5,7,8),true,(165249/1000000)⟩, ⟨areaIndex (4,7,8),true,(7737/50000)⟩,
   ⟨areaIndex (1,2,7),true,(136539/1000000)⟩, ⟨areaIndex (1,2,8),true,(172137/500000)⟩, ⟨areaIndex (1,2,7),true,(136511/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(264933/1000000)⟩, ⟨areaIndex (1,5,7),true,(57647/200000)⟩, ⟨areaIndex (1,7,8),true,(114763/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[76, 79, 9, 101, 56, 93, 10],⟨areaIndex (1,7,8),true,(57393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[73, 6, 84, 88, 99, 3],⟨areaIndex (1,2,7),true,(4267/31250)⟩⟩,
   .regular ⟨.polynomial 14,[0, 1, 85],⟨areaIndex (1,2,8),true,(34433/100000)⟩⟩, .regular ⟨.polynomial 0,[101, 86, 0, 90, 75],⟨areaIndex (1,2,7),true,(136549/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[91, 73, 87, 99, 5, 97, 79],⟨areaIndex (4,7,8),true,(77371/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 74, 88, 99, 5, 98, 80],⟨areaIndex (5,7,8),true,(82629/500000)⟩⟩,
   .regular ⟨.polynomial 7,[88, 2, 98, 76, 100, 93, 80],⟨areaIndex (2,5,7),true,(109783/1000000)⟩⟩, .regular ⟨.polynomial 10,[94, 90, 2],⟨areaIndex (2,4,8),true,(170371/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 91, 2],⟨areaIndex (2,5,8),true,(368041/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 78, 92, 103, 0, 102, 84],⟨areaIndex (5,7,8),true,(165259/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 93, 0],⟨areaIndex (2,5,8),true,(184021/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(184021/500000)⟩, ⟨areaIndex (5,7,8),true,(165259/1000000)⟩, ⟨areaIndex (2,5,8),true,(368041/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170371/500000)⟩, ⟨areaIndex (2,5,7),true,(109783/1000000)⟩, ⟨areaIndex (5,7,8),true,(82629/500000)⟩,
   ⟨areaIndex (4,7,8),true,(77371/500000)⟩, ⟨areaIndex (1,2,7),true,(136549/1000000)⟩, ⟨areaIndex (1,2,8),true,(34433/100000)⟩,
   ⟨areaIndex (1,2,7),true,(4267/31250)⟩, ⟨areaIndex (1,7,8),true,(57393/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(170371/500000)⟩, ⟨areaIndex (2,5,8),true,(184021/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhhStage0
