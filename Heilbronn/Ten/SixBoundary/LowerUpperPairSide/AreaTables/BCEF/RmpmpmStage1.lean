module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((219993/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((368237/1000000),(907/1000)), ((616529/1000000),(1)), ((119863/1000000),(740933/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(479540651/500000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479540651/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 1 3 2 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 4 8 1 2 3 5

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (1,2,3,7)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,4,5,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation11 : Relation := .fan (1,2,3) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (1,2,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   clause10_holds S hs,
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[28, 20, 26, 23, 5],⟨areaIndex (1,2,5),true,(49917/500000)⟩⟩, .regular ⟨.polynomial 1,[18, 12, 17, 14, 1],⟨areaIndex (2,3,7),true,(93367/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 10, 21, 11, 4],⟨areaIndex (3,5,7),true,(99373/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 22, 14, 24, 16, 23, 6],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 10, 24, 16, 3, 11, 5],⟨areaIndex (1,4,8),true,(95503/1000000)⟩⟩, .regular ⟨.polynomial 5,[27, 24, 3],⟨areaIndex (1,2,3),true,(279367/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 1, 13],⟨areaIndex (1,3,4),true,(281503/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 18, 3],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 8,[2],⟨areaIndex (1,2,5),true,(279367/1000000)⟩⟩, .regular ⟨.polynomial 9,[18],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 10,[27],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[1, 8, 22, 9, 39, 38, 37],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279367/1000000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (1,3,4),true,(281503/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279367/1000000)⟩, ⟨areaIndex (1,4,8),true,(95503/1000000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩,
   ⟨areaIndex (3,5,7),true,(99373/500000)⟩, ⟨areaIndex (2,3,7),true,(93367/1000000)⟩, ⟨areaIndex (1,2,5),true,(49917/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[1, 8, 23, 25, 29, 28],⟨areaIndex (2,3,7),true,(114161/1000000)⟩⟩, .regular ⟨.polynomial 11,[35, 32, 0],⟨areaIndex (1,2,3),true,(300161/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 33, 25, 7, 27, 34, 17],⟨areaIndex (4,5,7),true,(164767/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 21, 35, 27, 6, 22, 5],⟨areaIndex (1,4,8),true,(24313/200000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 0, 23],⟨areaIndex (1,3,4),true,(61513/200000)⟩⟩, .regular ⟨.polynomial 7,[30, 28, 2],⟨areaIndex (2,4,5),true,(350767/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4],⟨areaIndex (1,2,5),true,(300161/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 38, 30, 2, 32, 39, 22],⟨areaIndex (4,5,7),true,(33887/200000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 26, 40, 32, 1, 27, 10],⟨areaIndex (1,4,8),true,(123697/1000000)⟩⟩, .regular ⟨.polynomial 6,[39, 0, 28],⟨areaIndex (1,3,4),true,(309697/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 33, 2],⟨areaIndex (2,4,5),true,(71087/200000)⟩⟩, .regular ⟨.polynomial 3,[0, 42, 34, 1, 36, 43, 26],⟨areaIndex (4,5,7),true,(170347/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(170347/1000000)⟩, ⟨areaIndex (2,4,5),true,(71087/200000)⟩, ⟨areaIndex (1,3,4),true,(309697/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(123697/1000000)⟩, ⟨areaIndex (4,5,7),true,(33887/200000)⟩, ⟨areaIndex (1,2,5),true,(300161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350767/1000000)⟩, ⟨areaIndex (1,3,4),true,(61513/200000)⟩, ⟨areaIndex (1,4,8),true,(24313/200000)⟩,
   ⟨areaIndex (4,5,7),true,(164767/1000000)⟩, ⟨areaIndex (1,2,3),true,(300161/1000000)⟩, ⟨areaIndex (2,3,7),true,(114161/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 7,[37, 35, 0],⟨areaIndex (2,4,5),true,(356347/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 44, 36, 3, 38, 45, 28],⟨areaIndex (4,5,7),true,(170469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 37, 0],⟨areaIndex (2,4,5),true,(356469/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 46, 38, 5, 40, 47, 30],⟨areaIndex (4,5,7),true,(34097/200000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 39, 36, 9, 47, 1, 18],⟨areaIndex (1,4,7),true,(160637/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 40, 1],⟨areaIndex (2,4,5),true,(71297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[34, 37, 54, 55, 18, 49, 1],⟨areaIndex (1,7,8),true,(10149/100000)⟩⟩, .regular ⟨.polynomial 13,[53, 0, 41],⟨areaIndex (1,2,8),true,(28749/100000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 43, 40, 13, 51, 2, 22],⟨areaIndex (1,4,7),true,(160639/1000000)⟩⟩, .regular ⟨.polynomial 14,[55, 0, 46],⟨areaIndex (1,2,4),true,(346639/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(346639/1000000)⟩, ⟨areaIndex (1,4,7),true,(160639/1000000)⟩, ⟨areaIndex (1,2,8),true,(28749/100000)⟩,
   ⟨areaIndex (1,7,8),true,(10149/100000)⟩, ⟨areaIndex (2,4,5),true,(71297/200000)⟩, ⟨areaIndex (1,4,7),true,(160637/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34097/200000)⟩, ⟨areaIndex (2,4,5),true,(356469/1000000)⟩, ⟨areaIndex (4,5,7),true,(170469/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(356347/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(346639/1000000)⟩, ⟨areaIndex (1,2,8),true,(28749/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hsub : exported.all (state2.contains) = true := by decide +kernel
  intro e he
  exact hb3 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmStage1
