module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,8),false,(44001291/62500000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (44001291/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .affine (1,2,4,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,3,4,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,3,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (1,2,4) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,3,4) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,4,5) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22, 18],⟨areaIndex (3,4,7),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 18, 10],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 23, 11],⟨areaIndex (1,4,8),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 2,[30, 23, 27, 26, 3],⟨areaIndex (1,2,3),true,(101179/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[27, 20, 26, 21, 2],⟨areaIndex (1,4,7),true,(103327/1000000)⟩⟩, .regular ⟨.polynomial 4,[28, 10, 0, 14, 4],⟨areaIndex (1,4,8),true,(104683/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 15, 27, 18, 3],⟨areaIndex (2,3,8),true,(24837/250000)⟩⟩, .regular ⟨.polynomial 6,[33, 2, 20],⟨areaIndex (1,2,4),true,(289327/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 2, 17],⟨areaIndex (1,3,8),false,(348329/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 21, 18],⟨areaIndex (2,3,4),true,(71337/250000)⟩⟩,
   .regular ⟨.polynomial 9,[24],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[13, 21, 27, 37, 30, 25, 17],⟨areaIndex (4,5,7),true,(59621/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(59621/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(71337/250000)⟩,
   ⟨areaIndex (1,3,8),false,(348329/500000)⟩, ⟨areaIndex (1,2,4),true,(289327/1000000)⟩, ⟨areaIndex (2,3,8),true,(24837/250000)⟩,
   ⟨areaIndex (1,4,8),true,(104683/1000000)⟩, ⟨areaIndex (1,4,7),true,(103327/1000000)⟩, ⟨areaIndex (1,2,3),true,(101179/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(522341/1000000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (3,4,7),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[13, 21, 6, 33, 8, 2],⟨areaIndex (2,3,8),true,(49769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[4, 20, 29, 35, 36, 7],⟨areaIndex (1,4,7),true,(106619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[3, 23, 26, 1, 18, 17],⟨areaIndex (1,2,8),false,(166371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 24, 27, 2, 11, 16],⟨areaIndex (1,3,8),false,(650573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 25, 28, 3, 8, 39],⟨areaIndex (1,4,8),true,(31709/250000)⟩⟩, .regular ⟨.polynomial 10,[43, 3, 30],⟨areaIndex (1,2,4),true,(292619/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 30, 27],⟨areaIndex (2,3,4),true,(142769/500000)⟩⟩, .regular ⟨.polynomial 12,[32, 30, 7],⟨areaIndex (2,4,5),true,(152621/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 40, 44, 43, 20],⟨areaIndex (1,2,3),true,(20519/200000)⟩⟩, .regular ⟨.polynomial 3,[44, 37, 43, 4, 5],⟨areaIndex (1,4,7),true,(117339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 31, 43, 3, 23],⟨areaIndex (2,3,8),true,(19949/200000)⟩⟩, .regular ⟨.polynomial 14,[2, 31, 46, 38, 12],⟨areaIndex (1,3,9),true,(411/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(411/4000)⟩, ⟨areaIndex (2,3,8),true,(19949/200000)⟩, ⟨areaIndex (1,4,7),true,(117339/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(20519/200000)⟩, ⟨areaIndex (2,4,5),true,(152621/500000)⟩, ⟨areaIndex (2,3,4),true,(142769/500000)⟩,
   ⟨areaIndex (1,2,4),true,(292619/1000000)⟩, ⟨areaIndex (1,4,8),true,(31709/250000)⟩, ⟨areaIndex (1,3,8),false,(650573/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(166371/250000)⟩, ⟨areaIndex (1,4,7),true,(106619/1000000)⟩, ⟨areaIndex (2,3,8),true,(49769/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[6, 33, 47, 36, 13],⟨areaIndex (1,4,8),true,(127261/1000000)⟩⟩, .regular ⟨.polynomial 6,[51, 3, 38],⟨areaIndex (1,2,4),true,(303339/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 38, 35],⟨areaIndex (2,3,4),true,(57149/200000)⟩⟩, .regular ⟨.polynomial 9,[7],⟨areaIndex (2,3,4),false,(347379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[13, 38, 44, 54, 47, 8, 34],⟨areaIndex (4,5,7),true,(124429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[30, 38, 4, 50, 8, 2],⟨areaIndex (2,3,8),true,(9981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[14, 37, 46, 52, 53, 5],⟨areaIndex (1,4,7),true,(587/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[3, 40, 43, 1, 35, 34],⟨areaIndex (1,2,8),false,(661301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 41, 44, 2, 11, 33],⟨areaIndex (1,3,8),false,(80147/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 42, 45, 3, 7, 56],⟨areaIndex (1,4,8),true,(133503/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 3, 47],⟨areaIndex (1,2,4),true,(1517/5000)⟩⟩, .regular ⟨.polynomial 11,[5, 47, 44],⟨areaIndex (2,3,4),true,(28581/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(28581/100000)⟩, ⟨areaIndex (1,2,4),true,(1517/5000)⟩, ⟨areaIndex (1,4,8),true,(133503/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(80147/125000)⟩, ⟨areaIndex (1,2,8),false,(661301/1000000)⟩, ⟨areaIndex (1,4,7),true,(587/5000)⟩,
   ⟨areaIndex (2,3,8),true,(9981/100000)⟩, ⟨areaIndex (4,5,7),true,(124429/1000000)⟩, ⟨areaIndex (2,3,4),false,(347379/500000)⟩,
   ⟨areaIndex (2,3,4),true,(57149/200000)⟩, ⟨areaIndex (1,2,4),true,(303339/1000000)⟩, ⟨areaIndex (1,4,8),true,(127261/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[49, 47, 7],⟨areaIndex (2,4,5),true,(310429/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 13, 61, 60, 37],⟨areaIndex (1,2,3),true,(6689/62500)⟩⟩,
   .regular ⟨.polynomial 3,[61, 54, 60, 4, 5],⟨areaIndex (1,4,7),true,(4801/40000)⟩⟩, .regular ⟨.polynomial 13,[1, 48, 60, 3, 40],⟨areaIndex (2,3,8),true,(10029/100000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 48, 63, 55, 12],⟨areaIndex (1,3,9),true,(13403/125000)⟩⟩, .regular ⟨.polynomial 15,[6, 50, 64, 53, 13],⟨areaIndex (1,4,8),true,(133511/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 3, 55],⟨areaIndex (1,2,4),true,(12241/40000)⟩⟩, .regular ⟨.polynomial 8,[3, 55, 52],⟨areaIndex (2,3,4),true,(28629/100000)⟩⟩,
   .regular ⟨.polynomial 9,[7],⟨areaIndex (2,3,4),false,(689571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[13, 55, 61, 71, 64, 8, 51],⟨areaIndex (4,5,7),true,(125357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[47, 55, 4, 67, 8, 2],⟨areaIndex (2,3,8),true,(2511/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[14, 54, 63, 69, 70, 5],⟨areaIndex (1,4,7),true,(120027/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(120027/1000000)⟩, ⟨areaIndex (2,3,8),true,(2511/25000)⟩, ⟨areaIndex (4,5,7),true,(125357/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(689571/1000000)⟩, ⟨areaIndex (2,3,4),true,(28629/100000)⟩, ⟨areaIndex (1,2,4),true,(12241/40000)⟩,
   ⟨areaIndex (1,4,8),true,(133511/1000000)⟩, ⟨areaIndex (1,3,9),true,(13403/125000)⟩, ⟨areaIndex (2,3,8),true,(10029/100000)⟩,
   ⟨areaIndex (1,4,7),true,(4801/40000)⟩, ⟨areaIndex (1,2,3),true,(6689/62500)⟩, ⟨areaIndex (2,4,5),true,(310429/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[3, 57, 60, 1, 52, 51],⟨areaIndex (1,2,8),false,(660437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[4, 58, 61, 2, 11, 50],⟨areaIndex (1,3,8),false,(319337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[5, 59, 62, 3, 7, 73],⟨areaIndex (1,4,8),true,(134869/1000000)⟩⟩, .regular ⟨.polynomial 10,[77, 3, 64],⟨areaIndex (1,2,4),true,(306027/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 64, 61],⟨areaIndex (2,3,4),true,(7161/25000)⟩⟩, .regular ⟨.polynomial 12,[66, 64, 7],⟨areaIndex (2,4,5),true,(311357/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 13, 78, 77, 54],⟨areaIndex (1,2,3),true,(108857/1000000)⟩⟩, .regular ⟨.polynomial 3,[78, 71, 77, 4, 5],⟨areaIndex (1,4,7),true,(24139/200000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 65, 77, 3, 57],⟨areaIndex (2,3,8),true,(100677/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 65, 80, 72, 12],⟨areaIndex (1,3,9),true,(54139/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 67, 81, 70, 13],⟨areaIndex (1,4,8),true,(13487/100000)⟩⟩, .regular ⟨.polynomial 6,[85, 3, 72],⟨areaIndex (1,2,4),true,(61339/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(61339/200000)⟩, ⟨areaIndex (1,4,8),true,(13487/100000)⟩, ⟨areaIndex (1,3,9),true,(54139/500000)⟩,
   ⟨areaIndex (2,3,8),true,(100677/1000000)⟩, ⟨areaIndex (1,4,7),true,(24139/200000)⟩, ⟨areaIndex (1,2,3),true,(108857/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(311357/1000000)⟩, ⟨areaIndex (2,3,4),true,(7161/25000)⟩, ⟨areaIndex (1,2,4),true,(306027/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(134869/1000000)⟩, ⟨areaIndex (1,3,8),false,(319337/500000)⟩, ⟨areaIndex (1,2,8),false,(660437/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[3, 72, 69],⟨areaIndex (2,3,4),true,(286677/1000000)⟩⟩, .regular ⟨.polynomial 9,[7],⟨areaIndex (2,3,4),false,(688643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[13, 72, 78, 88, 81, 8, 68],⟨areaIndex (4,5,7),true,(12553/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[64, 72, 4, 84, 8, 2],⟨areaIndex (2,3,8),true,(100751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 73, 76, 0, 68, 67],⟨areaIndex (1,2,8),false,(660281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[3, 74, 77, 1, 10, 66],⟨areaIndex (1,3,8),false,(319041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 75, 78, 2, 6, 89],⟨areaIndex (1,4,8),true,(67571/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 79, 76],⟨areaIndex (2,3,4),true,(286751/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[81, 79, 5],⟨areaIndex (2,4,5),true,(31153/100000)⟩⟩, .regular ⟨.polynomial 2,[9, 11, 93, 92, 69],⟨areaIndex (1,2,3),true,(54649/500000)⟩⟩,
   .regular ⟨.polynomial 3,[93, 86, 92, 3, 4],⟨areaIndex (1,4,7),true,(60423/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 80, 92, 3, 72],⟨areaIndex (2,3,8),true,(5041/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(5041/50000)⟩, ⟨areaIndex (1,4,7),true,(60423/500000)⟩, ⟨areaIndex (1,2,3),true,(54649/500000)⟩,
   ⟨areaIndex (2,4,5),true,(31153/100000)⟩, ⟨areaIndex (2,3,4),true,(286751/1000000)⟩, ⟨areaIndex (1,4,8),true,(67571/500000)⟩,
   ⟨areaIndex (1,3,8),false,(319041/500000)⟩, ⟨areaIndex (1,2,8),false,(660281/1000000)⟩, ⟨areaIndex (2,3,8),true,(100751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12553/100000)⟩, ⟨areaIndex (2,3,4),false,(688643/1000000)⟩, ⟨areaIndex (2,3,4),true,(286677/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[2, 80, 95, 87, 10],⟨areaIndex (1,3,9),true,(108483/1000000)⟩⟩, .regular ⟨.polynomial 6,[99, 2, 86],⟨areaIndex (1,2,4),true,(153423/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 86, 83],⟨areaIndex (2,3,4),true,(14341/50000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (2,3,4),false,(68847/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[11, 86, 92, 102, 95, 7, 82],⟨areaIndex (4,5,7),true,(62781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[78, 86, 10, 98, 7, 2],⟨areaIndex (2,3,8),true,(50421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[2, 87, 90, 0, 82, 81],⟨areaIndex (1,2,8),false,(165063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[3, 88, 91, 1, 9, 80],⟨areaIndex (1,3,8),false,(318979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[4, 89, 92, 2, 6, 103],⟨areaIndex (1,4,8),true,(33799/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 93, 90],⟨areaIndex (2,3,4),true,(143421/500000)⟩⟩,
   .regular ⟨.polynomial 12,[95, 93, 5],⟨areaIndex (2,4,5),true,(155781/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 10, 107, 106, 83],⟨areaIndex (1,2,3),true,(109387/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(109387/1000000)⟩, ⟨areaIndex (2,4,5),true,(155781/500000)⟩, ⟨areaIndex (2,3,4),true,(143421/500000)⟩,
   ⟨areaIndex (1,4,8),true,(33799/250000)⟩, ⟨areaIndex (1,3,8),false,(318979/500000)⟩, ⟨areaIndex (1,2,8),false,(165063/250000)⟩,
   ⟨areaIndex (2,3,8),true,(50421/500000)⟩, ⟨areaIndex (4,5,7),true,(62781/500000)⟩, ⟨areaIndex (2,3,4),false,(68847/100000)⟩,
   ⟨areaIndex (2,3,4),true,(14341/50000)⟩, ⟨areaIndex (1,2,4),true,(153423/500000)⟩, ⟨areaIndex (1,3,9),true,(108483/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[107, 100, 106, 3, 4],⟨areaIndex (1,4,7),true,(60439/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 94, 106, 3, 86],⟨areaIndex (2,3,8),true,(50429/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 94, 109, 101, 10],⟨areaIndex (1,3,9),true,(108523/1000000)⟩⟩, .regular ⟨.polynomial 6,[113, 2, 100],⟨areaIndex (1,2,4),true,(153439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 100, 97],⟨areaIndex (2,3,4),true,(143429/500000)⟩⟩, .regular ⟨.polynomial 9,[6],⟨areaIndex (2,3,4),false,(344219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[11, 100, 106, 116, 109, 7, 96],⟨areaIndex (4,5,7),true,(1962/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[92, 100, 10, 112, 7, 2],⟨areaIndex (2,3,8),true,(100863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[2, 101, 104, 0, 8, 93],⟨areaIndex (1,3,8),false,(318967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[3, 102, 105, 1, 5, 116],⟨areaIndex (1,4,8),true,(135207/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 106, 103],⟨areaIndex (2,3,4),true,(286863/1000000)⟩⟩, .regular ⟨.polynomial 12,[108, 106, 4],⟨areaIndex (2,4,5),true,(19473/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(19473/62500)⟩, ⟨areaIndex (2,3,4),true,(286863/1000000)⟩, ⟨areaIndex (1,4,8),true,(135207/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(318967/500000)⟩, ⟨areaIndex (2,3,8),true,(100863/1000000)⟩, ⟨areaIndex (4,5,7),true,(1962/15625)⟩,
   ⟨areaIndex (2,3,4),false,(344219/500000)⟩, ⟨areaIndex (2,3,4),true,(143429/500000)⟩, ⟨areaIndex (1,2,4),true,(153439/500000)⟩,
   ⟨areaIndex (1,3,9),true,(108523/1000000)⟩, ⟨areaIndex (2,3,8),true,(50429/500000)⟩, ⟨areaIndex (1,4,7),true,(60439/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 2,[8, 9, 120, 119, 96],⟨areaIndex (1,2,3),true,(27351/250000)⟩⟩, .regular ⟨.polynomial 3,[120, 113, 119, 3, 4],⟨areaIndex (1,4,7),true,(30221/250000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 107, 119, 3, 99],⟨areaIndex (2,3,8),true,(50433/500000)⟩⟩, .regular ⟨.polynomial 6,[125, 1, 112],⟨areaIndex (1,2,4),true,(76721/250000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 112, 109],⟨areaIndex (2,3,4),true,(143433/500000)⟩⟩, .regular ⟨.polynomial 9,[5],⟨areaIndex (2,3,4),false,(43027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[103, 111, 8, 123, 5, 1],⟨areaIndex (2,3,8),true,(100867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[1, 112, 115, 0, 6, 104],⟨areaIndex (1,3,8),false,(63793/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[2, 113, 116, 1, 4, 127],⟨areaIndex (1,4,8),true,(135209/1000000)⟩⟩, .regular ⟨.polynomial 3,[128, 121, 127, 0, 1],⟨areaIndex (1,4,7),true,(24177/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(24177/200000)⟩, ⟨areaIndex (1,4,8),true,(135209/1000000)⟩, ⟨areaIndex (1,3,8),false,(63793/100000)⟩,
   ⟨areaIndex (2,3,8),true,(100867/1000000)⟩, ⟨areaIndex (2,3,4),false,(43027/62500)⟩, ⟨areaIndex (2,3,4),true,(143433/500000)⟩,
   ⟨areaIndex (1,2,4),true,(76721/250000)⟩, ⟨areaIndex (2,3,8),true,(50433/500000)⟩, ⟨areaIndex (1,4,7),true,(30221/250000)⟩,
   ⟨areaIndex (1,2,3),true,(27351/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(24177/200000)⟩, ⟨areaIndex (1,4,8),true,(135209/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmStage0
