module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31203/250000),(532501/1000000)), ((128539/1000000),(1471/5000)), ((93/250),(871419/1000000)), ((426869/1000000),(52743/62500)), ((128539/1000000),(1471/5000)), ((220317/500000),(52743/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((346197/1000000),(12762/15625)), ((20993/125000),(642307/1000000)), ((35597/125000),(406231/500000)), ((65237/125000),(22013/25000)), ((26311/40000),(1)), ((62523/500000),(569323/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(766607946903/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(4895108179/7812500000)⟩, ⟨areaIndex (2,3,4),false,(52090863523/62500000000)⟩,
   ⟨areaIndex (1,3,4),false,(871461/1000000)⟩, ⟨areaIndex (0,1,3),false,(3120555277/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(3529/5000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(128539/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (766607946903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (4895108179/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (52090863523/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (871461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (3120555277/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (3529/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (128539/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 1 2 3 4

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,3,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,8,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 20, 10],⟨areaIndex (1,4,7),false,(499461/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 20, 10],⟨areaIndex (1,3,8),false,(685461/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 19, 17],⟨areaIndex (3,4,7),false,(323727/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 24, 31, 26, 7],⟨areaIndex (1,2,4),true,(62163/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 20, 26, 22, 4],⟨areaIndex (1,2,3),true,(49637/500000)⟩⟩, .regular ⟨.polynomial 5,[23, 18, 22, 19, 6],⟨areaIndex (2,4,7),true,(116811/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 16, 26, 24, 9],⟨areaIndex (2,3,7),true,(26461/250000)⟩⟩, .regular ⟨.polynomial 7,[3, 17, 28, 1, 9],⟨areaIndex (1,4,7),true,(70269/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 14, 0, 17, 5],⟨areaIndex (1,4,8),true,(121567/1000000)⟩⟩, .regular ⟨.polynomial 9,[27, 15, 3, 18, 6],⟨areaIndex (2,4,8),true,(7279/62500)⟩⟩,
   .regular ⟨.polynomial 10,[16, 5, 23, 31, 0, 30, 8],⟨areaIndex (2,4,7),true,(125029/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 17, 32, 24, 7, 18, 13],⟨areaIndex (1,7,8),true,(51853/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(51853/500000)⟩, ⟨areaIndex (2,4,7),true,(125029/1000000)⟩, ⟨areaIndex (2,4,8),true,(7279/62500)⟩,
   ⟨areaIndex (1,4,8),true,(121567/1000000)⟩, ⟨areaIndex (1,4,7),true,(70269/500000)⟩, ⟨areaIndex (2,3,7),true,(26461/250000)⟩,
   ⟨areaIndex (2,4,7),true,(116811/1000000)⟩, ⟨areaIndex (1,2,3),true,(49637/500000)⟩, ⟨areaIndex (1,2,4),true,(62163/500000)⟩,
   ⟨areaIndex (3,4,7),false,(323727/500000)⟩, ⟨areaIndex (1,3,8),false,(685461/1000000)⟩, ⟨areaIndex (1,4,7),false,(499461/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[15, 3, 21],⟨areaIndex (1,3,8),false,(328447/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 6, 2],⟨areaIndex (3,4,7),false,(602581/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 4, 23],⟨areaIndex (2,3,8),false,(62399/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 22, 3, 35, 37, 31, 27],⟨areaIndex (2,7,9),true,(119333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 23, 29, 9, 12, 37, 7],⟨areaIndex (1,4,7),true,(52263/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 23, 24, 26, 38, 0],⟨areaIndex (1,4,8),true,(70597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 24, 25, 27, 36, 7],⟨areaIndex (2,4,8),true,(25281/200000)⟩⟩, .regular ⟨.polynomial 0,[22, 39, 2],⟨areaIndex (3,4,7),false,(569409/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 2, 29],⟨areaIndex (1,3,8),false,(637267/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 2, 30],⟨areaIndex (2,3,8),false,(614049/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 6, 27],⟨areaIndex (2,8,9),true,(305333/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 44, 51, 18, 27],⟨areaIndex (1,2,4),true,(62809/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(62809/500000)⟩, ⟨areaIndex (2,8,9),true,(305333/1000000)⟩, ⟨areaIndex (2,3,8),false,(614049/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(637267/1000000)⟩, ⟨areaIndex (3,4,7),false,(569409/1000000)⟩, ⟨areaIndex (2,4,8),true,(25281/200000)⟩,
   ⟨areaIndex (1,4,8),true,(70597/500000)⟩, ⟨areaIndex (1,4,7),true,(52263/250000)⟩, ⟨areaIndex (2,7,9),true,(119333/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(62399/100000)⟩, ⟨areaIndex (3,4,7),false,(602581/1000000)⟩, ⟨areaIndex (1,3,8),false,(328447/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 4,[0, 40, 46, 42, 24],⟨areaIndex (1,2,3),true,(9943/100000)⟩⟩, .regular ⟨.polynomial 5,[43, 38, 18, 6, 3],⟨areaIndex (2,4,7),true,(126897/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 36, 46, 44, 29],⟨areaIndex (2,3,7),true,(52947/500000)⟩⟩, .regular ⟨.polynomial 8,[48, 33, 10, 36, 7],⟨areaIndex (1,4,8),true,(7471/50000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 34, 2, 37, 8],⟨areaIndex (2,4,8),true,(67037/500000)⟩⟩, .regular ⟨.polynomial 10,[35, 4, 42, 50, 0, 49, 8],⟨areaIndex (2,4,7),true,(137077/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 36, 51, 43, 6, 37, 32],⟨areaIndex (1,7,8),true,(103867/1000000)⟩⟩, .regular ⟨.polynomial 12,[34, 3, 40],⟨areaIndex (1,3,8),false,(629041/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 3, 41],⟨areaIndex (2,3,8),false,(30319/50000)⟩⟩, .regular ⟨.polynomial 17,[6, 46, 40],⟨areaIndex (2,3,8),true,(145947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 41, 3, 54, 56, 50, 11],⟨areaIndex (2,7,9),true,(15549/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[37, 44, 6, 1, 10, 38],⟨areaIndex (1,3,8),false,(311469/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(311469/500000)⟩, ⟨areaIndex (2,7,9),true,(15549/125000)⟩, ⟨areaIndex (2,3,8),true,(145947/500000)⟩,
   ⟨areaIndex (2,3,8),false,(30319/50000)⟩, ⟨areaIndex (1,3,8),false,(629041/1000000)⟩, ⟨areaIndex (1,7,8),true,(103867/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(137077/1000000)⟩, ⟨areaIndex (2,4,8),true,(67037/500000)⟩, ⟨areaIndex (1,4,8),true,(7471/50000)⟩,
   ⟨areaIndex (2,3,7),true,(52947/500000)⟩, ⟨areaIndex (2,4,7),true,(126897/1000000)⟩, ⟨areaIndex (1,2,3),true,(9943/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[3, 43, 49, 9, 12, 57, 8],⟨areaIndex (1,4,7),true,(54689/250000)⟩⟩, .regular ⟨.polynomial 0,[40, 57, 0],⟨areaIndex (3,4,7),false,(111941/200000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 3, 43],⟨areaIndex (2,8,9),true,(38799/125000)⟩⟩, .regular ⟨.polynomial 3,[68, 60, 67, 14, 43],⟨areaIndex (1,2,4),true,(2513/20000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 56, 62, 58, 40],⟨areaIndex (1,2,3),true,(49717/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 51, 61, 59, 44],⟨areaIndex (2,3,7),true,(21179/200000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 48, 5, 51, 4],⟨areaIndex (1,4,8),true,(153623/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 49, 13, 52, 5],⟨areaIndex (2,4,8),true,(13809/100000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 3, 57, 65, 0, 64, 8],⟨areaIndex (2,4,7),true,(140831/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 51, 66, 58, 5, 52, 47],⟨areaIndex (1,7,8),true,(103871/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 0, 53],⟨areaIndex (1,3,8),true,(289871/1000000)⟩⟩, .regular ⟨.polynomial 14,[49, 3, 56],⟨areaIndex (2,3,8),false,(150591/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(150591/250000)⟩, ⟨areaIndex (1,3,8),true,(289871/1000000)⟩, ⟨areaIndex (1,7,8),true,(103871/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(140831/1000000)⟩, ⟨areaIndex (2,4,8),true,(13809/100000)⟩, ⟨areaIndex (1,4,8),true,(153623/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21179/200000)⟩, ⟨areaIndex (1,2,3),true,(49717/500000)⟩, ⟨areaIndex (1,2,4),true,(2513/20000)⟩,
   ⟨areaIndex (2,8,9),true,(38799/125000)⟩, ⟨areaIndex (3,4,7),false,(111941/200000)⟩, ⟨areaIndex (1,4,7),true,(54689/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[6, 61, 55],⟨areaIndex (2,3,8),true,(58379/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[52, 58, 6, 2, 52],⟨areaIndex (1,4,8),false,(48859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 57, 4, 70, 72, 66, 11],⟨areaIndex (2,7,9),true,(25091/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[53, 60, 7, 2, 10, 54],⟨areaIndex (1,3,8),false,(309369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[4, 59, 65, 10, 12, 73, 9],⟨areaIndex (1,4,7),true,(220137/1000000)⟩⟩, .regular ⟨.polynomial 0,[56, 73, 0],⟨areaIndex (3,4,7),false,(139581/250000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 3, 59],⟨areaIndex (2,8,9),true,(62291/200000)⟩⟩, .regular ⟨.polynomial 3,[84, 76, 83, 14, 59],⟨areaIndex (1,2,4),true,(125651/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 62, 3, 65, 2],⟨areaIndex (1,4,8),true,(154233/1000000)⟩⟩, .regular ⟨.polynomial 9,[75, 63, 12, 66, 3],⟨areaIndex (2,4,8),true,(139057/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 17, 71, 79, 0, 78, 6],⟨areaIndex (2,4,7),true,(35483/250000)⟩⟩, .regular ⟨.polynomial 14,[61, 1, 68],⟨areaIndex (2,3,8),false,(601397/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(601397/1000000)⟩, ⟨areaIndex (2,4,7),true,(35483/250000)⟩, ⟨areaIndex (2,4,8),true,(139057/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(154233/1000000)⟩, ⟨areaIndex (1,2,4),true,(125651/1000000)⟩, ⟨areaIndex (2,8,9),true,(62291/200000)⟩,
   ⟨areaIndex (3,4,7),false,(139581/250000)⟩, ⟨areaIndex (1,4,7),true,(220137/1000000)⟩, ⟨areaIndex (1,3,8),false,(309369/500000)⟩,
   ⟨areaIndex (2,7,9),true,(25091/200000)⟩, ⟨areaIndex (1,4,8),false,(48859/100000)⟩, ⟨areaIndex (2,3,8),true,(58379/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 67, 14, 80, 82, 76, 5],⟨areaIndex (2,7,9),true,(25167/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[63, 70, 3, 12, 20, 64],⟨areaIndex (1,3,8),false,(617727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 69, 75, 20, 6, 83, 5],⟨areaIndex (1,4,7),true,(220397/1000000)⟩⟩, .regular ⟨.polynomial 0,[66, 83, 0],⟨areaIndex (3,4,7),false,(34879/62500)⟩⟩,
   .regular ⟨.polynomial 16,[77, 3, 69],⟨areaIndex (2,8,9),true,(62367/200000)⟩⟩, .regular ⟨.polynomial 8,[86, 71, 2, 74, 1],⟨areaIndex (1,4,8),true,(38587/250000)⟩⟩,
   .regular ⟨.polynomial 9,[84, 72, 7, 75, 2],⟨areaIndex (2,4,8),true,(69653/500000)⟩⟩, .regular ⟨.polynomial 10,[73, 26, 80, 88, 0, 87, 5],⟨areaIndex (2,4,7),true,(71101/500000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 1, 77],⟨areaIndex (2,3,8),false,(150287/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 76, 23, 89, 91, 85, 4],⟨areaIndex (2,7,9),true,(62973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[72, 79, 3, 21, 29, 73],⟨areaIndex (1,3,8),false,(617467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 78, 84, 29, 15, 92, 5],⟨areaIndex (1,4,7),true,(220457/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(220457/1000000)⟩, ⟨areaIndex (1,3,8),false,(617467/1000000)⟩, ⟨areaIndex (2,7,9),true,(62973/500000)⟩,
   ⟨areaIndex (2,3,8),false,(150287/250000)⟩, ⟨areaIndex (2,4,7),true,(71101/500000)⟩, ⟨areaIndex (2,4,8),true,(69653/500000)⟩,
   ⟨areaIndex (1,4,8),true,(38587/250000)⟩, ⟨areaIndex (2,8,9),true,(62367/200000)⟩, ⟨areaIndex (3,4,7),false,(34879/62500)⟩,
   ⟨areaIndex (1,4,7),true,(220397/1000000)⟩, ⟨areaIndex (1,3,8),false,(617727/1000000)⟩, ⟨areaIndex (2,7,9),true,(25167/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[75, 92, 0],⟨areaIndex (3,4,7),false,(139501/250000)⟩⟩, .regular ⟨.polynomial 16,[86, 3, 78],⟨areaIndex (2,8,9),true,(155973/500000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 80, 2, 83, 1],⟨areaIndex (1,4,8),true,(247/1600)⟩⟩, .regular ⟨.polynomial 9,[93, 81, 7, 84, 2],⟨areaIndex (2,4,8),true,(69683/500000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 35, 89, 97, 0, 96, 5],⟨areaIndex (2,4,7),true,(142271/1000000)⟩⟩, .regular ⟨.polynomial 14,[79, 1, 86],⟨areaIndex (2,3,8),false,(9392/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 85, 32, 98, 100, 94, 4],⟨areaIndex (2,7,9),true,(15747/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[81, 88, 3, 30, 38, 82],⟨areaIndex (1,3,8),false,(154351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 87, 93, 38, 24, 101, 5],⟨areaIndex (1,4,7),true,(220471/1000000)⟩⟩, .regular ⟨.polynomial 0,[84, 101, 0],⟨areaIndex (3,4,7),false,(55799/100000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 3, 87],⟨areaIndex (2,8,9),true,(38997/125000)⟩⟩, .regular ⟨.polynomial 8,[104, 89, 2, 92, 1],⟨areaIndex (1,4,8),true,(154381/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(154381/1000000)⟩, ⟨areaIndex (2,8,9),true,(38997/125000)⟩, ⟨areaIndex (3,4,7),false,(55799/100000)⟩,
   ⟨areaIndex (1,4,7),true,(220471/1000000)⟩, ⟨areaIndex (1,3,8),false,(154351/250000)⟩, ⟨areaIndex (2,7,9),true,(15747/125000)⟩,
   ⟨areaIndex (2,3,8),false,(9392/15625)⟩, ⟨areaIndex (2,4,7),true,(142271/1000000)⟩, ⟨areaIndex (2,4,8),true,(69683/500000)⟩,
   ⟨areaIndex (1,4,8),true,(247/1600)⟩, ⟨areaIndex (2,8,9),true,(155973/500000)⟩, ⟨areaIndex (3,4,7),false,(139501/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[102, 90, 7, 93, 2],⟨areaIndex (2,4,8),true,(6969/50000)⟩⟩, .regular ⟨.polynomial 10,[91, 44, 98, 106, 0, 105, 5],⟨areaIndex (2,4,7),true,(142287/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 1, 95],⟨areaIndex (2,3,8),false,(300537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 94, 41, 107, 109, 103, 4],⟨areaIndex (2,7,9),true,(3937/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[90, 97, 3, 39, 47, 91],⟨areaIndex (1,3,8),false,(617389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 96, 102, 47, 33, 110, 5],⟨areaIndex (1,4,7),true,(110237/500000)⟩⟩,
   .regular ⟨.polynomial 0,[93, 110, 0],⟨areaIndex (3,4,7),false,(557987/1000000)⟩⟩, .regular ⟨.polynomial 16,[104, 3, 96],⟨areaIndex (2,8,9),true,(19499/62500)⟩⟩,
   .regular ⟨.polynomial 9,[110, 98, 6, 101, 1],⟨areaIndex (2,4,8),true,(17423/125000)⟩⟩, .regular ⟨.polynomial 10,[99, 52, 106, 114, 0, 113, 4],⟨areaIndex (2,4,7),true,(142291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 101, 48, 114, 116, 110, 2],⟨areaIndex (2,7,9),true,(62993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[97, 104, 2, 46, 54, 98],⟨areaIndex (1,3,8),false,(123477/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(123477/200000)⟩, ⟨areaIndex (2,7,9),true,(62993/500000)⟩, ⟨areaIndex (2,4,7),true,(142291/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(17423/125000)⟩, ⟨areaIndex (2,8,9),true,(19499/62500)⟩, ⟨areaIndex (3,4,7),false,(557987/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(110237/500000)⟩, ⟨areaIndex (1,3,8),false,(617389/1000000)⟩, ⟨areaIndex (2,7,9),true,(3937/31250)⟩,
   ⟨areaIndex (2,3,8),false,(300537/500000)⟩, ⟨areaIndex (2,4,7),true,(142287/1000000)⟩, ⟨areaIndex (2,4,8),true,(6969/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 102, 103, 105, 114, 2],⟨areaIndex (2,4,8),true,(27877/200000)⟩⟩, .regular ⟨.polynomial 16,[110, 2, 102],⟨areaIndex (2,8,9),true,(155993/500000)⟩⟩,
   .regular ⟨.polynomial 10,[104, 57, 111, 119, 1, 118, 2],⟨areaIndex (2,4,7),true,(142293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 106, 53, 119, 121, 115, 1],⟨areaIndex (2,7,9),true,(125987/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 0, 105],⟨areaIndex (2,8,9),true,(311987/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(311987/1000000)⟩, ⟨areaIndex (2,7,9),true,(125987/1000000)⟩, ⟨areaIndex (2,4,7),true,(142293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155993/500000)⟩, ⟨areaIndex (2,4,8),true,(27877/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(499461/1000000)⟩, ⟨areaIndex (1,4,8),false,(48859/100000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(142293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27877/200000)⟩, ⟨areaIndex (2,8,9),true,(311987/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmStage1
