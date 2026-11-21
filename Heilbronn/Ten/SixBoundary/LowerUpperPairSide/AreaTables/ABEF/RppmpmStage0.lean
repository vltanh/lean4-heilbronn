module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (1,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(415943/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .affine (0,2,4,7)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,3,4,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (0,1,8) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (0,2,4) 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,3,4) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,4,5) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 26],⟨areaIndex (3,4,7),false,(6629/10000)⟩⟩, .regular ⟨.polynomial 1,[4, 26, 11],⟨areaIndex (0,3,8),false,(6629/10000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 25, 31, 27, 0],⟨areaIndex (0,4,7),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 3,[36, 13, 31, 22, 6],⟨areaIndex (2,3,8),true,(11689/100000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 9, 1, 14, 3],⟨areaIndex (0,4,8),true,(28213/250000)⟩⟩, .regular ⟨.polynomial 5,[37, 2, 20],⟨areaIndex (0,2,4),true,(29641/100000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 1, 16],⟨areaIndex (0,3,8),false,(80381/125000)⟩⟩, .regular ⟨.polynomial 7,[3, 21, 17],⟨areaIndex (2,3,4),true,(30289/100000)⟩⟩,
   .regular ⟨.polynomial 8,[19],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 9,[1],⟨areaIndex (2,4,5),false,(69711/100000)⟩⟩,
   .regular ⟨.polynomial 9,[26],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[14, 21, 6, 39, 44, 3],⟨areaIndex (2,3,8),true,(62371/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(62371/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(69711/100000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(30289/100000)⟩, ⟨areaIndex (0,3,8),false,(80381/125000)⟩,
   ⟨areaIndex (0,2,4),true,(29641/100000)⟩, ⟨areaIndex (0,4,8),true,(28213/250000)⟩, ⟨areaIndex (2,3,8),true,(11689/100000)⟩,
   ⟨areaIndex (0,4,7),true,(11041/100000)⟩, ⟨areaIndex (0,3,8),false,(6629/10000)⟩, ⟨areaIndex (3,4,7),false,(6629/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[5, 19, 35, 41, 43, 7],⟨areaIndex (0,4,7),true,(116689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[6, 20, 36, 42, 40, 24, 19],⟨areaIndex (4,5,7),true,(1199/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[3, 24, 28, 2, 47, 17],⟨areaIndex (0,3,8),false,(300121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 25, 29, 3, 9, 46],⟨areaIndex (0,4,8),true,(511/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[5, 26, 30, 4, 7, 6],⟨areaIndex (2,5,8),false,(623867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 21, 29, 30, 53, 52, 51],⟨areaIndex (0,1,7),true,(120727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[18, 24, 26, 28, 20, 19],⟨areaIndex (1,5,8),false,(407631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 25, 27, 29, 10, 9],⟨areaIndex (2,5,8),false,(602391/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 43, 40],⟨areaIndex (0,1,8),true,(306727/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 8, 36],⟨areaIndex (0,2,4),true,(302689/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 36, 32],⟨areaIndex (2,3,4),true,(155371/500000)⟩⟩, .regular ⟨.polynomial 13,[38, 36, 9],⟨areaIndex (2,4,5),true,(3059/10000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3059/10000)⟩, ⟨areaIndex (2,3,4),true,(155371/500000)⟩, ⟨areaIndex (0,2,4),true,(302689/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(306727/1000000)⟩, ⟨areaIndex (2,5,8),false,(602391/1000000)⟩, ⟨areaIndex (1,5,8),false,(407631/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120727/1000000)⟩, ⟨areaIndex (2,5,8),false,(623867/1000000)⟩, ⟨areaIndex (0,4,8),true,(511/4000)⟩,
   ⟨areaIndex (0,3,8),false,(300121/500000)⟩, ⟨areaIndex (4,5,7),true,(1199/10000)⟩, ⟨areaIndex (0,4,7),true,(116689/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[55, 47, 53, 8, 9],⟨areaIndex (0,4,7),true,(127319/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 35, 53, 2, 28],⟨areaIndex (2,3,8),true,(63661/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 36, 57, 40, 15],⟨areaIndex (0,4,8),true,(1607/12500)⟩⟩, .regular ⟨.polynomial 5,[59, 2, 42],⟨areaIndex (0,2,4),true,(313319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 42, 38],⟨areaIndex (2,3,4),true,(156661/500000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,5),false,(343339/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6],⟨areaIndex (2,3,4),false,(6941/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[34, 41, 4, 59, 64, 2],⟨areaIndex (2,3,8),true,(12817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[17, 39, 55, 61, 63, 5],⟨areaIndex (0,4,7),true,(25489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[18, 40, 56, 62, 60, 44, 39],⟨areaIndex (4,5,7),true,(60909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[3, 44, 48, 2, 67, 37],⟨areaIndex (0,3,8),false,(118121/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 45, 49, 3, 7, 66],⟨areaIndex (0,4,8),true,(134967/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(134967/1000000)⟩, ⟨areaIndex (0,3,8),false,(118121/200000)⟩, ⟨areaIndex (4,5,7),true,(60909/500000)⟩,
   ⟨areaIndex (0,4,7),true,(25489/200000)⟩, ⟨areaIndex (2,3,8),true,(12817/100000)⟩, ⟨areaIndex (2,3,4),false,(6941/10000)⟩,
   ⟨areaIndex (2,4,5),false,(343339/500000)⟩, ⟨areaIndex (2,3,4),true,(156661/500000)⟩, ⟨areaIndex (0,2,4),true,(313319/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(1607/12500)⟩, ⟨areaIndex (2,3,8),true,(63661/500000)⟩, ⟨areaIndex (0,4,7),true,(127319/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 40, 48, 49, 72, 71, 15],⟨areaIndex (0,1,7),true,(31499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[37, 43, 45, 47, 28, 7],⟨areaIndex (2,5,8),false,(60073/100000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 61, 58],⟨areaIndex (0,1,8),true,(77999/250000)⟩⟩, .regular ⟨.polynomial 11,[71, 6, 54],⟨areaIndex (0,2,4),true,(62689/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 54, 50],⟨areaIndex (2,3,4),true,(31417/100000)⟩⟩, .regular ⟨.polynomial 13,[56, 54, 7],⟨areaIndex (2,4,5),true,(153909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 65, 71, 6, 7],⟨areaIndex (0,4,7),true,(130533/1000000)⟩⟩, .regular ⟨.polynomial 3,[76, 53, 71, 2, 46],⟨areaIndex (2,3,8),true,(128449/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 54, 75, 58, 13],⟨areaIndex (0,4,8),true,(134983/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 2, 60],⟨areaIndex (0,2,4),true,(316533/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 60, 56],⟨areaIndex (2,3,4),true,(314449/1000000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,5),false,(685551/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(685551/1000000)⟩, ⟨areaIndex (2,3,4),true,(314449/1000000)⟩, ⟨areaIndex (0,2,4),true,(316533/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(134983/1000000)⟩, ⟨areaIndex (2,3,8),true,(128449/1000000)⟩, ⟨areaIndex (0,4,7),true,(130533/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(153909/500000)⟩, ⟨areaIndex (2,3,4),true,(31417/100000)⟩, ⟨areaIndex (0,2,4),true,(62689/200000)⟩,
   ⟨areaIndex (0,1,8),true,(77999/250000)⟩, ⟨areaIndex (2,5,8),false,(60073/100000)⟩, ⟨areaIndex (0,1,7),true,(31499/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[6],⟨areaIndex (2,3,4),false,(346091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[52, 59, 4, 77, 82, 2],⟨areaIndex (2,3,8),true,(128541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[15, 57, 73, 79, 81, 5],⟨areaIndex (0,4,7),true,(16317/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[16, 58, 74, 80, 78, 62, 57],⟨areaIndex (4,5,7),true,(7643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[3, 62, 66, 2, 85, 55],⟨areaIndex (0,3,8),false,(589889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 63, 67, 3, 7, 84],⟨areaIndex (0,4,8),true,(33943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 58, 66, 67, 90, 89, 15],⟨areaIndex (0,1,7),true,(126903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[55, 61, 63, 65, 46, 7],⟨areaIndex (2,5,8),false,(12011/20000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 79, 76],⟨areaIndex (0,1,8),true,(312903/1000000)⟩⟩, .regular ⟨.polynomial 11,[89, 6, 72],⟨areaIndex (0,2,4),true,(39567/125000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 72, 68],⟨areaIndex (2,3,4),true,(314541/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 72, 7],⟨areaIndex (2,4,5),true,(4817/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(4817/15625)⟩, ⟨areaIndex (2,3,4),true,(314541/1000000)⟩, ⟨areaIndex (0,2,4),true,(39567/125000)⟩,
   ⟨areaIndex (0,1,8),true,(312903/1000000)⟩, ⟨areaIndex (2,5,8),false,(12011/20000)⟩, ⟨areaIndex (0,1,7),true,(126903/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(33943/250000)⟩, ⟨areaIndex (0,3,8),false,(589889/1000000)⟩, ⟨areaIndex (4,5,7),true,(7643/62500)⟩,
   ⟨areaIndex (0,4,7),true,(16317/125000)⟩, ⟨areaIndex (2,3,8),true,(128541/1000000)⟩, ⟨areaIndex (2,3,4),false,(346091/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[91, 83, 89, 6, 7],⟨areaIndex (0,4,7),true,(130819/1000000)⟩⟩, .regular ⟨.polynomial 3,[94, 71, 89, 2, 64],⟨areaIndex (2,3,8),true,(128571/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 72, 93, 76, 13],⟨areaIndex (0,4,8),true,(135773/1000000)⟩⟩, .regular ⟨.polynomial 5,[95, 2, 78],⟨areaIndex (0,2,4),true,(316819/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 78, 74],⟨areaIndex (2,3,4),true,(314571/1000000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,5),false,(685429/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6],⟨areaIndex (2,3,4),false,(10808/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[70, 77, 4, 95, 100, 2],⟨areaIndex (2,3,8),true,(128581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[15, 75, 91, 97, 95, 79, 74],⟨areaIndex (4,5,7),true,(30581/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[50, 73, 89, 90, 91, 87, 1],⟨areaIndex (2,3,7),true,(66949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[3, 80, 84, 2, 103, 73],⟨areaIndex (0,3,8),false,(589713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 81, 85, 3, 7, 102],⟨areaIndex (0,4,8),true,(135903/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(135903/1000000)⟩, ⟨areaIndex (0,3,8),false,(589713/1000000)⟩, ⟨areaIndex (2,3,7),true,(66949/500000)⟩,
   ⟨areaIndex (4,5,7),true,(30581/250000)⟩, ⟨areaIndex (2,3,8),true,(128581/1000000)⟩, ⟨areaIndex (2,3,4),false,(10808/15625)⟩,
   ⟨areaIndex (2,4,5),false,(685429/1000000)⟩, ⟨areaIndex (2,3,4),true,(314571/1000000)⟩, ⟨areaIndex (0,2,4),true,(316819/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(135773/1000000)⟩, ⟨areaIndex (2,3,8),true,(128571/1000000)⟩, ⟨areaIndex (0,4,7),true,(130819/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[16, 76, 84, 85, 108, 107, 15],⟨areaIndex (0,1,7),true,(127053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[73, 79, 81, 83, 64, 7],⟨areaIndex (2,5,8),false,(600531/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 97, 94],⟨areaIndex (0,1,8),true,(313053/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 89, 85],⟨areaIndex (2,3,4),true,(314581/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[91, 89, 7],⟨areaIndex (2,4,5),true,(77081/250000)⟩⟩, .regular ⟨.polynomial 2,[108, 100, 106, 5, 6],⟨areaIndex (0,4,7),true,(65439/500000)⟩⟩,
   .regular ⟨.polynomial 3,[111, 88, 106, 2, 81],⟨areaIndex (2,3,8),true,(16073/125000)⟩⟩, .regular ⟨.polynomial 5,[111, 1, 94],⟨areaIndex (0,2,4),true,(158439/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 94, 90],⟨areaIndex (2,3,4),true,(39323/125000)⟩⟩, .regular ⟨.polynomial 9,[0],⟨areaIndex (2,4,5),false,(85677/125000)⟩⟩,
   .regular ⟨.polynomial 9,[5],⟨areaIndex (2,3,4),false,(172919/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[86, 93, 11, 111, 116, 2],⟨areaIndex (2,3,8),true,(25717/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(25717/200000)⟩, ⟨areaIndex (2,3,4),false,(172919/250000)⟩, ⟨areaIndex (2,4,5),false,(85677/125000)⟩,
   ⟨areaIndex (2,3,4),true,(39323/125000)⟩, ⟨areaIndex (0,2,4),true,(158439/500000)⟩, ⟨areaIndex (2,3,8),true,(16073/125000)⟩,
   ⟨areaIndex (0,4,7),true,(65439/500000)⟩, ⟨areaIndex (2,4,5),true,(77081/250000)⟩, ⟨areaIndex (2,3,4),true,(314581/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(313053/1000000)⟩, ⟨areaIndex (2,5,8),false,(600531/1000000)⟩, ⟨areaIndex (0,1,7),true,(127053/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[13, 91, 107, 113, 111, 95, 90],⟨areaIndex (4,5,7),true,(30583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[2, 95, 99, 1, 118, 88],⟨areaIndex (0,3,8),false,(5897/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[3, 96, 100, 2, 6, 117],⟨areaIndex (0,4,8),true,(67959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[78, 96, 100, 17, 4, 87],⟨areaIndex (3,4,7),false,(582473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 92, 100, 101, 124, 123, 13],⟨areaIndex (0,1,7),true,(63539/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[89, 95, 97, 99, 80, 7],⟨areaIndex (2,5,8),false,(600529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 95, 97, 100, 120, 117, 114],⟨areaIndex (0,5,8),true,(122697/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 114, 111],⟨areaIndex (0,1,8),true,(156539/500000)⟩⟩,
   .regular ⟨.polynomial 13,[107, 105, 7],⟨areaIndex (2,4,5),true,(77083/250000)⟩⟩, .regular ⟨.polynomial 2,[124, 116, 122, 6, 7],⟨areaIndex (0,4,7),true,(32721/250000)⟩⟩,
   .regular ⟨.polynomial 5,[126, 0, 109],⟨areaIndex (0,2,4),true,(79221/250000)⟩⟩, .regular ⟨.polynomial 9,[2],⟨areaIndex (2,3,4),false,(172917/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(172917/250000)⟩, ⟨areaIndex (0,2,4),true,(79221/250000)⟩, ⟨areaIndex (0,4,7),true,(32721/250000)⟩,
   ⟨areaIndex (2,4,5),true,(77083/250000)⟩, ⟨areaIndex (0,1,8),true,(156539/500000)⟩, ⟨areaIndex (0,5,8),true,(122697/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(600529/1000000)⟩, ⟨areaIndex (0,1,7),true,(63539/500000)⟩, ⟨areaIndex (3,4,7),false,(582473/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(67959/500000)⟩, ⟨areaIndex (0,3,8),false,(5897/10000)⟩, ⟨areaIndex (4,5,7),true,(30583/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[0, 106, 110, 12, 129, 99],⟨areaIndex (0,3,8),false,(589697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[1, 107, 111, 13, 2, 128],⟨areaIndex (0,4,8),true,(135921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 102, 110, 111, 134, 133, 6],⟨areaIndex (0,1,7),true,(63541/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 122, 119],⟨areaIndex (0,1,8),true,(156541/500000)⟩⟩,
   .regular ⟨.polynomial 2,[131, 123, 129, 2, 3],⟨areaIndex (0,4,7),true,(26177/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26177/200000)⟩, ⟨areaIndex (0,1,8),true,(156541/500000)⟩, ⟨areaIndex (0,1,7),true,(63541/500000)⟩,
   ⟨areaIndex (0,4,8),true,(135921/1000000)⟩, ⟨areaIndex (0,3,8),false,(589697/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(156541/500000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(26177/200000)⟩, ⟨areaIndex (0,4,8),true,(135921/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(122697/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmStage0
