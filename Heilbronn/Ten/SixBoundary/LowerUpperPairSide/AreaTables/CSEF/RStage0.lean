module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/r-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((843510/7199441),(8033/8963)), ((930/8963),(6452372/8129441)), ((93/250),(814/907)), ((3720/8963),(907/1000)), ((1037/10000),(907/1000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((107601/226750),(1)), ((756038013/6452372000),(119149/157000))]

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
   Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(8713481/10000000)⟩, ⟨areaIndex (1,3,4),false,(80334869683/89630000000)⟩, ⟨areaIndex (1,2,4),false,(6452372/8129441)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(3720/8963)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (8713481/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (80334869683/89630000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (6452372/8129441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (3720/8963) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .affine (2,3,4,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,3,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13, 10],⟨areaIndex (3,4,7),false,(685349/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 10, 6],⟨areaIndex (2,3,8),false,(685349/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 10, 15, 11, 0],⟨areaIndex (2,4,7),true,(106793/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 6, 0, 8, 2],⟨areaIndex (2,4,8),true,(21733/200000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 17, 1],⟨areaIndex (3,4,7),false,(167889/250000)⟩⟩, .regular ⟨.polynomial 5,[5, 1, 10],⟨areaIndex (2,3,8),false,(167421/250000)⟩⟩,
   .regular ⟨.polynomial 6,[21],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, false⟩,[7, 12, 3, 19, 9, 8],⟨areaIndex (1,4,8),false,(299179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 12, 16, 21, 23, 4],⟨areaIndex (2,4,7),true,(111467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 12, 13, 14, 24, 0],⟨areaIndex (2,4,8),true,(13943/125000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 23, 1],⟨areaIndex (3,4,7),false,(333441/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 1, 16],⟨areaIndex (2,3,8),false,(133361/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(133361/200000)⟩, ⟨areaIndex (3,4,7),false,(333441/500000)⟩, ⟨areaIndex (2,4,8),true,(13943/125000)⟩,
   ⟨areaIndex (2,4,7),true,(111467/1000000)⟩, ⟨areaIndex (1,4,8),false,(299179/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,8),false,(167421/250000)⟩, ⟨areaIndex (3,4,7),false,(167889/250000)⟩, ⟨areaIndex (2,4,8),true,(21733/200000)⟩,
   ⟨areaIndex (2,4,7),true,(106793/1000000)⟩, ⟨areaIndex (2,3,8),false,(685349/1000000)⟩, ⟨areaIndex (3,4,7),false,(685349/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 2,[27, 20, 25, 2, 0],⟨areaIndex (2,4,7),true,(2247/20000)⟩⟩, .regular ⟨.polynomial 7,[14, 6, 32, 20, 28],⟨areaIndex (1,4,5),false,(191367/500000)⟩⟩,
   .regular ⟨.polynomial 3,[29, 17, 1, 19, 3],⟨areaIndex (2,4,8),true,(112449/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 22, 35, 29, 8],⟨areaIndex (0,3,5),true,(38601/250000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 29, 3],⟨areaIndex (3,4,7),false,(665999/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 2, 22],⟨areaIndex (2,3,8),false,(6659/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[18, 23, 3, 30, 39, 2, 38],⟨areaIndex (0,5,8),true,(25231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 23, 27, 32, 40, 3, 0],⟨areaIndex (0,5,7),true,(51341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[2, 24, 28, 33, 35, 5],⟨areaIndex (2,4,7),true,(112629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 24, 25, 26, 5, 41, 1],⟨areaIndex (0,5,8),true,(51463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[5, 25, 26, 27, 37, 1],⟨areaIndex (2,4,8),true,(112637/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 36, 2],⟨areaIndex (3,4,7),false,(16643/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(16643/25000)⟩, ⟨areaIndex (2,4,8),true,(112637/1000000)⟩, ⟨areaIndex (0,5,8),true,(51463/500000)⟩,
   ⟨areaIndex (2,4,7),true,(112629/1000000)⟩, ⟨areaIndex (0,5,7),true,(51341/500000)⟩, ⟨areaIndex (0,5,8),true,(25231/250000)⟩,
   ⟨areaIndex (2,3,8),false,(6659/10000)⟩, ⟨areaIndex (3,4,7),false,(665999/1000000)⟩, ⟨areaIndex (0,3,5),true,(38601/250000)⟩,
   ⟨areaIndex (2,4,8),true,(112449/1000000)⟩, ⟨areaIndex (1,4,5),false,(191367/500000)⟩, ⟨areaIndex (2,4,7),true,(2247/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[24, 1, 29],⟨areaIndex (2,3,8),false,(41607/62500)⟩⟩, .regular ⟨.polynomial 2,[40, 33, 38, 2, 0],⟨areaIndex (2,4,7),true,(112687/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 29, 0, 31, 2],⟨areaIndex (2,4,8),true,(28173/250000)⟩⟩, .regular ⟨.polynomial 4,[27, 40, 1],⟨areaIndex (3,4,7),false,(332831/500000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 1, 33],⟨areaIndex (2,3,8),false,(665657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 33, 37, 42, 50, 13, 7],⟨areaIndex (0,5,7),true,(20593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 34, 38, 43, 45, 3],⟨areaIndex (2,4,7),true,(1761/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 34, 35, 36, 15, 51, 1],⟨areaIndex (0,5,8),true,(102971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 35, 36, 37, 47, 1],⟨areaIndex (2,4,8),true,(22541/200000)⟩⟩, .regular ⟨.polynomial 0,[33, 46, 2],⟨areaIndex (3,4,7),false,(133129/200000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 1, 39],⟨areaIndex (2,3,8),false,(166411/250000)⟩⟩, .regular ⟨.polynomial 2,[50, 43, 48, 2, 0],⟨areaIndex (2,4,7),true,(28177/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(28177/250000)⟩, ⟨areaIndex (2,3,8),false,(166411/250000)⟩, ⟨areaIndex (3,4,7),false,(133129/200000)⟩,
   ⟨areaIndex (2,4,8),true,(22541/200000)⟩, ⟨areaIndex (0,5,8),true,(102971/1000000)⟩, ⟨areaIndex (2,4,7),true,(1761/15625)⟩,
   ⟨areaIndex (0,5,7),true,(20593/200000)⟩, ⟨areaIndex (2,3,8),false,(665657/1000000)⟩, ⟨areaIndex (3,4,7),false,(332831/500000)⟩,
   ⟨areaIndex (2,4,8),true,(28173/250000)⟩, ⟨areaIndex (2,4,7),true,(112687/1000000)⟩, ⟨areaIndex (2,3,8),false,(41607/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[51, 39, 0, 41, 2],⟨areaIndex (2,4,8),true,(28177/250000)⟩⟩, .regular ⟨.polynomial 4,[37, 50, 1],⟨areaIndex (3,4,7),false,(665641/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 1, 43],⟨areaIndex (2,3,8),false,(665641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 43, 47, 52, 60, 23, 7],⟨areaIndex (0,5,7),true,(25743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 44, 48, 53, 55, 3],⟨areaIndex (2,4,7),true,(112709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 44, 45, 46, 25, 61, 1],⟨areaIndex (0,5,8),true,(25743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[4, 45, 46, 47, 57, 1],⟨areaIndex (2,4,8),true,(112709/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(112709/1000000)⟩, ⟨areaIndex (0,5,8),true,(25743/250000)⟩, ⟨areaIndex (2,4,7),true,(112709/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(25743/250000)⟩, ⟨areaIndex (2,3,8),false,(665641/1000000)⟩, ⟨areaIndex (3,4,7),false,(665641/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(28177/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(38601/250000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(25743/250000)⟩, ⟨areaIndex (0,5,8),true,(25743/250000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),false,(191367/500000)⟩, ⟨areaIndex (1,4,8),false,(299179/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(112709/1000000)⟩, ⟨areaIndex (2,4,8),true,(112709/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hsub : exported.all (state3.contains) = true := by decide +kernel
  intro e he
  exact hb4 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RStage0
