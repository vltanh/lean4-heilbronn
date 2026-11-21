module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/r-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RStage0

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(800113352387/1613093000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,3,9),false,(5096263391/6452372000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(3682216987/4064720500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (800113352387/1613093000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (5096263391/6452372000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3682216987/4064720500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 0 3 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (0,2,8) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 27, 25],⟨areaIndex (2,3,7),false,(719897/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 25, 15],⟨areaIndex (0,2,8),false,(719897/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 16, 11],⟨areaIndex (2,5,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 3,[32, 23, 30, 27, 1],⟨areaIndex (0,3,7),true,(25417/250000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 17, 33, 22, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 17, 33, 20, 6],⟨areaIndex (0,2,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 21, 2, 22, 10],⟨areaIndex (3,5,7),true,(106529/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 15, 3, 21, 6],⟨areaIndex (0,3,8),true,(25697/250000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 16, 22, 1, 7],⟨areaIndex (3,5,8),true,(12927/125000)⟩⟩, .regular ⟨.polynomial 9,[17, 37, 29, 25, 1, 21, 6],⟨areaIndex (0,3,7),true,(106171/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 2, 24],⟨areaIndex (0,2,8),false,(710109/1000000)⟩⟩, .regular ⟨.polynomial 11,[21],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,8),false,(710109/1000000)⟩, ⟨areaIndex (0,3,7),true,(106171/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(12927/125000)⟩, ⟨areaIndex (0,3,8),true,(25697/250000)⟩, ⟨areaIndex (3,5,7),true,(106529/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93731/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(25417/250000)⟩,
   ⟨areaIndex (2,5,8),false,(194851/250000)⟩, ⟨areaIndex (0,2,8),false,(719897/1000000)⟩, ⟨areaIndex (2,3,7),false,(719897/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[1, 23, 32, 6, 38, 28, 3],⟨areaIndex (3,5,7),true,(34617/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[1, 0, 25, 28, 42, 41],⟨areaIndex (0,2,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[2, 1, 26, 29, 2],⟨areaIndex (2,3,7),false,(128183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 23, 26, 29, 44, 5],⟨areaIndex (0,3,8),true,(29027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 24, 27, 30, 32, 3],⟨areaIndex (3,5,8),true,(62909/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 1, 31],⟨areaIndex (0,2,8),false,(696789/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 38, 29],⟨areaIndex (0,2,8),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 33, 2],⟨areaIndex (2,5,8),false,(344091/500000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 40, 6, 4, 2],⟨areaIndex (0,3,7),true,(27313/250000)⟩⟩, .regular ⟨.polynomial 7,[50, 29, 0, 35, 6],⟨areaIndex (0,3,8),true,(23311/200000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 50, 42, 38, 0, 34, 2],⟨areaIndex (0,3,7),true,(24421/200000)⟩⟩, .regular ⟨.polynomial 10,[27, 1, 37],⟨areaIndex (0,2,8),false,(348171/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(348171/500000)⟩, ⟨areaIndex (0,3,7),true,(24421/200000)⟩, ⟨areaIndex (0,3,8),true,(23311/200000)⟩,
   ⟨areaIndex (0,3,7),true,(27313/250000)⟩, ⟨areaIndex (2,5,8),false,(344091/500000)⟩, ⟨areaIndex (0,2,8),true,(285767/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(696789/1000000)⟩, ⟨areaIndex (3,5,8),true,(62909/500000)⟩, ⟨areaIndex (0,3,8),true,(29027/250000)⟩,
   ⟨areaIndex (2,3,7),false,(128183/200000)⟩, ⟨areaIndex (0,2,7),true,(99767/1000000)⟩, ⟨areaIndex (3,5,7),true,(34617/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[0, 35, 44, 10, 50, 40, 7],⟨areaIndex (3,5,7),true,(11123/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[13, 0, 37, 40, 13],⟨areaIndex (2,3,7),false,(9938/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 34, 37, 40, 55, 3],⟨areaIndex (0,3,8),true,(11933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 35, 38, 41, 43, 2],⟨areaIndex (3,5,8),true,(63749/500000)⟩⟩,
   .regular ⟨.polynomial 1,[32, 1, 42],⟨areaIndex (0,2,8),false,(693567/1000000)⟩⟩, .regular ⟨.polynomial 2,[17, 43, 1],⟨areaIndex (2,5,8),false,(343251/500000)⟩⟩,
   .regular ⟨.polynomial 9,[38, 58, 50, 46, 3, 42, 0],⟨areaIndex (0,3,7),true,(122779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, false⟩,[35, 46, 0, 17, 33, 31],⟨areaIndex (3,7,9),false,(331511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[36, 46, 5, 13, 60, 20],⟨areaIndex (2,5,8),false,(10701/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[4, 44, 53, 19, 59, 49, 5],⟨areaIndex (3,5,7),true,(3571/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[22, 0, 46, 49, 22],⟨areaIndex (2,3,7),false,(12709/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 43, 46, 49, 64, 4],⟨areaIndex (0,3,8),true,(59769/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(59769/500000)⟩, ⟨areaIndex (2,3,7),false,(12709/20000)⟩, ⟨areaIndex (3,5,7),true,(3571/20000)⟩,
   ⟨areaIndex (2,5,8),false,(10701/15625)⟩, ⟨areaIndex (3,7,9),false,(331511/500000)⟩, ⟨areaIndex (0,3,7),true,(122779/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(343251/500000)⟩, ⟨areaIndex (0,2,8),false,(693567/1000000)⟩, ⟨areaIndex (3,5,8),true,(63749/500000)⟩,
   ⟨areaIndex (0,3,8),true,(11933/100000)⟩, ⟨areaIndex (2,3,7),false,(9938/15625)⟩, ⟨areaIndex (3,5,7),true,(11123/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 44, 47, 50, 52, 2],⟨areaIndex (3,5,8),true,(1277/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[5, 42, 43, 45, 32, 56, 55],⟨areaIndex (1,2,8),true,(23687/250000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 2, 52],⟨areaIndex (0,2,8),false,(693359/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 67, 59, 55, 3, 51, 6],⟨areaIndex (0,3,7),true,(123101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[44, 54, 4, 21, 68, 28],⟨areaIndex (2,5,8),false,(42791/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[2, 52, 61, 27, 67, 57, 4],⟨areaIndex (3,5,7),true,(44651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[30, 0, 54, 57, 30],⟨areaIndex (2,3,7),false,(158849/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 51, 54, 57, 72, 3],⟨areaIndex (0,3,8),true,(23919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 52, 55, 58, 60, 2],⟨areaIndex (3,5,8),true,(127719/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 1, 59],⟨areaIndex (0,2,8),false,(346651/500000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 74, 66, 62, 2, 58, 5],⟨areaIndex (0,3,7),true,(123147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[51, 61, 3, 28, 75, 35],⟨areaIndex (2,5,8),false,(684599/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(684599/1000000)⟩, ⟨areaIndex (0,3,7),true,(123147/1000000)⟩, ⟨areaIndex (0,2,8),false,(346651/500000)⟩,
   ⟨areaIndex (3,5,8),true,(127719/1000000)⟩, ⟨areaIndex (0,3,8),true,(23919/200000)⟩, ⟨areaIndex (2,3,7),false,(158849/250000)⟩,
   ⟨areaIndex (3,5,7),true,(44651/250000)⟩, ⟨areaIndex (2,5,8),false,(42791/62500)⟩, ⟨areaIndex (0,3,7),true,(123101/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(693359/1000000)⟩, ⟨areaIndex (1,2,8),true,(23687/250000)⟩, ⟨areaIndex (3,5,8),true,(1277/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[2, 59, 68, 34, 74, 64, 3],⟨areaIndex (3,5,7),true,(89307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[37, 0, 61, 64, 37],⟨areaIndex (2,3,7),false,(317693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 58, 61, 64, 79, 3],⟨areaIndex (0,3,8),true,(119603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 59, 62, 65, 67, 2],⟨areaIndex (3,5,8),true,(63861/500000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 1, 66],⟨areaIndex (0,2,8),false,(346647/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 81, 73, 69, 2, 65, 5],⟨areaIndex (0,3,7),true,(61579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[58, 68, 3, 35, 82, 42],⟨areaIndex (2,5,8),false,(684591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[2, 66, 75, 41, 81, 71, 3],⟨areaIndex (3,5,7),true,(22327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[44, 0, 68, 71, 44],⟨areaIndex (2,3,7),false,(79423/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 65, 68, 71, 86, 3],⟨areaIndex (0,3,8),true,(23921/200000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 86, 78, 74, 0, 70, 3],⟨areaIndex (0,3,7),true,(3079/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[2, 67, 70, 73, 88, 0],⟨areaIndex (0,3,8),true,(59803/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(59803/500000)⟩, ⟨areaIndex (0,3,7),true,(3079/25000)⟩, ⟨areaIndex (0,3,8),true,(23921/200000)⟩,
   ⟨areaIndex (2,3,7),false,(79423/125000)⟩, ⟨areaIndex (3,5,7),true,(22327/125000)⟩, ⟨areaIndex (2,5,8),false,(684591/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61579/500000)⟩, ⟨areaIndex (0,2,8),false,(346647/500000)⟩, ⟨areaIndex (3,5,8),true,(63861/500000)⟩,
   ⟨areaIndex (0,3,8),true,(119603/1000000)⟩, ⟨areaIndex (2,3,7),false,(317693/500000)⟩, ⟨areaIndex (3,5,7),true,(89307/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(3079/25000)⟩, ⟨areaIndex (0,3,8),true,(59803/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(23687/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RStage0
