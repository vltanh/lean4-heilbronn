module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/r-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((88717/200000),(907/1000)), ((105659/1000000),(881867/1000000)), ((88717/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(760923/1000000)), ((89891/500000),(907/1000)), ((122063/1000000),(781381/1000000)), ((557493/1000000),(1)), ((119813/1000000),(595043/1000000))]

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
  [⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
  [.regular ⟨.polynomial 0,[4, 23, 21],⟨areaIndex (2,3,7),false,(713361/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 21, 14],⟨areaIndex (0,2,8),false,(713361/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 15, 10],⟨areaIndex (2,5,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 22, 26, 23, 1],⟨areaIndex (0,3,7),true,(513/5000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 16, 29, 21, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[30, 16, 29, 19, 6],⟨areaIndex (0,2,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 20, 2, 21, 10],⟨areaIndex (3,5,7),true,(54011/500000)⟩⟩, .regular ⟨.polynomial 7,[32, 14, 3, 20, 6],⟨areaIndex (0,3,8),true,(103851/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 15, 21, 1, 7],⟨areaIndex (3,5,8),true,(52279/500000)⟩⟩, .regular ⟨.polynomial 9,[16, 33, 28, 24, 1, 20, 6],⟨areaIndex (0,3,7),true,(53149/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 2, 23],⟨areaIndex (0,2,8),false,(70251/100000)⟩⟩, .regular ⟨.polynomial 11,[20],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,8),false,(70251/100000)⟩, ⟨areaIndex (0,3,7),true,(53149/500000)⟩,
   ⟨areaIndex (3,5,8),true,(52279/500000)⟩, ⟨areaIndex (0,3,8),true,(103851/1000000)⟩, ⟨areaIndex (3,5,7),true,(54011/500000)⟩,
   ⟨areaIndex (0,2,7),true,(93731/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(513/5000)⟩,
   ⟨areaIndex (2,5,8),false,(194851/250000)⟩, ⟨areaIndex (0,2,8),false,(713361/1000000)⟩, ⟨areaIndex (2,3,7),false,(713361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[1, 22, 31, 6, 34, 27, 3],⟨areaIndex (3,5,7),true,(174103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[1, 0, 24, 27, 38, 37],⟨areaIndex (0,2,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[2, 1, 25, 28, 2],⟨areaIndex (2,3,7),false,(639897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 22, 25, 28, 40, 5],⟨areaIndex (0,3,8),true,(14539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 23, 26, 29, 31, 3],⟨areaIndex (3,5,8),true,(63083/500000)⟩⟩, .regular ⟨.polynomial 1,[21, 1, 30],⟨areaIndex (0,2,8),false,(690049/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 37, 28],⟨areaIndex (0,2,8),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 32, 2],⟨areaIndex (2,5,8),false,(343917/500000)⟩⟩,
   .regular ⟨.polynomial 3,[45, 39, 6, 4, 2],⟨areaIndex (0,3,7),true,(27587/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 28, 0, 34, 6],⟨areaIndex (0,3,8),true,(1169/10000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 46, 41, 37, 0, 33, 2],⟨areaIndex (0,3,7),true,(122213/1000000)⟩⟩, .regular ⟨.polynomial 10,[27, 1, 36],⟨areaIndex (0,2,8),false,(689461/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(689461/1000000)⟩, ⟨areaIndex (0,3,7),true,(122213/1000000)⟩, ⟨areaIndex (0,3,8),true,(1169/10000)⟩,
   ⟨areaIndex (0,3,7),true,(27587/250000)⟩, ⟨areaIndex (2,5,8),false,(343917/500000)⟩, ⟨areaIndex (0,2,8),true,(285767/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(690049/1000000)⟩, ⟨areaIndex (3,5,8),true,(63083/500000)⟩, ⟨areaIndex (0,3,8),true,(14539/125000)⟩,
   ⟨areaIndex (2,3,7),false,(639897/1000000)⟩, ⟨areaIndex (0,2,7),true,(99767/1000000)⟩, ⟨areaIndex (3,5,7),true,(174103/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[28, 37, 2, 5, 48, 12],⟨areaIndex (2,5,8),false,(685701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[1, 35, 44, 11, 47, 40, 8],⟨areaIndex (3,5,7),true,(89433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[14, 0, 37, 40, 14],⟨areaIndex (2,3,7),false,(317567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 34, 37, 40, 52, 4],⟨areaIndex (0,3,8),true,(59757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 35, 38, 41, 43, 2],⟨areaIndex (3,5,8),true,(12781/100000)⟩⟩, .regular ⟨.polynomial 1,[33, 1, 42],⟨areaIndex (0,2,8),false,(686847/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 54, 49, 45, 2, 41, 5],⟨areaIndex (0,3,7),true,(30737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, false⟩,[35, 45, 0, 17, 33, 31],⟨areaIndex (3,7,9),false,(82479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[36, 45, 4, 13, 56, 20],⟨areaIndex (2,5,8),false,(136613/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[3, 43, 52, 19, 55, 48, 4],⟨areaIndex (3,5,7),true,(22429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[22, 0, 45, 48, 22],⟨areaIndex (2,3,7),false,(79321/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 42, 45, 48, 60, 4],⟨areaIndex (0,3,8),true,(7483/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(7483/62500)⟩, ⟨areaIndex (2,3,7),false,(79321/125000)⟩, ⟨areaIndex (3,5,7),true,(22429/125000)⟩,
   ⟨areaIndex (2,5,8),false,(136613/200000)⟩, ⟨areaIndex (3,7,9),false,(82479/125000)⟩, ⟨areaIndex (0,3,7),true,(30737/250000)⟩,
   ⟨areaIndex (0,2,8),false,(686847/1000000)⟩, ⟨areaIndex (3,5,8),true,(12781/100000)⟩, ⟨areaIndex (0,3,8),true,(59757/500000)⟩,
   ⟨areaIndex (2,3,7),false,(317567/500000)⟩, ⟨areaIndex (3,5,7),true,(89433/500000)⟩, ⟨areaIndex (2,5,8),false,(685701/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 43, 46, 49, 51, 2],⟨areaIndex (3,5,8),true,(128007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[5, 42, 43, 44, 32, 55, 54],⟨areaIndex (1,2,8),true,(23689/250000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 2, 51],⟨areaIndex (0,2,8),false,(686633/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 63, 58, 54, 3, 50, 6],⟨areaIndex (0,3,7),true,(123451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[44, 53, 4, 21, 64, 28],⟨areaIndex (2,5,8),false,(682849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[2, 51, 60, 27, 63, 56, 4],⟨areaIndex (3,5,7),true,(5609/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[30, 0, 53, 56, 30],⟨areaIndex (2,3,7),false,(39657/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 50, 53, 56, 68, 3],⟨areaIndex (0,3,8),true,(119813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 51, 54, 57, 59, 2],⟨areaIndex (3,5,8),true,(64013/500000)⟩⟩, .regular ⟨.polynomial 1,[49, 1, 58],⟨areaIndex (0,2,8),false,(171637/250000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 70, 65, 61, 2, 57, 5],⟨areaIndex (0,3,7),true,(61751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[51, 60, 3, 28, 71, 35],⟨areaIndex (2,5,8),false,(682763/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(682763/1000000)⟩, ⟨areaIndex (0,3,7),true,(61751/500000)⟩, ⟨areaIndex (0,2,8),false,(171637/250000)⟩,
   ⟨areaIndex (3,5,8),true,(64013/500000)⟩, ⟨areaIndex (0,3,8),true,(119813/1000000)⟩, ⟨areaIndex (2,3,7),false,(39657/62500)⟩,
   ⟨areaIndex (3,5,7),true,(5609/31250)⟩, ⟨areaIndex (2,5,8),false,(682849/1000000)⟩, ⟨areaIndex (0,3,7),true,(123451/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(686633/1000000)⟩, ⟨areaIndex (1,2,8),true,(23689/250000)⟩, ⟨areaIndex (3,5,8),true,(128007/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[2, 58, 67, 34, 70, 63, 3],⟨areaIndex (3,5,7),true,(179501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[37, 0, 60, 63, 37],⟨areaIndex (2,3,7),false,(634499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 57, 60, 63, 75, 3],⟨areaIndex (0,3,8),true,(119823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[1, 58, 61, 64, 66, 2],⟨areaIndex (3,5,8),true,(128031/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 1, 65],⟨areaIndex (0,2,8),false,(343269/500000)⟩⟩, .regular ⟨.polynomial 9,[60, 77, 72, 68, 2, 64, 5],⟨areaIndex (0,3,7),true,(123519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[1, 64, 73, 40, 76, 69, 2],⟨areaIndex (3,5,7),true,(179503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[43, 0, 66, 69, 43],⟨areaIndex (2,3,7),false,(634497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[0, 63, 66, 69, 81, 2],⟨areaIndex (0,3,8),true,(59913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[61, 70, 0, 38, 81, 45],⟨areaIndex (2,5,8),false,(2731/4000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 82, 77, 73, 1, 69, 0],⟨areaIndex (0,3,7),true,(61761/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(61761/500000)⟩, ⟨areaIndex (2,5,8),false,(2731/4000)⟩, ⟨areaIndex (0,3,8),true,(59913/500000)⟩,
   ⟨areaIndex (2,3,7),false,(634497/1000000)⟩, ⟨areaIndex (3,5,7),true,(179503/1000000)⟩, ⟨areaIndex (0,3,7),true,(123519/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(343269/500000)⟩, ⟨areaIndex (3,5,8),true,(128031/1000000)⟩, ⟨areaIndex (0,3,8),true,(119823/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(634499/1000000)⟩, ⟨areaIndex (3,5,7),true,(179501/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(61761/500000)⟩, ⟨areaIndex (0,3,8),true,(59913/500000)⟩, ⟨areaIndex (1,2,8),true,(23689/250000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RStage1
