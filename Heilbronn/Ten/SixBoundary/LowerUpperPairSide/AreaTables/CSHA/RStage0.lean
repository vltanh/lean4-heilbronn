module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/r-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RStage0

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,5,9),false,(6355931/7199441)⟩,
   ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(5173727834/6529892987)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (6355931/7199441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (6355931/7199441) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (5173727834/6529892987) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 3 5 7 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 8 9 2 3 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,7,8,9)

def clause7 : Clause := [(relation7.index facts false).getD []]

def terms8 : SignedPoly := [((-1),[(2,5,9),(0,2,9)]), ((53103/62500),[(2,5,9)]), ((-53103/62500),[(0,5,9)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 9) (b := 2) (c := 0) (d := 5) (sg := false) (ps := [7, 8]) (i := 1) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation10 : Relation := .fan (2,3,5) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,8,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation14 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   clause8_holds S hs,
   clause9_holds S hs,
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17, 12],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 15, 9],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 19, 9],⟨areaIndex (2,8,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 3,[23, 19, 22, 21, 4],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 12, 20, 13, 2],⟨areaIndex (5,8,9),true,(12631/125000)⟩⟩, .regular ⟨.polynomial 5,[14, 24, 11, 26, 0, 25, 4],⟨areaIndex (5,7,9),true,(105963/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 12, 24, 16, 26, 1, 3],⟨areaIndex (3,5,7),true,(8619/62500)⟩⟩, .regular ⟨.polynomial 7,[22, 3, 13],⟨areaIndex (2,8,9),true,(279731/1000000)⟩⟩,
   .support 8 ⟨areaIndex (2,5,9), areaIndex (0,2,9), areaIndex (0,5,9), (53103/62500)⟩ [24, 12] ⟨areaIndex (0,5,9),true,(63567/500000)⟩, .regular ⟨.polynomial 9,[22],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[0, 3, 28, 30, 0],⟨areaIndex (2,5,7),false,(10564/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[1, 4, 29, 31, 30, 27],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (2,5,7),false,(10564/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,5,9),true,(63567/500000)⟩, ⟨areaIndex (2,8,9),true,(279731/1000000)⟩, ⟨areaIndex (3,5,7),true,(8619/62500)⟩,
   ⟨areaIndex (5,7,9),true,(105963/1000000)⟩, ⟨areaIndex (5,8,9),true,(12631/125000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(144863/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 21, 27, 29, 33, 5],⟨areaIndex (3,5,8),true,(1788/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 22, 28, 30, 29, 7],⟨areaIndex (5,8,9),true,(55019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[14, 0, 6, 31, 4, 33],⟨areaIndex (2,3,8),false,(695201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[15, 1, 7, 32, 15],⟨areaIndex (2,8,9),false,(707277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 22, 4, 31, 37, 3, 27],⟨areaIndex (3,5,7),true,(21881/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[1, 23, 5, 32, 33, 3],⟨areaIndex (5,7,9),true,(4271/40000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 38, 1],⟨areaIndex (2,5,7),false,(79869/125000)⟩⟩, .regular ⟨.polynomial 11,[34, 7, 25],⟨areaIndex (2,8,9),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 29, 37, 3, 1],⟨areaIndex (3,5,8),true,(12649/100000)⟩⟩, .regular ⟨.polynomial 4,[38, 3, 37, 30, 2],⟨areaIndex (5,8,9),true,(116553/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 41, 28, 43, 0, 42, 7],⟨areaIndex (5,7,9),true,(15109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 32, 38, 40, 39, 0],⟨areaIndex (5,8,9),true,(23721/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(23721/200000)⟩, ⟨areaIndex (5,7,9),true,(15109/125000)⟩, ⟨areaIndex (5,8,9),true,(116553/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(12649/100000)⟩, ⟨areaIndex (2,8,9),true,(285767/1000000)⟩, ⟨areaIndex (2,5,7),false,(79869/125000)⟩,
   ⟨areaIndex (5,7,9),true,(4271/40000)⟩, ⟨areaIndex (3,5,7),true,(21881/125000)⟩, ⟨areaIndex (2,8,9),false,(707277/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(695201/1000000)⟩, ⟨areaIndex (5,8,9),true,(55019/500000)⟩, ⟨areaIndex (3,5,8),true,(1788/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[24, 0, 4, 41, 14, 43],⟨areaIndex (2,3,8),false,(137333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[25, 1, 5, 42, 25],⟨areaIndex (2,8,9),false,(69871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 32, 14, 41, 47, 5, 37],⟨areaIndex (3,5,7),true,(11111/62500)⟩⟩, .regular ⟨.polynomial 10,[17, 47, 0],⟨areaIndex (2,5,7),false,(9941/15625)⟩⟩,
   .regular ⟨.polynomial 12,[49, 37, 45, 1, 0],⟨areaIndex (3,5,8),true,(127431/1000000)⟩⟩, .regular ⟨.polynomial 4,[46, 6, 45, 38, 1],⟨areaIndex (5,8,9),true,(119113/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[39, 49, 36, 51, 0, 50, 5],⟨areaIndex (5,7,9),true,(122721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 40, 46, 48, 47, 0],⟨areaIndex (5,8,9),true,(14923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[32, 0, 12, 49, 22, 51],⟨areaIndex (2,3,8),false,(685889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[33, 1, 13, 50, 33],⟨areaIndex (2,8,9),false,(697931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 40, 22, 49, 55, 5, 45],⟨areaIndex (3,5,7),true,(35601/200000)⟩⟩, .regular ⟨.polynomial 10,[25, 55, 0],⟨areaIndex (2,5,7),false,(127199/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(127199/200000)⟩, ⟨areaIndex (3,5,7),true,(35601/200000)⟩, ⟨areaIndex (2,8,9),false,(697931/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(685889/1000000)⟩, ⟨areaIndex (5,8,9),true,(14923/125000)⟩, ⟨areaIndex (5,7,9),true,(122721/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(119113/1000000)⟩, ⟨areaIndex (3,5,8),true,(127431/1000000)⟩, ⟨areaIndex (2,5,7),false,(9941/15625)⟩,
   ⟨areaIndex (3,5,7),true,(11111/62500)⟩, ⟨areaIndex (2,8,9),false,(69871/100000)⟩, ⟨areaIndex (2,3,8),false,(137333/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[57, 45, 53, 1, 0],⟨areaIndex (3,5,8),true,(127511/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 6, 53, 46, 1],⟨areaIndex (5,8,9),true,(119427/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 57, 44, 59, 0, 58, 5],⟨areaIndex (5,7,9),true,(61451/500000)⟩⟩, .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [65, 3] ⟨areaIndex (0,2,5),true,(52773/500000)⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 49, 55, 57, 56, 1],⟨areaIndex (5,8,9),true,(119453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,5, false⟩,[41, 2, 29, 59, 46, 43],⟨areaIndex (0,5,7),false,(38693/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[42, 1, 22, 59, 32, 61],⟨areaIndex (2,3,8),false,(34291/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[43, 2, 23, 60, 43],⟨areaIndex (2,8,9),false,(348931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 50, 32, 59, 65, 7, 55],⟨areaIndex (3,5,7),true,(7121/40000)⟩⟩, .regular ⟨.polynomial 10,[35, 65, 0],⟨areaIndex (2,5,7),false,(25439/40000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 62, 6, 68, 50],⟨areaIndex (1,2,5),true,(107143/1000000)⟩⟩, .regular ⟨.polynomial 12,[68, 56, 64, 2, 1],⟨areaIndex (3,5,8),true,(63759/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(63759/500000)⟩, ⟨areaIndex (1,2,5),true,(107143/1000000)⟩, ⟨areaIndex (2,5,7),false,(25439/40000)⟩,
   ⟨areaIndex (3,5,7),true,(7121/40000)⟩, ⟨areaIndex (2,8,9),false,(348931/500000)⟩, ⟨areaIndex (2,3,8),false,(34291/50000)⟩,
   ⟨areaIndex (0,5,7),false,(38693/50000)⟩, ⟨areaIndex (5,8,9),true,(119453/1000000)⟩, ⟨areaIndex (0,2,5),true,(52773/500000)⟩,
   ⟨areaIndex (5,7,9),true,(61451/500000)⟩, ⟨areaIndex (5,8,9),true,(119427/1000000)⟩, ⟨areaIndex (3,5,8),true,(127511/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[65, 9, 64, 57, 2],⟨areaIndex (5,8,9),true,(119457/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 68, 55, 70, 0, 69, 6],⟨areaIndex (5,7,9),true,(122919/1000000)⟩⟩,
   .support 13 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [76, 4] ⟨areaIndex (0,2,5),true,(6597/62500)⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[9, 60, 75, 76, 80, 4, 74],⟨areaIndex (1,2,8),true,(94699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 61, 67, 69, 68, 2],⟨areaIndex (5,8,9),true,(119459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[53, 0, 33, 70, 43, 72],⟨areaIndex (2,3,8),false,(342907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[54, 1, 34, 71, 54],⟨areaIndex (2,8,9),false,(10904/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 61, 43, 70, 76, 7, 66],⟨areaIndex (3,5,7),true,(178027/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 76, 0],⟨areaIndex (2,5,7),false,(635973/1000000)⟩⟩, .regular ⟨.polynomial 4,[74, 7, 73, 66, 0],⟨areaIndex (5,8,9),true,(5973/50000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 77, 64, 79, 0, 78, 4],⟨areaIndex (5,7,9),true,(3073/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(3073/25000)⟩, ⟨areaIndex (5,8,9),true,(5973/50000)⟩, ⟨areaIndex (2,5,7),false,(635973/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(178027/1000000)⟩, ⟨areaIndex (2,8,9),false,(10904/15625)⟩, ⟨areaIndex (2,3,8),false,(342907/500000)⟩,
   ⟨areaIndex (5,8,9),true,(119459/1000000)⟩, ⟨areaIndex (1,2,8),true,(94699/1000000)⟩, ⟨areaIndex (0,2,5),true,(6597/62500)⟩,
   ⟨areaIndex (5,7,9),true,(122919/1000000)⟩, ⟨areaIndex (5,8,9),true,(119457/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(6597/62500)⟩,
   ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(63567/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(94699/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(178027/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(3073/25000)⟩, ⟨areaIndex (5,8,9),true,(5973/50000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RStage0
