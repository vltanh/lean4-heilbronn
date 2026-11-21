module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(661487/1000000)), ((21139/200000),(589857/1000000)), ((135501/250000),(881577/1000000)), ((108857/250000),(907/1000)), ((123409/250000),(104143/125000)), ((614811/1000000),(1)), ((21133/200000),(682909/1000000)), ((119863/1000000),(774649/1000000)), ((23871/40000),(56453/62500)), ((117047/500000),(790247/1000000)), ((21133/200000),(645551/1000000)), ((272379/1000000),(852991/1000000)), ((411999/500000),(1)), ((119863/1000000),(496937/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(181834460437/250000000000)⟩, ⟨areaIndex (2,4,9),false,(30126990551/62500000000)⟩, ⟨areaIndex (1,3,4),false,(181346156563/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(123409/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (181834460437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (30126990551/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (181346156563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .affine (4,5,7,9)

def clause2 : Clause := [(relation2.index facts false).getD []]

def terms3 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (4,5,9) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 7 1 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   clause3_holds S hs,
   clause4_holds S hs,
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 12, 17, 13, 0],⟨areaIndex (1,2,3),true,(25157/250000)⟩⟩, .regular ⟨.polynomial 1,[12, 5, 11, 6, 2],⟨areaIndex (4,5,7),true,(149067/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 6, 5],⟨areaIndex (4,5,9),true,(335067/1000000)⟩⟩, .regular ⟨.polynomial 3,[2],⟨areaIndex (1,2,5),true,(25157/250000)⟩⟩,
   .regular ⟨.polynomial 4,[12],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 12, 19, 20, 22, 17, 14],⟨areaIndex (2,7,9),true,(58423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[7, 10, 0, 16, 17, 3],⟨areaIndex (4,5,7),true,(39971/250000)⟩⟩, .regular ⟨.polynomial 5,[17, 1, 11],⟨areaIndex (2,4,9),true,(151423/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 12, 11],⟨areaIndex (4,5,9),true,(86471/250000)⟩⟩, .regular ⟨.polynomial 0,[5, 21, 26, 22, 9],⟨areaIndex (1,2,3),true,(101603/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 14, 20, 1, 11],⟨areaIndex (4,5,7),true,(161971/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 0, 27, 21, 7, 18, 6],⟨areaIndex (1,4,7),true,(99621/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(99621/1000000)⟩, ⟨areaIndex (4,5,7),true,(161971/1000000)⟩, ⟨areaIndex (1,2,3),true,(101603/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(86471/250000)⟩, ⟨areaIndex (2,4,9),true,(151423/500000)⟩, ⟨areaIndex (4,5,7),true,(39971/250000)⟩,
   ⟨areaIndex (2,7,9),true,(58423/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(25157/250000)⟩,
   ⟨areaIndex (4,5,9),true,(335067/1000000)⟩, ⟨areaIndex (4,5,7),true,(149067/1000000)⟩, ⟨areaIndex (1,2,3),true,(25157/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 2,[1, 16, 15],⟨areaIndex (4,5,9),true,(347971/1000000)⟩⟩, .regular ⟨.polynomial 3,[3],⟨areaIndex (1,2,5),true,(101603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 21, 2, 29, 31, 26, 6],⟨areaIndex (2,7,9),true,(119903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[16, 19, 0, 25, 26, 2],⟨areaIndex (4,5,7),true,(81187/500000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 1, 20],⟨areaIndex (2,4,9),true,(305903/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 21, 20],⟨areaIndex (4,5,9),true,(174187/500000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 30, 35, 31, 18],⟨areaIndex (1,2,3),true,(3179/31250)⟩⟩, .regular ⟨.polynomial 1,[30, 23, 29, 1, 20],⟨areaIndex (4,5,7),true,(162451/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 0, 36, 30, 6, 27, 15],⟨areaIndex (1,4,7),true,(49899/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 25, 24],⟨areaIndex (4,5,9),true,(348451/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3],⟨areaIndex (1,2,5),true,(3179/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[25, 30, 2, 38, 40, 35, 6],⟨areaIndex (2,7,9),true,(24059/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24059/200000)⟩, ⟨areaIndex (1,2,5),true,(3179/31250)⟩, ⟨areaIndex (4,5,9),true,(348451/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(49899/500000)⟩, ⟨areaIndex (4,5,7),true,(162451/1000000)⟩, ⟨areaIndex (1,2,3),true,(3179/31250)⟩,
   ⟨areaIndex (4,5,9),true,(174187/500000)⟩, ⟨areaIndex (2,4,9),true,(305903/1000000)⟩, ⟨areaIndex (4,5,7),true,(81187/500000)⟩,
   ⟨areaIndex (2,7,9),true,(119903/1000000)⟩, ⟨areaIndex (1,2,5),true,(101603/1000000)⟩, ⟨areaIndex (4,5,9),true,(347971/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[25, 28, 0, 34, 35, 2],⟨areaIndex (4,5,7),true,(81233/500000)⟩⟩, .regular ⟨.polynomial 5,[35, 1, 29],⟨areaIndex (2,4,9),true,(61259/200000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 30, 29],⟨areaIndex (4,5,9),true,(174233/500000)⟩⟩, .regular ⟨.polynomial 0,[4, 39, 44, 40, 27],⟨areaIndex (1,2,3),true,(6359/62500)⟩⟩,
   .regular ⟨.polynomial 1,[39, 32, 38, 1, 29],⟨areaIndex (4,5,7),true,(162469/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 0, 45, 39, 6, 36, 24],⟨areaIndex (1,4,7),true,(19963/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 34, 33],⟨areaIndex (4,5,9),true,(348469/1000000)⟩⟩, .regular ⟨.polynomial 3,[3],⟨areaIndex (1,2,5),true,(6359/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[34, 39, 2, 47, 49, 44, 6],⟨areaIndex (2,7,9),true,(60173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[34, 37, 0, 43, 44, 2],⟨areaIndex (4,5,7),true,(16247/100000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 1, 38],⟨areaIndex (2,4,9),true,(153173/500000)⟩⟩, .regular ⟨.polynomial 0,[3, 47, 52, 48, 35],⟨areaIndex (1,2,3),true,(50873/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(50873/500000)⟩, ⟨areaIndex (2,4,9),true,(153173/500000)⟩, ⟨areaIndex (4,5,7),true,(16247/100000)⟩,
   ⟨areaIndex (2,7,9),true,(60173/500000)⟩, ⟨areaIndex (1,2,5),true,(6359/62500)⟩, ⟨areaIndex (4,5,9),true,(348469/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(19963/200000)⟩, ⟨areaIndex (4,5,7),true,(162469/1000000)⟩, ⟨areaIndex (1,2,3),true,(6359/62500)⟩,
   ⟨areaIndex (4,5,9),true,(174233/500000)⟩, ⟨areaIndex (2,4,9),true,(61259/200000)⟩, ⟨areaIndex (4,5,7),true,(81233/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[0, 2, 52, 46, 4, 43, 31],⟨areaIndex (1,4,7),true,(99817/1000000)⟩⟩, .regular ⟨.polynomial 3,[1],⟨areaIndex (1,2,5),true,(50873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[40, 45, 1, 53, 55, 50, 3],⟨areaIndex (2,7,9),true,(3761/31250)⟩⟩, .regular ⟨.polynomial 5,[49, 0, 43],⟨areaIndex (2,4,9),true,(19147/62500)⟩⟩,
   .regular ⟨.polynomial 7,[4, 6, 56, 50, 2, 47, 35],⟨areaIndex (1,4,7),true,(49909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[43, 48, 0, 56, 58, 53, 1],⟨areaIndex (2,7,9),true,(120353/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 0, 46],⟨areaIndex (2,4,9),true,(306353/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(306353/1000000)⟩, ⟨areaIndex (2,7,9),true,(120353/1000000)⟩, ⟨areaIndex (1,4,7),true,(49909/500000)⟩,
   ⟨areaIndex (2,4,9),true,(19147/62500)⟩, ⟨areaIndex (2,7,9),true,(3761/31250)⟩, ⟨areaIndex (1,2,5),true,(50873/500000)⟩,
   ⟨areaIndex (1,4,7),true,(99817/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(306353/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphStage1
