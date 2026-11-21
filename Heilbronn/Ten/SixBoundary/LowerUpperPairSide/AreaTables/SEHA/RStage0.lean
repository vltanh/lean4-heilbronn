module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/r-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RStage0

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation5 : Relation := .affine (2,3,5,7)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hs,
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13, 6],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 10, 6],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 6, 15, 7, 0],⟨areaIndex (3,5,7),true,(46953/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 5, 12, 0, 2],⟨areaIndex (3,5,8),true,(47007/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[0, 2, 15, 18, 0],⟨areaIndex (2,5,7),false,(360047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[1, 2, 15, 18, 1],⟨areaIndex (2,3,8),false,(359993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, false⟩,[0, 11, 15, 20, 21, 3],⟨areaIndex (3,5,7),true,(101787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 10, 16, 17, 22, 0],⟨areaIndex (3,5,8),true,(4111/40000)⟩⟩, .regular ⟨.polynomial 0,[4, 22, 1],⟨areaIndex (2,5,7),false,(712213/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 19, 1],⟨areaIndex (2,3,8),false,(28449/40000)⟩⟩, .regular ⟨.polynomial 2,[25, 15, 24, 2, 0],⟨areaIndex (3,5,7),true,(52093/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52093/500000)⟩, ⟨areaIndex (2,3,8),false,(28449/40000)⟩, ⟨areaIndex (2,5,7),false,(712213/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4111/40000)⟩, ⟨areaIndex (3,5,7),true,(101787/1000000)⟩, ⟨areaIndex (2,3,8),false,(359993/500000)⟩,
   ⟨areaIndex (2,5,7),false,(360047/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,8),true,(47007/500000)⟩,
   ⟨areaIndex (3,5,7),true,(46953/500000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 3,[26, 14, 21, 0, 2],⟨areaIndex (3,5,8),true,(52113/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 26, 1],⟨areaIndex (2,5,7),false,(354907/500000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 23, 1],⟨areaIndex (2,3,8),false,(354887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, false⟩,[0, 19, 23, 28, 29, 2],⟨areaIndex (3,5,7),true,(104589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 18, 24, 25, 30, 0],⟨areaIndex (3,5,8),true,(104631/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 30, 1],⟨areaIndex (2,5,7),false,(709411/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 27, 1],⟨areaIndex (2,3,8),false,(709369/1000000)⟩⟩, .regular ⟨.polynomial 2,[33, 23, 32, 2, 0],⟨areaIndex (3,5,7),true,(52351/500000)⟩⟩,
   .regular ⟨.polynomial 3,[34, 22, 29, 0, 2],⟨areaIndex (3,5,8),true,(20941/200000)⟩⟩, .regular ⟨.polynomial 5,[16, 34, 1],⟨areaIndex (2,5,7),false,(354649/500000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 31, 1],⟨areaIndex (2,3,8),false,(141859/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, false⟩,[0, 27, 31, 36, 37, 2],⟨areaIndex (3,5,7),true,(104723/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(104723/1000000)⟩, ⟨areaIndex (2,3,8),false,(141859/200000)⟩, ⟨areaIndex (2,5,7),false,(354649/500000)⟩,
   ⟨areaIndex (3,5,8),true,(20941/200000)⟩, ⟨areaIndex (3,5,7),true,(52351/500000)⟩, ⟨areaIndex (2,3,8),false,(709369/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(709411/1000000)⟩, ⟨areaIndex (3,5,8),true,(104631/1000000)⟩, ⟨areaIndex (3,5,7),true,(104589/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(354887/500000)⟩, ⟨areaIndex (2,5,7),false,(354907/500000)⟩, ⟨areaIndex (3,5,8),true,(52113/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 26, 32, 33, 38, 0],⟨areaIndex (3,5,8),true,(4189/40000)⟩⟩, .regular ⟨.polynomial 0,[20, 38, 1],⟨areaIndex (2,5,7),false,(709277/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[21, 35, 1],⟨areaIndex (2,3,8),false,(28371/40000)⟩⟩, .regular ⟨.polynomial 2,[41, 31, 40, 2, 0],⟨areaIndex (3,5,7),true,(13091/125000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 30, 37, 0, 2],⟨areaIndex (3,5,8),true,(13091/125000)⟩⟩, .regular ⟨.polynomial 5,[24, 42, 1],⟨areaIndex (2,5,7),false,(88659/125000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 39, 1],⟨areaIndex (2,3,8),false,(88659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, false⟩,[0, 35, 39, 44, 45, 2],⟨areaIndex (3,5,7),true,(104729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 34, 40, 41, 46, 0],⟨areaIndex (3,5,8),true,(104729/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(104729/1000000)⟩, ⟨areaIndex (3,5,7),true,(104729/1000000)⟩, ⟨areaIndex (2,3,8),false,(88659/125000)⟩,
   ⟨areaIndex (2,5,7),false,(88659/125000)⟩, ⟨areaIndex (3,5,8),true,(13091/125000)⟩, ⟨areaIndex (3,5,7),true,(13091/125000)⟩,
   ⟨areaIndex (2,3,8),false,(28371/40000)⟩, ⟨areaIndex (2,5,7),false,(709277/1000000)⟩, ⟨areaIndex (3,5,8),true,(4189/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(6355931/7199441)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(104729/1000000)⟩, ⟨areaIndex (3,5,8),true,(104729/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RStage0
