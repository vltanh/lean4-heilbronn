module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/r-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(388333/500000)), ((119863/1000000),(42041/62500)), ((21133/200000),(388333/500000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743713/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .affine (2,4,5,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 8, 6],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 8, 5],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 7, 9, 8, 0],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 6, 0, 7, 2],⟨areaIndex (2,4,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 1, 10],⟨areaIndex (4,5,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 1, 9],⟨areaIndex (2,5,8),false,(17043/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 8, 11, 12, 15, 2],⟨areaIndex (2,4,7),true,(27313/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[2, 9, 10, 11, 16, 0],⟨areaIndex (2,4,8),true,(109317/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 1, 14],⟨areaIndex (4,5,7),false,(27173/40000)⟩⟩, .regular ⟨.polynomial 1,[9, 1, 13],⟨areaIndex (2,5,8),false,(33963/50000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 15, 2, 16, 0],⟨areaIndex (2,4,7),true,(21997/200000)⟩⟩, .regular ⟨.polynomial 3,[20, 14, 0, 15, 2],⟨areaIndex (2,4,8),true,(55033/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(55033/500000)⟩, ⟨areaIndex (2,4,7),true,(21997/200000)⟩, ⟨areaIndex (2,5,8),false,(33963/50000)⟩,
   ⟨areaIndex (4,5,7),false,(27173/40000)⟩, ⟨areaIndex (2,4,8),true,(109317/1000000)⟩, ⟨areaIndex (2,4,7),true,(27313/250000)⟩,
   ⟨areaIndex (2,5,8),false,(17043/25000)⟩, ⟨areaIndex (4,5,7),false,(341677/500000)⟩, ⟨areaIndex (2,4,8),true,(106857/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 4,[12, 1, 18],⟨areaIndex (4,5,7),false,(10603/15625)⟩⟩, .regular ⟨.polynomial 5,[13, 1, 17],⟨areaIndex (2,5,8),false,(678511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 16, 19, 20, 23, 2],⟨areaIndex (2,4,7),true,(110209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[2, 17, 18, 19, 24, 0],⟨areaIndex (2,4,8),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 1, 22],⟨areaIndex (4,5,7),false,(21199/31250)⟩⟩, .regular ⟨.polynomial 1,[17, 1, 21],⟨areaIndex (2,5,8),false,(339181/500000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 23, 2, 24, 0],⟨areaIndex (2,4,7),true,(110253/1000000)⟩⟩, .regular ⟨.polynomial 3,[28, 22, 0, 23, 2],⟨areaIndex (2,4,8),true,(55129/500000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 1, 26],⟨areaIndex (4,5,7),false,(169581/250000)⟩⟩, .regular ⟨.polynomial 5,[21, 1, 25],⟨areaIndex (2,5,8),false,(678319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 24, 27, 28, 31, 2],⟨areaIndex (2,4,7),true,(55133/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[2, 25, 26, 27, 32, 0],⟨areaIndex (2,4,8),true,(55133/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(55133/500000)⟩, ⟨areaIndex (2,4,7),true,(55133/500000)⟩, ⟨areaIndex (2,5,8),false,(678319/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(169581/250000)⟩, ⟨areaIndex (2,4,8),true,(55129/500000)⟩, ⟨areaIndex (2,4,7),true,(110253/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(339181/500000)⟩, ⟨areaIndex (4,5,7),false,(21199/31250)⟩, ⟨areaIndex (2,4,8),true,(22043/200000)⟩,
   ⟨areaIndex (2,4,7),true,(110209/1000000)⟩, ⟨areaIndex (2,5,8),false,(678511/1000000)⟩, ⟨areaIndex (4,5,7),false,(10603/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 0,[24, 1, 30],⟨areaIndex (4,5,7),false,(678311/1000000)⟩⟩, .regular ⟨.polynomial 1,[25, 1, 29],⟨areaIndex (2,5,8),false,(678311/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 31, 2, 32, 0],⟨areaIndex (2,4,7),true,(110269/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 30, 0, 31, 2],⟨areaIndex (2,4,8),true,(110269/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(110269/1000000)⟩, ⟨areaIndex (2,4,7),true,(110269/1000000)⟩, ⟨areaIndex (2,5,8),false,(678311/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(678311/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(110269/1000000)⟩, ⟨areaIndex (2,4,8),true,(110269/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hsub : exported.all (state2.contains) = true := by decide +kernel
  intro e he
  exact hb3 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RStage1
