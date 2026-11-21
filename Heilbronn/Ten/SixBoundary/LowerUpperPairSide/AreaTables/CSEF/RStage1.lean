module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/r-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((307013/1000000),(907/1000)), ((119811/1000000),(333587/500000)), ((243137/1000000),(897591/1000000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
  [⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .affine (2,3,4,7)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,4,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 12, 10],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 10, 7],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 16, 19, 18, 5],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 3,[16, 11, 15, 12, 1],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 8, 0, 10, 3],⟨areaIndex (2,4,8),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 5,[5, 17, 1],⟨areaIndex (3,4,7),false,(669501/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 1, 12],⟨areaIndex (2,3,8),false,(667587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, false⟩,[7, 13, 2, 18, 9, 8],⟨areaIndex (1,4,8),false,(14869/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[1, 13, 16, 20, 21, 3],⟨areaIndex (2,4,7),true,(111861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[3, 13, 14, 15, 22, 0],⟨areaIndex (2,4,8),true,(111941/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 22, 1],⟨areaIndex (3,4,7),false,(664711/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 1, 17],⟨areaIndex (2,3,8),false,(664631/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(664631/1000000)⟩, ⟨areaIndex (3,4,7),false,(664711/1000000)⟩, ⟨areaIndex (2,4,8),true,(111941/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(111861/1000000)⟩, ⟨areaIndex (1,4,8),false,(14869/25000)⟩, ⟨areaIndex (2,3,8),false,(667587/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(669501/1000000)⟩, ⟨areaIndex (2,4,8),true,(21797/200000)⟩, ⟨areaIndex (2,4,7),true,(107071/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 3,[25, 20, 24, 2, 0],⟨areaIndex (2,4,7),true,(112773/1000000)⟩⟩, .regular ⟨.polynomial 4,[26, 17, 0, 19, 2],⟨areaIndex (2,4,8),true,(903/8000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 26, 1],⟨areaIndex (3,4,7),false,(663799/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 1, 21],⟨areaIndex (2,3,8),false,(663697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 21, 24, 28, 29, 2],⟨areaIndex (2,4,7),true,(56531/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[2, 21, 22, 23, 30, 0],⟨areaIndex (2,4,8),true,(113071/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 30, 1],⟨areaIndex (3,4,7),false,(66351/100000)⟩⟩, .regular ⟨.polynomial 1,[19, 1, 25],⟨areaIndex (2,3,8),false,(663501/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[33, 28, 32, 2, 0],⟨areaIndex (2,4,7),true,(113123/1000000)⟩⟩, .regular ⟨.polynomial 4,[34, 25, 0, 27, 2],⟨areaIndex (2,4,8),true,(113129/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[22, 34, 1],⟨areaIndex (3,4,7),false,(663449/1000000)⟩⟩, .regular ⟨.polynomial 6,[23, 1, 29],⟨areaIndex (2,3,8),false,(663443/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(663443/1000000)⟩, ⟨areaIndex (3,4,7),false,(663449/1000000)⟩, ⟨areaIndex (2,4,8),true,(113129/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(113123/1000000)⟩, ⟨areaIndex (2,3,8),false,(663501/1000000)⟩, ⟨areaIndex (3,4,7),false,(66351/100000)⟩,
   ⟨areaIndex (2,4,8),true,(113071/1000000)⟩, ⟨areaIndex (2,4,7),true,(56531/500000)⟩, ⟨areaIndex (2,3,8),false,(663697/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(663799/1000000)⟩, ⟨areaIndex (2,4,8),true,(903/8000)⟩, ⟨areaIndex (2,4,7),true,(112773/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 29, 32, 36, 37, 2],⟨areaIndex (2,4,7),true,(113141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 29, 30, 31, 41, 22, 40],⟨areaIndex (1,2,8),true,(93899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[3, 30, 31, 32, 39, 1],⟨areaIndex (2,4,8),true,(56571/500000)⟩⟩, .regular ⟨.polynomial 0,[27, 39, 2],⟨areaIndex (3,4,7),false,(663431/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[28, 1, 34],⟨areaIndex (2,3,8),false,(66343/100000)⟩⟩, .regular ⟨.polynomial 3,[42, 37, 41, 2, 0],⟨areaIndex (2,4,7),true,(22629/200000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 34, 0, 36, 2],⟨areaIndex (2,4,8),true,(22629/200000)⟩⟩, .regular ⟨.polynomial 5,[31, 43, 1],⟨areaIndex (3,4,7),false,(663427/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 1, 38],⟨areaIndex (2,3,8),false,(663427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[0, 38, 41, 45, 46, 2],⟨areaIndex (2,4,7),true,(56573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[2, 38, 39, 40, 47, 0],⟨areaIndex (2,4,8),true,(56573/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(56573/500000)⟩, ⟨areaIndex (2,4,7),true,(56573/500000)⟩, ⟨areaIndex (2,3,8),false,(663427/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(663427/1000000)⟩, ⟨areaIndex (2,4,8),true,(22629/200000)⟩, ⟨areaIndex (2,4,7),true,(22629/200000)⟩,
   ⟨areaIndex (2,3,8),false,(66343/100000)⟩, ⟨areaIndex (3,4,7),false,(663431/1000000)⟩, ⟨areaIndex (2,4,8),true,(56571/500000)⟩,
   ⟨areaIndex (1,2,8),true,(93899/1000000)⟩, ⟨areaIndex (2,4,7),true,(113141/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(93899/1000000)⟩, ⟨areaIndex (1,4,8),false,(14869/25000)⟩, ⟨areaIndex (2,4,7),true,(56573/500000)⟩,
   ⟨areaIndex (2,4,8),true,(56573/500000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RStage1
