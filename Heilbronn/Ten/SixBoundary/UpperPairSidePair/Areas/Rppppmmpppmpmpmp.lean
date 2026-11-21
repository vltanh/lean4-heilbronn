module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmpppmpmpmp

/-! Scalar-area row `rppppmmpppmpmpmp` of the six-contact IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars Relation SignedPoly)
open ScalarTrace


namespace rppppmmpppmpmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(12096100910929/44237105000000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (0,8,9),false,(1578991433/4423710500)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) true ((12096100910929/44237105000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC064 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (0,8,9) true ((1578991433/4423710500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC059 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,8) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (0,8,9) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,4,7,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,5,7,8,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,0,7,8,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,3,5,1,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨5,0,4,7,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨7,0,4,8,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[8, 31, 20],⟨areaIndex (0,5,7),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[27, 6, 2],⟨areaIndex (0,4,9),true,(182061/1000000)⟩⟩,
    ⟨.polynomial 2,[8, 27, 12],⟨areaIndex (0,6,8),false,(316233/500000)⟩⟩, ⟨.polynomial 3,[8, 26, 25],⟨areaIndex (7,8,9),false,(170939/1000000)⟩⟩,
    ⟨.polynomial 4,[34, 30, 33, 31, 1],⟨areaIndex (0,3,4),true,(319819/1000000)⟩⟩, ⟨.polynomial 5,[12, 4, 33, 28, 29],⟨areaIndex (0,4,7),false,(254321/1000000)⟩⟩,
    ⟨.polynomial 6,[34, 27, 4, 30, 13],⟨areaIndex (0,5,9),true,(140731/500000)⟩⟩, ⟨.polynomial 7,[33, 29, 5, 30, 12],⟨areaIndex (0,4,7),true,(228257/1000000)⟩⟩,
    ⟨.polynomial 7,[2, 13, 34, 30, 31],⟨areaIndex (0,4,9),false,(17631/62500)⟩⟩, ⟨.polynomial 8,[33, 31, 2, 32, 14],⟨areaIndex (0,5,7),true,(50831/200000)⟩⟩,
    ⟨.polynomial 8,[9, 15, 34, 32, 33],⟨areaIndex (0,5,9),false,(37703/100000)⟩⟩, ⟨.polynomial 9,[30, 26, 29, 27, 14],⟨areaIndex (3,4,7),true,(146897/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(146897/1000000)⟩, ⟨areaIndex (0,5,9),false,(37703/100000)⟩, ⟨areaIndex (0,5,7),true,(50831/200000)⟩,
    ⟨areaIndex (0,4,9),false,(17631/62500)⟩, ⟨areaIndex (0,4,7),true,(228257/1000000)⟩, ⟨areaIndex (0,5,9),true,(140731/500000)⟩,
    ⟨areaIndex (0,4,7),false,(254321/1000000)⟩, ⟨areaIndex (0,3,4),true,(319819/1000000)⟩, ⟨areaIndex (7,8,9),false,(170939/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(316233/500000)⟩, ⟨areaIndex (0,4,9),true,(182061/1000000)⟩, ⟨areaIndex (0,5,7),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[7, 23, 38, 29, 3],⟨areaIndex (3,4,8),true,(33423/100000)⟩⟩, ⟨.polynomial 11,[5, 24, 39, 25, 4],⟨areaIndex (4,7,8),true,(60809/200000)⟩⟩,
    ⟨.polynomial 12,[32, 27, 1, 28, 16],⟨areaIndex (3,4,5),true,(153203/500000)⟩⟩, ⟨.polynomial 13,[0, 26, 32, 28, 19],⟨areaIndex (4,5,9),true,(19957/125000)⟩⟩,
    ⟨.polynomial 14,[4, 27, 33, 2, 20],⟨areaIndex (4,7,9),true,(15373/125000)⟩⟩, ⟨.polynomial 15,[45, 26, 7, 1, 6],⟨areaIndex (4,5,7),true,(157041/500000)⟩⟩,
    ⟨.polynomial 16,[42, 27, 17, 18, 7],⟨areaIndex (5,7,8),true,(77793/250000)⟩⟩, ⟨.polynomial 17,[11, 0, 42, 1, 18],⟨areaIndex (4,7,8),true,(359199/1000000)⟩⟩,
    ⟨.polynomial 18,[43, 3, 42, 0, 16],⟨areaIndex (0,4,7),true,(262333/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(262333/1000000)⟩, ⟨areaIndex (4,7,8),true,(359199/1000000)⟩, ⟨areaIndex (5,7,8),true,(77793/250000)⟩,
    ⟨areaIndex (4,5,7),true,(157041/500000)⟩, ⟨areaIndex (4,7,9),true,(15373/125000)⟩, ⟨areaIndex (4,5,9),true,(19957/125000)⟩,
    ⟨areaIndex (3,4,5),true,(153203/500000)⟩, ⟨areaIndex (4,7,8),true,(60809/200000)⟩, ⟨areaIndex (3,4,8),true,(33423/100000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  exact false_of_endpoints (l := 0) (u := 15)
    (index := areaIndex (0,4,7)) (low := (262333/1000000)) (high := (254321/1000000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmpppmpmpmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
