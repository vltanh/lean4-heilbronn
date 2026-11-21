module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmpmmmmm

/-! Scalar-area row `rmpppmpmmmmm` of the six-contact BIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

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
open UpperPairSidePair (cost_seed cap_seed zero_seed equation_clause quad_cost_clause signed_clause)
open UpperPairSidePair.ScalarTrace

namespace rmpppmpmmmmm

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨5,0,1,7,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨8,0,4,1,6⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨8,0,5,1,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.affine (0,4,1,8))

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.affine (0,4,7,8))

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.affine (4,1,7,8))

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,1,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[4, 21, 11],⟨areaIndex (0,5,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[4, 23, 17],⟨areaIndex (4,6,8),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[2, 15, 14],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[22, 10, 21, 11, 2],⟨areaIndex (5,1,8),true,(128181/1000000)⟩⟩,
    ⟨.polynomial 4,[25, 11, 19, 15, 3],⟨areaIndex (4,7,8),true,(128181/1000000)⟩⟩, ⟨.polynomial 5,[25, 1, 22, 15, 7],⟨areaIndex (4,1,8),true,(17263/50000)⟩⟩,
    ⟨.polynomial 6,[7, 4, 22, 0, 26],⟨areaIndex (1,6,8),false,(11799/20000)⟩⟩, ⟨.polynomial 7,[27, 13, 21, 1, 8],⟨areaIndex (4,8,9),true,(14761/125000)⟩⟩,
    ⟨.polynomial 7,[9, 5, 28, 14, 2],⟨areaIndex (0,8,9),false,(79893/500000)⟩⟩, ⟨.polynomial 8,[29, 14, 25, 1, 0],⟨areaIndex (4,6,8),true,(236329/500000)⟩⟩,
    ⟨.polynomial 9,[27, 17, 25, 6, 12],⟨areaIndex (1,7,8),true,(37509/200000)⟩⟩, ⟨.polynomial 10,[8, 4, 1, 17, 16],⟨areaIndex (4,1,8),false,(113789/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(113789/250000)⟩, ⟨areaIndex (1,7,8),true,(37509/200000)⟩, ⟨areaIndex (4,6,8),true,(236329/500000)⟩,
    ⟨areaIndex (0,8,9),false,(79893/500000)⟩, ⟨areaIndex (4,8,9),true,(14761/125000)⟩, ⟨areaIndex (1,6,8),false,(11799/20000)⟩,
    ⟨areaIndex (4,1,8),true,(17263/50000)⟩, ⟨areaIndex (4,7,8),true,(128181/1000000)⟩, ⟨areaIndex (5,1,8),true,(128181/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (4,6,8),false,(269733/500000)⟩, ⟨areaIndex (0,5,7),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[32, 13, 0],⟨areaIndex (0,4,1),false,(289811/500000)⟩⟩, ⟨.polynomial 12,[16, 28, 8],⟨areaIndex (0,4,7),true,(19343/200000)⟩⟩,
    ⟨.polynomial 13,[23, 2, 3],⟨areaIndex (4,7,8),false,(174611/1000000)⟩⟩, ⟨.polynomial 13,[24, 10, 4],⟨areaIndex (4,1,8),true,(204363/500000)⟩⟩,
    ⟨.polynomial 14,[2, 0, 36, 25, 1],⟨areaIndex (0,4,1),true,(596021/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(596021/1000000)⟩, ⟨areaIndex (4,1,8),true,(204363/500000)⟩, ⟨areaIndex (4,7,8),false,(174611/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(19343/200000)⟩, ⟨areaIndex (0,4,1),false,(289811/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,4,1)) (low := (596021/1000000)) (high := (289811/500000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpppmpmmmmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
