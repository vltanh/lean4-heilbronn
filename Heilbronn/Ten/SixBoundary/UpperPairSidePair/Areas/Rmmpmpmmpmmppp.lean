module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpmmppp

/-! Scalar-area row `rmmpmpmmpmmppp` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpmmppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,8,9),false,(30693425739761/88474210000000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,8,9) false ((30693425739761/88474210000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC033 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.plucker ⟨5,0,2,8,9⟩)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.plucker ⟨5,0,3,8,9⟩)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.fan (0,2,8) 9)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.fan (2,5,8) 9)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨0,2,5,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨9,2,3,5,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[8, 19, 12],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[21, 17, 11, 5, 8],⟨areaIndex (2,5,9),true,(391341/1000000)⟩⟩,
    ⟨.polynomial 2,[22, 15, 11, 6, 9],⟨areaIndex (3,5,9),true,(1023/3125)⟩⟩, ⟨.polynomial 3,[25, 16, 24, 21, 9],⟨areaIndex (0,3,8),true,(288037/1000000)⟩⟩,
    ⟨.polynomial 4,[0, 15, 25, 18, 9],⟨areaIndex (0,4,8),true,(73261/250000)⟩⟩, ⟨.polynomial 5,[26, 17, 24, 18, 13],⟨areaIndex (5,8,9),true,(46817/200000)⟩⟩,
    ⟨.polynomial 6,[24, 0, 21, 19, 12],⟨areaIndex (3,8,9),true,(48149/500000)⟩⟩, ⟨.polynomial 7,[27, 22, 26, 5, 11],⟨areaIndex (0,2,9),true,(290951/1000000)⟩⟩,
    ⟨.polynomial 8,[28, 1, 27, 5, 7],⟨areaIndex (5,8,9),true,(133093/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, false⟩,[17, 4, 12, 11, 10, 9],⟨areaIndex (0,8,9),false,(85367/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[15, 21, 13, 12, 11, 10],⟨areaIndex (5,8,9),false,(79131/250000)⟩⟩, ⟨.polynomial 9,[3, 30, 26],⟨areaIndex (0,2,8),true,(476951/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(476951/1000000)⟩, ⟨areaIndex (5,8,9),false,(79131/250000)⟩, ⟨areaIndex (0,8,9),false,(85367/500000)⟩,
    ⟨areaIndex (5,8,9),true,(133093/500000)⟩, ⟨areaIndex (0,2,9),true,(290951/1000000)⟩, ⟨areaIndex (3,8,9),true,(48149/500000)⟩,
    ⟨areaIndex (5,8,9),true,(46817/200000)⟩, ⟨areaIndex (0,4,8),true,(73261/250000)⟩, ⟨areaIndex (0,3,8),true,(288037/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(1023/3125)⟩, ⟨areaIndex (2,5,9),true,(391341/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 0,[20, 31, 5],⟨areaIndex (0,3,9),false,(181071/500000)⟩⟩, ⟨.polynomial 10,[19, 28, 4],⟨areaIndex (2,5,9),false,(268557/500000)⟩⟩,
    ⟨.polynomial 11,[2, 34, 24, 4, 21],⟨areaIndex (0,2,9),true,(19213/62500)⟩⟩, ⟨.polynomial 1,[25, 4, 22, 1, 35],⟨areaIndex (2,5,8),false,(845549/1000000)⟩⟩,
    ⟨.polynomial 2,[36, 29, 25, 5, 23],⟨areaIndex (3,5,9),true,(350237/1000000)⟩⟩, ⟨.polynomial 12,[2, 0, 37, 34, 4],⟨areaIndex (2,5,9),true,(19021/40000)⟩⟩,
    ⟨.polynomial 12,[5, 4, 38, 35, 1],⟨areaIndex (0,2,9),false,(371091/1000000)⟩⟩, ⟨.polynomial 7,[39, 34, 38, 1, 0],⟨areaIndex (5,8,9),true,(293097/1000000)⟩⟩,
    ⟨.polynomial 8,[7, 9, 39, 3, 40],⟨areaIndex (3,8,9),false,(23647/200000)⟩⟩, ⟨.polynomial 13,[38, 1, 36, 4, 0],⟨areaIndex (2,5,9),true,(253013/500000)⟩⟩,
    ⟨.polynomial 10,[0, 37, 2],⟨areaIndex (2,5,8),true,(892123/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(892123/1000000)⟩, ⟨areaIndex (2,5,9),true,(253013/500000)⟩, ⟨areaIndex (3,8,9),false,(23647/200000)⟩,
    ⟨areaIndex (5,8,9),true,(293097/1000000)⟩, ⟨areaIndex (0,2,9),false,(371091/1000000)⟩, ⟨areaIndex (2,5,9),true,(19021/40000)⟩,
    ⟨areaIndex (3,5,9),true,(350237/1000000)⟩, ⟨areaIndex (2,5,8),false,(845549/1000000)⟩, ⟨areaIndex (0,2,9),true,(19213/62500)⟩,
    ⟨areaIndex (2,5,9),false,(268557/500000)⟩, ⟨areaIndex (0,3,9),false,(181071/500000)⟩] ++ state0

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
  exact false_of_endpoints (l := 0) (u := 7)
    (index := areaIndex (2,5,8)) (low := (892123/1000000)) (high := (845549/1000000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpmmppp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
