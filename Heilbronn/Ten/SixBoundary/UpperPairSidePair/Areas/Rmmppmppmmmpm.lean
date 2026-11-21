module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmppmmmpm

/-! Scalar-area row `rmmppmppmmmpm` of the six-contact IIRR proof. -/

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


namespace rmmppmppmmmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,1) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (0,5,8) 9)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.fan (0,5,9) 7)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨9,0,5,7,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 34, 19],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[9, 32, 16],⟨areaIndex (0,7,8),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[7, 24, 18],⟨areaIndex (3,4,7),false,(148351/250000)⟩⟩, ⟨.polynomial 3,[44, 38, 43, 42, 15],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 4,[45, 33, 44, 41, 16],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 4,[46, 34, 45, 42, 18],⟨areaIndex (0,3,1),true,(124191/1000000)⟩⟩,
    ⟨.polynomial 5,[2, 38, 46, 42, 15],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩, ⟨.polynomial 6,[0, 40, 2, 43, 15],⟨areaIndex (0,2,4),true,(38899/250000)⟩⟩,
    ⟨.polynomial 7,[44, 36, 42, 39, 7],⟨areaIndex (0,4,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 8,[50, 30, 3, 35, 20],⟨areaIndex (2,3,1),true,(137987/1000000)⟩⟩,
    ⟨.polynomial 9,[0, 34, 36, 35, 14],⟨areaIndex (2,3,4),true,(64389/500000)⟩⟩, ⟨.polynomial 10,[3, 36, 46, 0, 18],⟨areaIndex (0,3,4),true,(199277/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(199277/1000000)⟩, ⟨areaIndex (2,3,4),true,(64389/500000)⟩, ⟨areaIndex (2,3,1),true,(137987/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(128181/1000000)⟩, ⟨areaIndex (0,2,4),true,(38899/250000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩,
    ⟨areaIndex (0,3,1),true,(124191/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩,
    ⟨areaIndex (3,4,7),false,(148351/250000)⟩, ⟨areaIndex (0,7,8),false,(316233/500000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[0, 29, 48, 36, 18],⟨areaIndex (0,4,8),true,(286021/1000000)⟩⟩, ⟨.polynomial 12,[4, 30, 0, 31, 23],⟨areaIndex (4,7,8),true,(152659/1000000)⟩⟩,
    ⟨.polynomial 13,[37, 0, 34, 32, 11],⟨areaIndex (5,7,8),true,(77551/500000)⟩⟩, ⟨.polynomial 14,[45, 29, 42, 0, 13],⟨areaIndex (5,8,9),true,(62427/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[54, 52, 46, 19, 18, 17, 16],⟨areaIndex (0,5,9),true,(505363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[40, 35, 2, 20, 19, 18, 17],⟨areaIndex (5,7,9),true,(20083/125000)⟩⟩,
    ⟨.polynomial 15,[1, 45, 2],⟨areaIndex (0,5,8),true,(723217/1000000)⟩⟩, ⟨.polynomial 15,[27, 46, 3],⟨areaIndex (0,5,9),false,(150153/250000)⟩⟩,
    ⟨.polynomial 15,[28, 3, 47],⟨areaIndex (5,8,9),false,(220103/1000000)⟩⟩, ⟨.polynomial 16,[1, 52, 3],⟨areaIndex (0,7,9),false,(86737/250000)⟩⟩,
    ⟨.polynomial 17,[53, 6, 3, 4, 2],⟨areaIndex (5,7,8),true,(212793/1000000)⟩⟩, ⟨.polynomial 18,[6, 37, 50, 5, 2],⟨areaIndex (0,7,9),true,(35177/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(35177/125000)⟩, ⟨areaIndex (5,7,8),true,(212793/1000000)⟩, ⟨areaIndex (0,7,9),false,(86737/250000)⟩,
    ⟨areaIndex (5,8,9),false,(220103/1000000)⟩, ⟨areaIndex (0,5,9),false,(150153/250000)⟩, ⟨areaIndex (0,5,8),true,(723217/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(20083/125000)⟩, ⟨areaIndex (0,5,9),true,(505363/1000000)⟩, ⟨areaIndex (5,8,9),true,(62427/500000)⟩,
    ⟨areaIndex (5,7,8),true,(77551/500000)⟩, ⟨areaIndex (4,7,8),true,(152659/1000000)⟩, ⟨areaIndex (0,4,8),true,(286021/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 18,[7, 38, 51, 6, 2],⟨areaIndex (5,8,9),true,(178529/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[48, 43, 2, 28, 27, 26, 25],⟨areaIndex (5,7,9),true,(88199/500000)⟩⟩,
    ⟨.polynomial 15,[34, 53, 1],⟨areaIndex (0,5,9),false,(546937/1000000)⟩⟩, ⟨.polynomial 16,[58, 3, 1],⟨areaIndex (0,5,9),true,(275407/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(275407/500000)⟩, ⟨areaIndex (0,5,9),false,(546937/1000000)⟩, ⟨areaIndex (5,7,9),true,(88199/500000)⟩,
    ⟨areaIndex (5,8,9),true,(178529/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  have hb2 := replay_sound hs hx hrel hb1 areaSteps2_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,5,9)) (low := (275407/500000)) (high := (546937/1000000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmppmmmpm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
