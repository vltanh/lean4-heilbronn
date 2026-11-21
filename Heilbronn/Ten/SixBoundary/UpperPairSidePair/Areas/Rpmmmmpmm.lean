module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rpmmmmpmm

/-! Scalar-area row `rpmmmmpmm` of the six-contact IIRR proof. -/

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


namespace rpmmmmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,8),false,(372180827/1570000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(347/500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,8) true ((372180827/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC049 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,1,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (4,1,8) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨2,3,4,6,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,4,6,7,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨4,2,3,1,6⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨8,2,3,1,6⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨8,2,3,1,7⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨8,2,3,1,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨9,2,3,7,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.fan (3,4,1) 6)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.fan (3,4,8) 9)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.fan (3,1,8) 9)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.fan (3,1,9) 7)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.fan (3,6,8) 9)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.fan (4,7,8) 9)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨3,4,1,7,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨3,1,6,7,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,2,3,1,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨7,2,1,8,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (2,1,8) 7)

def clause23 : Clause := [(rel23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[11, 30, 20],⟨areaIndex (2,4,6),false,(7103/10000)⟩⟩, ⟨.polynomial 1,[7, 25, 22],⟨areaIndex (1,7,8),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 2,[6, 21, 20],⟨areaIndex (1,6,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 3,[40, 34, 38, 36, 11],⟨areaIndex (2,3,4),true,(7997/62500)⟩⟩,
    ⟨.polynomial 4,[36, 32, 35, 33, 3],⟨areaIndex (2,7,8),true,(25479/200000)⟩⟩, ⟨.polynomial 5,[1, 24, 38, 31, 15],⟨areaIndex (3,4,6),true,(103763/500000)⟩⟩,
    ⟨.polynomial 6,[34, 29, 18, 3, 15],⟨areaIndex (3,6,8),true,(186319/500000)⟩⟩, ⟨.polynomial 7,[42, 23, 2, 30, 16],⟨areaIndex (3,7,8),true,(60553/500000)⟩⟩,
    ⟨.polynomial 8,[17, 13, 43, 23, 31],⟨areaIndex (2,8,9),false,(198437/1000000)⟩⟩, ⟨.polynomial 9,[32, 22, 1, 24, 7],⟨areaIndex (3,8,9),true,(123433/1000000)⟩⟩,
    ⟨.polynomial 9,[33, 23, 2, 25, 15],⟨areaIndex (1,7,8),true,(489063/1000000)⟩⟩, ⟨.polynomial 10,[45, 24, 38, 1, 2],⟨areaIndex (3,7,9),true,(50717/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(50717/500000)⟩, ⟨areaIndex (1,7,8),true,(489063/1000000)⟩, ⟨areaIndex (3,8,9),true,(123433/1000000)⟩,
    ⟨areaIndex (2,8,9),false,(198437/1000000)⟩, ⟨areaIndex (3,7,8),true,(60553/500000)⟩, ⟨areaIndex (3,6,8),true,(186319/500000)⟩,
    ⟨areaIndex (3,4,6),true,(103763/500000)⟩, ⟨areaIndex (2,7,8),true,(25479/200000)⟩, ⟨areaIndex (2,3,4),true,(7997/62500)⟩,
    ⟨areaIndex (1,6,8),false,(547371/1000000)⟩, ⟨areaIndex (1,7,8),false,(614137/1000000)⟩, ⟨areaIndex (2,4,6),false,(7103/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[37, 25, 0, 29, 17],⟨areaIndex (4,7,9),true,(5833/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[49, 45, 8, 16, 15, 14, 13],⟨areaIndex (2,7,9),true,(5119/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[8, 7, 17, 16, 15, 14],⟨areaIndex (3,6,9),true,(79113/500000)⟩⟩, ⟨.polynomial 12,[22, 9, 34],⟨areaIndex (3,1,6),false,(332439/500000)⟩⟩,
    ⟨.polynomial 13,[41, 6, 33],⟨areaIndex (3,4,8),true,(309433/1000000)⟩⟩, ⟨.polynomial 1,[41, 9, 6],⟨areaIndex (3,1,8),true,(703169/1000000)⟩⟩,
    ⟨.polynomial 1,[24, 42, 7],⟨areaIndex (3,7,8),false,(109037/500000)⟩⟩, ⟨.polynomial 14,[25, 9, 34],⟨areaIndex (3,1,9),false,(72963/125000)⟩⟩,
    ⟨.polynomial 15,[0, 44, 8],⟨areaIndex (1,7,9),false,(38927/100000)⟩⟩, ⟨.polynomial 16,[6, 11, 35],⟨areaIndex (3,6,8),true,(374659/1000000)⟩⟩,
    ⟨.polynomial 17,[9, 39, 35],⟨areaIndex (4,7,8),true,(15133/50000)⟩⟩, ⟨.polynomial 18,[30, 4, 6, 47, 5],⟨areaIndex (3,4,7),false,(64619/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(64619/250000)⟩, ⟨areaIndex (4,7,8),true,(15133/50000)⟩, ⟨areaIndex (3,6,8),true,(374659/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(38927/100000)⟩, ⟨areaIndex (3,1,9),false,(72963/125000)⟩, ⟨areaIndex (3,7,8),false,(109037/500000)⟩,
    ⟨areaIndex (3,1,8),true,(703169/1000000)⟩, ⟨areaIndex (3,4,8),true,(309433/1000000)⟩, ⟨areaIndex (3,1,6),false,(332439/500000)⟩,
    ⟨areaIndex (3,6,9),true,(79113/500000)⟩, ⟨areaIndex (2,7,9),true,(5119/50000)⟩, ⟨areaIndex (4,7,9),true,(5833/50000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 19,[48, 2, 6, 46, 8],⟨areaIndex (3,7,8),true,(150761/1000000)⟩⟩, ⟨.polynomial 20,[61, 2, 57, 0, 1],⟨areaIndex (2,7,8),true,(163141/1000000)⟩⟩,
    ⟨.polynomial 21,[62, 15, 0, 50, 7],⟨areaIndex (2,1,7),true,(278139/1000000)⟩⟩, ⟨.polynomial 22,[0, 40, 13, 16, 6],⟨areaIndex (2,7,8),true,(7803/40000)⟩⟩,
    ⟨.polynomial 7,[63, 17, 0, 10, 37],⟨areaIndex (3,7,8),true,(19343/100000)⟩⟩, ⟨.polynomial 9,[11, 42, 0, 44, 34],⟨areaIndex (1,7,8),true,(537959/1000000)⟩⟩,
    ⟨.polynomial 23,[3, 2, 0],⟨areaIndex (2,1,8),true,(1011173/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(1011173/1000000)⟩, ⟨areaIndex (1,7,8),true,(537959/1000000)⟩, ⟨areaIndex (3,7,8),true,(19343/100000)⟩,
    ⟨areaIndex (2,7,8),true,(7803/40000)⟩, ⟨areaIndex (2,1,7),true,(278139/1000000)⟩, ⟨areaIndex (2,7,8),true,(163141/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(150761/1000000)⟩] ++ state1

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
  exact false_of_endpoints (l := 0) (u := 40)
    (index := areaIndex (2,1,8)) (low := (1011173/1000000)) (high := (1482528013/1570000000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpmmmmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
