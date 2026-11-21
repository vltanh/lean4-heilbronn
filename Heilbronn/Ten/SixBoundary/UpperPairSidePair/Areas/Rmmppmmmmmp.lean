module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmmmmp

/-! Scalar-area row `rmmppmmmmmp` of the six-contact IIRR proof. -/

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


namespace rmmppmmmmmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,3,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,3,6) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,4,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,5,8) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (2,6,8) 7)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,3,5,7,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨5,2,4,6,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (0,5,9) 7)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.fan (2,5,8) 9)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.fan (2,7,8) 9)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.fan (3,7,8) 9)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.fan (4,5,7) 6)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨9,2,5,7,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.fan (2,5,9) 7)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,2,7,8,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨7,2,5,8,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,2,5,7,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[11, 35, 25],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[11, 34, 22],⟨areaIndex (2,5,7),false,(3263/10000)⟩⟩,
    ⟨.polynomial 2,[11, 29, 21],⟨areaIndex (2,3,7),false,(278657/1000000)⟩⟩, ⟨.polynomial 3,[11, 34, 32],⟨areaIndex (4,5,7),false,(7103/10000)⟩⟩,
    ⟨.polynomial 4,[11, 33, 30],⟨areaIndex (5,7,8),false,(5243/10000)⟩⟩, ⟨.polynomial 5,[11, 32, 31],⟨areaIndex (6,7,8),false,(219571/500000)⟩⟩,
    ⟨.polynomial 6,[36, 32, 34, 33, 12],⟨areaIndex (2,5,7),true,(111557/1000000)⟩⟩, ⟨.polynomial 7,[31, 27, 30, 28, 11],⟨areaIndex (3,4,7),true,(146897/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 22, 30, 23, 13],⟨areaIndex (4,7,8),true,(26253/250000)⟩⟩, ⟨.polynomial 9,[41, 22, 2, 25, 5],⟨areaIndex (2,5,6),true,(1648/15625)⟩⟩,
    ⟨.polynomial 10,[3, 28, 36, 31, 7],⟨areaIndex (5,7,8),true,(25601/125000)⟩⟩, ⟨.polynomial 11,[38, 29, 37, 30, 5],⟨areaIndex (2,3,7),true,(118171/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118171/1000000)⟩, ⟨areaIndex (5,7,8),true,(25601/125000)⟩, ⟨areaIndex (2,5,6),true,(1648/15625)⟩,
    ⟨areaIndex (4,7,8),true,(26253/250000)⟩, ⟨areaIndex (3,4,7),true,(146897/1000000)⟩, ⟨areaIndex (2,5,7),true,(111557/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(219571/500000)⟩, ⟨areaIndex (5,7,8),false,(5243/10000)⟩, ⟨areaIndex (4,5,7),false,(7103/10000)⟩,
    ⟨areaIndex (2,3,7),false,(278657/1000000)⟩, ⟨areaIndex (2,5,7),false,(3263/10000)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[43, 25, 39, 27, 10],⟨areaIndex (4,6,7),true,(4241/40000)⟩⟩, ⟨.polynomial 13,[34, 4, 31, 28, 8],⟨areaIndex (3,4,7),true,(167093/1000000)⟩⟩,
    ⟨.polynomial 14,[51, 39, 49, 42, 25],⟨areaIndex (5,8,9),true,(153543/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[49, 47, 43, 18, 17, 16, 15],⟨areaIndex (2,5,9),true,(505363/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[4, 47, 42, 19, 18, 17, 16],⟨areaIndex (2,7,9),true,(2353/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[3, 35, 20, 19, 18, 17],⟨areaIndex (3,7,9),true,(121661/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[39, 33, 7, 21, 20, 19, 18],⟨areaIndex (5,7,9),true,(8711/50000)⟩⟩, ⟨.polynomial 15,[57, 55, 0],⟨areaIndex (0,5,9),true,(18011/50000)⟩⟩,
    ⟨.polynomial 1,[8, 13, 41],⟨areaIndex (2,3,5),true,(40341/125000)⟩⟩, ⟨.polynomial 3,[29, 52, 14],⟨areaIndex (4,5,7),false,(691743/1000000)⟩⟩,
    ⟨.polynomial 16,[6, 47, 7],⟨areaIndex (2,5,8),true,(375953/500000)⟩⟩, ⟨.polynomial 16,[30, 7, 48],⟨areaIndex (5,8,9),false,(297937/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(297937/1000000)⟩, ⟨areaIndex (2,5,8),true,(375953/500000)⟩, ⟨areaIndex (4,5,7),false,(691743/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(40341/125000)⟩, ⟨areaIndex (0,5,9),true,(18011/50000)⟩, ⟨areaIndex (5,7,9),true,(8711/50000)⟩,
    ⟨areaIndex (3,7,9),true,(121661/1000000)⟩, ⟨areaIndex (2,7,9),true,(2353/15625)⟩, ⟨areaIndex (2,5,9),true,(505363/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(153543/1000000)⟩, ⟨areaIndex (3,4,7),true,(167093/1000000)⟩, ⟨areaIndex (4,6,7),true,(4241/40000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 17,[7, 49, 36],⟨areaIndex (2,7,8),true,(21037/62500)⟩⟩, ⟨.polynomial 18,[7, 42, 37],⟨areaIndex (3,7,8),true,(307661/1000000)⟩⟩,
    ⟨.polynomial 19,[42, 13, 39],⟨areaIndex (4,5,7),true,(11681/40000)⟩⟩, ⟨.polynomial 6,[17, 2, 4, 54, 33],⟨areaIndex (2,5,7),true,(5199/40000)⟩⟩,
    ⟨.polynomial 9,[60, 41, 0, 44, 6],⟨areaIndex (2,5,6),true,(110777/1000000)⟩⟩, ⟨.polynomial 10,[1, 3, 4, 50, 26],⟨areaIndex (5,7,8),true,(127919/500000)⟩⟩,
    ⟨.polynomial 20,[10, 55, 65, 14, 29],⟨areaIndex (5,8,9),true,(99791/500000)⟩⟩, ⟨.polynomial 21,[15, 43, 56, 12, 7],⟨areaIndex (2,7,9),true,(212129/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[11, 64, 9, 35, 34, 33, 32],⟨areaIndex (2,5,9),true,(67629/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[54, 6, 3, 36, 35, 34, 33],⟨areaIndex (5,7,9),true,(191689/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 59, 3],⟨areaIndex (2,5,8),true,(416807/500000)⟩⟩, ⟨.polynomial 16,[42, 60, 4],⟨areaIndex (2,5,9),false,(301859/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(301859/500000)⟩, ⟨areaIndex (2,5,8),true,(416807/500000)⟩, ⟨areaIndex (5,7,9),true,(191689/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(67629/125000)⟩, ⟨areaIndex (2,7,9),true,(212129/1000000)⟩, ⟨areaIndex (5,8,9),true,(99791/500000)⟩,
    ⟨areaIndex (5,7,8),true,(127919/500000)⟩, ⟨areaIndex (2,5,6),true,(110777/1000000)⟩, ⟨areaIndex (2,5,7),true,(5199/40000)⟩,
    ⟨areaIndex (4,5,7),true,(11681/40000)⟩, ⟨areaIndex (3,7,8),true,(307661/1000000)⟩, ⟨areaIndex (2,7,8),true,(21037/62500)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 16,[43, 3, 61],⟨areaIndex (5,8,9),false,(65567/250000)⟩⟩, ⟨.polynomial 22,[1, 9, 3],⟨areaIndex (2,7,9),false,(141027/500000)⟩⟩,
    ⟨.polynomial 5,[44, 65, 13],⟨areaIndex (6,7,8),false,(7631/20000)⟩⟩, ⟨.polynomial 17,[7, 64, 51],⟨areaIndex (2,7,8),true,(398129/1000000)⟩⟩,
    ⟨.polynomial 6,[11, 0, 5, 67, 46],⟨areaIndex (2,5,7),true,(37487/250000)⟩⟩, ⟨.polynomial 23,[0, 10, 6, 7, 5],⟨areaIndex (5,7,8),true,(62851/200000)⟩⟩,
    ⟨.polynomial 24,[69, 0, 2, 55, 3],⟨areaIndex (2,5,7),true,(86819/500000)⟩⟩, ⟨.polynomial 25,[0, 55, 3, 9, 5],⟨areaIndex (5,7,8),true,(81957/250000)⟩⟩,
    ⟨.polynomial 26,[9, 56, 69, 0, 7],⟨areaIndex (2,7,8),true,(205923/500000)⟩⟩, ⟨.polynomial 4,[2, 0, 1],⟨areaIndex (2,5,8),true,(28541/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28541/31250)⟩, ⟨areaIndex (2,7,8),true,(205923/500000)⟩, ⟨areaIndex (5,7,8),true,(81957/250000)⟩,
    ⟨areaIndex (2,5,7),true,(86819/500000)⟩, ⟨areaIndex (5,7,8),true,(62851/200000)⟩, ⟨areaIndex (2,5,7),true,(37487/250000)⟩,
    ⟨areaIndex (2,7,8),true,(398129/1000000)⟩, ⟨areaIndex (6,7,8),false,(7631/20000)⟩, ⟨areaIndex (2,7,9),false,(141027/500000)⟩,
    ⟨areaIndex (5,8,9),false,(65567/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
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
  have hb3 := replay_sound hs hx hrel hb2 areaSteps3_checked
  exact false_of_endpoints (l := 0) (u := 53)
    (index := areaIndex (2,5,8)) (low := (28541/31250)) (high := (8963/10000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmmmmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
