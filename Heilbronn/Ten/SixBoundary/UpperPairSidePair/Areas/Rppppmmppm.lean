module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmppm

/-! Scalar-area row `rppppmmppm` of the six-contact IIRR proof. -/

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


namespace rppppmmppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,7,8),false,(24560301609177923/33724760230000000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(347/500)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,7,8) true ((24560301609177923/33724760230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (5,7,8) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (5,7,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨7,5,6,8,9⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨8,5,6,7,9⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨9,3,5,6,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.quad (0,2,8,5) [6, 7, 9] true)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.quad (0,3,8,5) [6, 7, 9] true)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.fan (4,7,8) 9)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.fan (5,6,8) 9)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.fan (5,7,9) 6)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,2,3,5,7⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,2,5,6,7⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,2,5,6,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨9,5,6,7,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.fan (2,4,8) 9)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨2,3,4,7,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨6,5,7,8,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,2,8,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,5) [6, 7, 9] true (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[4, 17, 14],⟨areaIndex (5,6,8),false,(271129/500000)⟩⟩, ⟨.polynomial 1,[5, 16, 12],⟨areaIndex (5,7,9),false,(271129/500000)⟩⟩,
    ⟨.polynomial 2,[19, 13, 18, 15, 0],⟨areaIndex (6,7,8),true,(67487/500000)⟩⟩, ⟨.polynomial 3,[19, 15, 18, 0, 2],⟨areaIndex (7,8,9),true,(142173/1000000)⟩⟩,
    ⟨.polynomial 4,[29, 19, 25, 24, 9],⟨areaIndex (3,5,9),true,(279/2500)⟩⟩, ⟨.polynomial 5,[30, 1, 27, 23, 11],⟨areaIndex (4,7,9),true,(141103/1000000)⟩⟩,
    ⟨.polynomial 6,[1, 18, 29, 21, 12],⟨areaIndex (5,6,9),true,(3069/25000)⟩⟩, ⟨.polynomial 7,[17],⟨areaIndex (2,5,8),true,(278461/500000)⟩⟩,
    ⟨.polynomial 8,[17],⟨areaIndex (3,5,8),true,(202989/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[33, 28, 6, 12, 11, 10, 9],⟨areaIndex (6,7,9),true,(104447/1000000)⟩⟩,
    ⟨.polynomial 9,[4, 28, 6],⟨areaIndex (4,7,8),true,(94069/250000)⟩⟩, ⟨.polynomial 10,[4, 26, 23],⟨areaIndex (5,6,8),true,(7719/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(7719/25000)⟩, ⟨areaIndex (4,7,8),true,(94069/250000)⟩, ⟨areaIndex (6,7,9),true,(104447/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(202989/500000)⟩, ⟨areaIndex (2,5,8),true,(278461/500000)⟩, ⟨areaIndex (5,6,9),true,(3069/25000)⟩,
    ⟨areaIndex (4,7,9),true,(141103/1000000)⟩, ⟨areaIndex (3,5,9),true,(279/2500)⟩, ⟨areaIndex (7,8,9),true,(142173/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(67487/500000)⟩, ⟨areaIndex (5,7,9),false,(271129/500000)⟩, ⟨areaIndex (5,6,8),false,(271129/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 0,[16, 29, 9],⟨areaIndex (5,6,8),false,(125071/250000)⟩⟩, ⟨.polynomial 0,[17, 30, 1],⟨areaIndex (6,7,8),false,(163249/500000)⟩⟩,
    ⟨.polynomial 1,[18, 29, 10],⟨areaIndex (5,7,9),false,(98617/200000)⟩⟩, ⟨.polynomial 11,[32, 8, 5],⟨areaIndex (5,7,9),true,(320207/1000000)⟩⟩,
    ⟨.polynomial 12,[43, 5, 42, 35, 2],⟨areaIndex (2,4,7),true,(133669/1000000)⟩⟩, ⟨.polynomial 2,[34, 13, 33, 7, 2],⟨areaIndex (6,7,8),true,(8691/50000)⟩⟩,
    ⟨.polynomial 13,[47, 34, 44, 9, 25],⟨areaIndex (3,7,8),true,(114133/1000000)⟩⟩, ⟨.polynomial 14,[11, 1, 45, 7, 23],⟨areaIndex (2,6,8),true,(34471/200000)⟩⟩,
    ⟨.polynomial 15,[12, 32, 0, 35, 7],⟨areaIndex (2,8,9),true,(8473/62500)⟩⟩, ⟨.polynomial 16,[27, 25, 2, 36, 12],⟨areaIndex (7,8,9),false,(2519/10000)⟩⟩,
    ⟨.polynomial 3,[38, 34, 37, 4, 9],⟨areaIndex (7,8,9),true,(80661/500000)⟩⟩, ⟨.polynomial 17,[51, 41, 2, 48, 29],⟨areaIndex (2,4,9),true,(6857/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6857/50000)⟩, ⟨areaIndex (7,8,9),true,(80661/500000)⟩, ⟨areaIndex (7,8,9),false,(2519/10000)⟩,
    ⟨areaIndex (2,8,9),true,(8473/62500)⟩, ⟨areaIndex (2,6,8),true,(34471/200000)⟩, ⟨areaIndex (3,7,8),true,(114133/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(8691/50000)⟩, ⟨areaIndex (2,4,7),true,(133669/1000000)⟩, ⟨areaIndex (5,7,9),true,(320207/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(98617/200000)⟩, ⟨areaIndex (6,7,8),false,(163249/500000)⟩, ⟨areaIndex (5,6,8),false,(125071/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 18,[8, 36, 39, 14, 2],⟨areaIndex (5,6,9),true,(156779/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[49, 44, 7, 28, 27, 26, 25],⟨areaIndex (6,7,9),true,(115041/1000000)⟩⟩,
    ⟨.polynomial 19,[2, 5, 44],⟨areaIndex (2,4,8),true,(91427/250000)⟩⟩, ⟨.polynomial 0,[31, 44, 9],⟨areaIndex (5,6,8),false,(230719/500000)⟩⟩,
    ⟨.polynomial 1,[32, 43, 5],⟨areaIndex (5,7,9),false,(29621/62500)⟩⟩, ⟨.polynomial 11,[46, 4, 3],⟨areaIndex (5,7,9),true,(18241/50000)⟩⟩,
    ⟨.polynomial 20,[60, 3, 59, 13, 38],⟨areaIndex (2,7,8),true,(99949/1000000)⟩⟩, ⟨.polynomial 2,[48, 8, 47, 5, 2],⟨areaIndex (6,7,8),true,(100057/500000)⟩⟩,
    ⟨.polynomial 13,[61, 48, 1, 23, 39],⟨areaIndex (3,7,8),true,(117281/1000000)⟩⟩, ⟨.polynomial 16,[39, 37, 0, 48, 24],⟨areaIndex (7,8,9),false,(251179/1000000)⟩⟩,
    ⟨.polynomial 3,[50, 46, 49, 2, 6],⟨areaIndex (7,8,9),true,(180203/1000000)⟩⟩, ⟨.polynomial 18,[5, 47, 50, 9, 1],⟨areaIndex (5,6,9),true,(17767/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(17767/100000)⟩, ⟨areaIndex (7,8,9),true,(180203/1000000)⟩, ⟨areaIndex (7,8,9),false,(251179/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(117281/1000000)⟩, ⟨areaIndex (6,7,8),true,(100057/500000)⟩, ⟨areaIndex (2,7,8),true,(99949/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(18241/50000)⟩, ⟨areaIndex (5,7,9),false,(29621/62500)⟩, ⟨areaIndex (5,6,8),false,(230719/500000)⟩,
    ⟨areaIndex (2,4,8),true,(91427/250000)⟩, ⟨areaIndex (6,7,9),true,(115041/1000000)⟩, ⟨areaIndex (5,6,9),true,(156779/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[60, 55, 4, 39, 38, 37, 36],⟨areaIndex (6,7,9),true,(30553/250000)⟩⟩, ⟨.polynomial 10,[1, 52, 49],⟨areaIndex (5,6,8),true,(36367/100000)⟩⟩,
    ⟨.polynomial 0,[42, 55, 0],⟨areaIndex (6,7,8),false,(67897/250000)⟩⟩, ⟨.polynomial 1,[43, 54, 4],⟨areaIndex (5,7,9),false,(91011/200000)⟩⟩,
    ⟨.polynomial 11,[57, 4, 3],⟨areaIndex (5,7,9),true,(196441/500000)⟩⟩, ⟨.polynomial 11,[1, 58, 4],⟨areaIndex (5,6,9),false,(239843/1000000)⟩⟩,
    ⟨.polynomial 21,[59, 54, 4, 5, 3],⟨areaIndex (5,6,9),true,(97747/500000)⟩⟩, ⟨.polynomial 2,[60, 8, 59, 6, 3],⟨areaIndex (6,7,8),true,(55803/250000)⟩⟩,
    ⟨.polynomial 18,[3, 56, 59, 7, 2],⟨areaIndex (7,8,9),true,(199729/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[69, 64, 1, 48, 47, 46, 45],⟨areaIndex (6,7,9),true,(2008/15625)⟩⟩,
    ⟨.polynomial 10,[3, 61, 58],⟨areaIndex (5,6,8),true,(190747/500000)⟩⟩, ⟨.polynomial 0,[51, 64, 0],⟨areaIndex (6,7,8),false,(63441/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (6,7,8),false,(63441/250000)⟩, ⟨areaIndex (5,6,8),true,(190747/500000)⟩, ⟨areaIndex (6,7,9),true,(2008/15625)⟩,
    ⟨areaIndex (7,8,9),true,(199729/1000000)⟩, ⟨areaIndex (6,7,8),true,(55803/250000)⟩, ⟨areaIndex (5,6,9),true,(97747/500000)⟩,
    ⟨areaIndex (5,6,9),false,(239843/1000000)⟩, ⟨areaIndex (5,7,9),true,(196441/500000)⟩, ⟨areaIndex (5,7,9),false,(91011/200000)⟩,
    ⟨areaIndex (6,7,8),false,(67897/250000)⟩, ⟨areaIndex (5,6,8),true,(36367/100000)⟩, ⟨areaIndex (6,7,9),true,(30553/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 1,[52, 63, 3],⟨areaIndex (5,7,9),false,(435529/1000000)⟩⟩, ⟨.polynomial 11,[0, 66, 3],⟨areaIndex (5,6,9),false,(214017/1000000)⟩⟩,
    ⟨.polynomial 21,[67, 62, 3, 4, 2],⟨areaIndex (5,6,9),true,(2841/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(2841/12500)⟩, ⟨areaIndex (5,6,9),false,(214017/1000000)⟩, ⟨areaIndex (5,7,9),false,(435529/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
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
  have hb4 := replay_sound hs hx hrel hb3 areaSteps4_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (5,6,9)) (low := (2841/12500)) (high := (214017/1000000)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
