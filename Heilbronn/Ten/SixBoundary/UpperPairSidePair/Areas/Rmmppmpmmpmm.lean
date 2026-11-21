module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmpmmpmm

/-! Scalar-area row `rmmppmpmmpmm` of the six-contact IIRR proof. -/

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


namespace rmmppmpmmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,8,9),false,(30693425739761/88474210000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,8,9) false ((30693425739761/88474210000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC033 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,5,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨5,0,2,4,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.quad (2,8,4,5) [6, 7, 9] true)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.fan (0,2,8) 9)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.fan (2,3,5) 7)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (2,5,8) 9)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.fan (2,7,8) 9)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨2,3,5,7,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7, 9] true (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 34, 17],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[7, 25, 23],⟨areaIndex (5,7,8),false,(5243/10000)⟩⟩,
    ⟨.polynomial 2,[43, 37, 42, 40, 13],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 3,[0, 35, 43, 39, 12],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 4,[0, 37, 43, 40, 12],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩, ⟨.polynomial 5,[41, 35, 39, 36, 4],⟨areaIndex (0,4,7),true,(128181/1000000)⟩⟩,
    ⟨.polynomial 6,[46, 29, 45, 31, 11],⟨areaIndex (0,2,5),true,(23957/250000)⟩⟩, ⟨.polynomial 7,[2, 23, 1, 33, 17],⟨areaIndex (2,4,7),true,(104349/500000)⟩⟩,
    ⟨.polynomial 8,[1, 26, 40, 34, 18],⟨areaIndex (2,5,1),true,(97033/1000000)⟩⟩, ⟨.polynomial 9,[2, 24, 45, 32, 16],⟨areaIndex (0,5,8),true,(547303/1000000)⟩⟩,
    ⟨.polynomial 10,[34, 29, 32, 30, 8],⟨areaIndex (2,3,7),true,(98977/1000000)⟩⟩, ⟨.polynomial 11,[1, 32, 40, 34, 15],⟨areaIndex (0,2,8),true,(8319/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(8319/25000)⟩, ⟨areaIndex (2,3,7),true,(98977/1000000)⟩, ⟨areaIndex (0,5,8),true,(547303/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(97033/1000000)⟩, ⟨areaIndex (2,4,7),true,(104349/500000)⟩, ⟨areaIndex (0,2,5),true,(23957/250000)⟩,
    ⟨areaIndex (0,4,7),true,(128181/1000000)⟩, ⟨areaIndex (0,2,4),true,(123703/500000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (5,7,8),false,(5243/10000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[2, 33, 41, 35, 24],⟨areaIndex (5,8,9),true,(97941/500000)⟩⟩, ⟨.polynomial 12,[19],⟨areaIndex (4,5,8),true,(62839/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[55, 9, 2, 17, 16, 15, 14],⟨areaIndex (0,2,9),true,(200499/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[52, 51, 5, 18, 17, 16, 15],⟨areaIndex (0,5,9),true,(93071/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[44, 42, 39, 19, 18, 17, 16],⟨areaIndex (2,5,9),true,(505363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[6, 9, 39, 20, 19, 18, 17],⟨areaIndex (2,7,9),true,(88999/500000)⟩⟩,
    ⟨.polynomial 13,[3, 47, 39],⟨areaIndex (0,2,8),true,(386499/1000000)⟩⟩, ⟨.polynomial 14,[8, 43, 39],⟨areaIndex (2,3,5),true,(284977/1000000)⟩⟩,
    ⟨.polynomial 15,[3, 41, 7],⟨areaIndex (2,5,8),true,(158849/200000)⟩⟩, ⟨.polynomial 15,[27, 4, 42],⟨areaIndex (5,8,9),false,(297937/1000000)⟩⟩,
    ⟨.polynomial 16,[4, 43, 35],⟨areaIndex (2,7,8),true,(181999/500000)⟩⟩, ⟨.polynomial 6,[63, 2, 4, 14, 28],⟨areaIndex (0,2,5),true,(58969/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(58969/500000)⟩, ⟨areaIndex (2,7,8),true,(181999/500000)⟩, ⟨areaIndex (5,8,9),false,(297937/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(158849/200000)⟩, ⟨areaIndex (2,3,5),true,(284977/1000000)⟩, ⟨areaIndex (0,2,8),true,(386499/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(88999/500000)⟩, ⟨areaIndex (2,5,9),true,(505363/1000000)⟩, ⟨areaIndex (0,5,9),true,(93071/200000)⟩,
    ⟨areaIndex (0,2,9),true,(200499/1000000)⟩, ⟨areaIndex (4,5,8),true,(62839/500000)⟩, ⟨areaIndex (5,8,9),true,(97941/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 17,[4, 1, 51, 48, 30],⟨areaIndex (2,3,7),true,(62691/500000)⟩⟩, ⟨.polynomial 9,[1, 11, 61, 4, 32],⟨areaIndex (0,5,8),true,(157879/250000)⟩⟩,
    ⟨.polynomial 18,[2, 40, 58, 5, 34],⟨areaIndex (2,5,1),true,(3239/31250)⟩⟩, ⟨.polynomial 11,[1, 48, 56, 6, 39],⟨areaIndex (5,8,9),true,(224991/1000000)⟩⟩,
    ⟨.polynomial 19,[12, 49, 57, 11, 6],⟨areaIndex (0,2,9),true,(151503/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[9, 55, 8, 32, 31, 30, 29],⟨areaIndex (2,5,9),true,(26771/50000)⟩⟩,
    ⟨.polynomial 13,[1, 59, 51],⟨areaIndex (0,2,8),true,(244503/500000)⟩⟩, ⟨.polynomial 14,[6, 55, 51],⟨areaIndex (2,3,5),true,(155691/500000)⟩⟩,
    ⟨.polynomial 15,[2, 53, 4],⟨areaIndex (2,5,8),true,(853411/1000000)⟩⟩, ⟨.polynomial 6,[73, 0, 2, 6, 38],⟨areaIndex (0,2,5),true,(5509/40000)⟩⟩,
    ⟨.polynomial 9,[0, 20, 70, 1, 41],⟨areaIndex (0,5,8),true,(340051/500000)⟩⟩, ⟨.polynomial 9,[1, 21, 71, 2, 43],⟨areaIndex (2,4,5),true,(744779/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(744779/1000000)⟩, ⟨areaIndex (0,5,8),true,(340051/500000)⟩, ⟨areaIndex (0,2,5),true,(5509/40000)⟩,
    ⟨areaIndex (2,5,8),true,(853411/1000000)⟩, ⟨areaIndex (2,3,5),true,(155691/500000)⟩, ⟨areaIndex (0,2,8),true,(244503/500000)⟩,
    ⟨areaIndex (2,5,9),true,(26771/50000)⟩, ⟨areaIndex (0,2,9),true,(151503/500000)⟩, ⟨areaIndex (5,8,9),true,(224991/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(3239/31250)⟩, ⟨areaIndex (0,5,8),true,(157879/250000)⟩, ⟨areaIndex (2,3,7),true,(62691/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 11,[1, 57, 65, 3, 48],⟨areaIndex (5,8,9),true,(120997/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[5, 1, 4, 40, 39, 38, 37],⟨areaIndex (2,5,9),true,(577407/1000000)⟩⟩,
    ⟨.polynomial 15,[0, 59, 1],⟨areaIndex (2,5,8),true,(912401/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(912401/1000000)⟩, ⟨areaIndex (2,5,9),true,(577407/1000000)⟩, ⟨areaIndex (5,8,9),true,(120997/500000)⟩] ++ state2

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
  exact false_of_endpoints (l := 0) (u := 45)
    (index := areaIndex (2,5,8)) (low := (912401/1000000)) (high := (8963/10000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmpmmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
