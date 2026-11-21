module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rpmmmppmm

/-! Scalar-area row `rpmmmppmm` of the six-contact IIRR proof. -/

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


namespace rpmmmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(279/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,1,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,1,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,1,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,1,6,7,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,1,7,8,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,2,1,6,7⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨8,2,3,1,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨8,2,1,7,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨9,2,3,7,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨9,3,1,7,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.quad (3,8,4,6) [9] false)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.fan (2,1,8) 9)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.fan (2,1,9) 7)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.fan (3,4,1) 6)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.fan (3,4,8) 9)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.fan (3,6,8) 9)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.fan (4,7,8) 9)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.fan (6,7,8) 9)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨2,4,1,6,7⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨3,4,1,7,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨3,1,6,7,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨1,3,4,7,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨7,2,3,4,1⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨7,2,3,4,6⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨7,2,3,1,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨8,2,3,1,7⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [9] false (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 37, 21],⟨areaIndex (2,1,6),false,(201089/250000)⟩⟩, ⟨.polynomial 1,[9, 30, 28],⟨areaIndex (4,1,7),false,(194851/250000)⟩⟩,
    ⟨.polynomial 2,[8, 29, 26],⟨areaIndex (1,7,8),false,(614137/1000000)⟩⟩, ⟨.polynomial 3,[9, 25, 18],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 4,[39, 36, 38, 37, 3],⟨areaIndex (2,7,8),true,(56249/500000)⟩⟩, ⟨.polynomial 5,[48, 31, 47, 45, 16],⟨areaIndex (2,3,1),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 6,[36, 28, 34, 32, 13],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 7,[34, 29, 33, 30, 3],⟨areaIndex (3,7,8),true,(14897/125000)⟩⟩,
    ⟨.polynomial 8,[46, 27, 44, 29, 6],⟨areaIndex (2,4,6),true,(46953/500000)⟩⟩, ⟨.polynomial 9,[3, 25, 43, 36, 15],⟨areaIndex (2,1,7),true,(3967/31250)⟩⟩,
    ⟨.polynomial 10,[19, 15, 50, 25, 36],⟨areaIndex (2,8,9),false,(198437/1000000)⟩⟩, ⟨.polynomial 11,[45, 23, 6, 26, 8],⟨areaIndex (2,8,9),true,(122129/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(122129/1000000)⟩, ⟨areaIndex (2,8,9),false,(198437/1000000)⟩, ⟨areaIndex (2,1,7),true,(3967/31250)⟩,
    ⟨areaIndex (2,4,6),true,(46953/500000)⟩, ⟨areaIndex (3,7,8),true,(14897/125000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩,
    ⟨areaIndex (2,3,1),true,(132727/1000000)⟩, ⟨areaIndex (2,7,8),true,(56249/500000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(614137/1000000)⟩, ⟨areaIndex (4,1,7),false,(194851/250000)⟩, ⟨areaIndex (2,1,6),false,(201089/250000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[38, 24, 4, 27, 9],⟨areaIndex (3,8,9),true,(6157/50000)⟩⟩, ⟨.polynomial 12,[39, 25, 5, 28, 18],⟨areaIndex (1,7,8),true,(97581/200000)⟩⟩,
    ⟨.polynomial 13,[53, 26, 45, 1, 3],⟨areaIndex (3,7,9),true,(6331/62500)⟩⟩, ⟨.polynomial 14,[43, 28, 2, 33, 19],⟨areaIndex (3,6,9),true,(32421/250000)⟩⟩,
    ⟨.polynomial 15,[44, 28, 1, 33, 21],⟨areaIndex (4,7,9),true,(116577/1000000)⟩⟩, ⟨.polynomial 16,[10, 29, 2, 32, 22],⟨areaIndex (1,7,9),true,(8997/31250)⟩⟩,
    ⟨.polynomial 17,[25],⟨areaIndex (3,4,6),true,(27/250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[60, 55, 14, 22, 21, 20, 19],⟨areaIndex (2,7,9),true,(98317/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[45, 39, 34, 23, 22, 21, 20],⟨areaIndex (6,7,9),true,(143727/1000000)⟩⟩, ⟨.polynomial 0,[31, 12, 42],⟨areaIndex (2,1,6),false,(16069/20000)⟩⟩,
    ⟨.polynomial 18,[31, 10, 37],⟨areaIndex (2,1,9),false,(729157/1000000)⟩⟩, ⟨.polynomial 19,[0, 3, 5],⟨areaIndex (2,1,7),false,(42867/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,1,7),false,(42867/125000)⟩, ⟨areaIndex (2,1,9),false,(729157/1000000)⟩, ⟨areaIndex (2,1,6),false,(16069/20000)⟩,
    ⟨areaIndex (6,7,9),true,(143727/1000000)⟩, ⟨areaIndex (2,7,9),true,(98317/1000000)⟩, ⟨areaIndex (3,4,6),true,(27/250)⟩,
    ⟨areaIndex (1,7,9),true,(8997/31250)⟩, ⟨areaIndex (4,7,9),true,(116577/1000000)⟩, ⟨areaIndex (3,6,9),true,(32421/250000)⟩,
    ⟨areaIndex (3,7,9),true,(6331/62500)⟩, ⟨areaIndex (1,7,8),true,(97581/200000)⟩, ⟨areaIndex (3,8,9),true,(6157/50000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 20,[32, 5, 45],⟨areaIndex (3,1,6),false,(191101/250000)⟩⟩, ⟨.polynomial 21,[53, 12, 42],⟨areaIndex (3,4,8),true,(15457/50000)⟩⟩,
    ⟨.polynomial 2,[53, 18, 12],⟨areaIndex (3,1,8),true,(700081/1000000)⟩⟩, ⟨.polynomial 2,[33, 54, 13],⟨areaIndex (3,7,8),false,(6851/31250)⟩⟩,
    ⟨.polynomial 3,[34, 15, 43],⟨areaIndex (3,1,9),false,(583997/1000000)⟩⟩, ⟨.polynomial 22,[13, 16, 42],⟨areaIndex (3,6,8),true,(10807/31250)⟩⟩,
    ⟨.polynomial 23,[13, 47, 42],⟨areaIndex (4,7,8),true,(302577/1000000)⟩⟩, ⟨.polynomial 24,[10, 44, 43],⟨areaIndex (6,7,8),true,(329727/1000000)⟩⟩,
    ⟨.polynomial 25,[70, 65, 23, 22, 10],⟨areaIndex (2,4,7),true,(1487/15625)⟩⟩, ⟨.polynomial 26,[41, 5, 7, 60, 6],⟨areaIndex (3,4,7),false,(65313/250000)⟩⟩,
    ⟨.polynomial 27,[9, 6, 61, 4, 7],⟨areaIndex (3,6,7),false,(48359/250000)⟩⟩, ⟨.polynomial 7,[62, 22, 8, 20, 6],⟨areaIndex (3,7,8),true,(1763/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1763/12500)⟩, ⟨areaIndex (3,6,7),false,(48359/250000)⟩, ⟨areaIndex (3,4,7),false,(65313/250000)⟩,
    ⟨areaIndex (2,4,7),true,(1487/15625)⟩, ⟨areaIndex (6,7,8),true,(329727/1000000)⟩, ⟨areaIndex (4,7,8),true,(302577/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(10807/31250)⟩, ⟨areaIndex (3,1,9),false,(583997/1000000)⟩, ⟨areaIndex (3,7,8),false,(6851/31250)⟩,
    ⟨areaIndex (3,1,8),true,(700081/1000000)⟩, ⟨areaIndex (3,4,8),true,(15457/50000)⟩, ⟨areaIndex (3,1,6),false,(191101/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 28,[66, 22, 63, 56, 42],⟨areaIndex (4,1,7),true,(455613/1000000)⟩⟩, ⟨.polynomial 29,[78, 0, 4, 64, 13],⟨areaIndex (3,4,7),true,(37341/250000)⟩⟩,
    ⟨.polynomial 30,[79, 57, 71, 0, 3],⟨areaIndex (2,4,7),true,(116523/1000000)⟩⟩, ⟨.polynomial 31,[80, 8, 0, 3, 5],⟨areaIndex (2,7,8),true,(170617/1000000)⟩⟩,
    ⟨.polynomial 32,[81, 26, 0, 67, 16],⟨areaIndex (3,7,8),true,(178583/1000000)⟩⟩, ⟨.polynomial 33,[82, 9, 74, 0, 6],⟨areaIndex (2,7,8),true,(7637/31250)⟩⟩,
    ⟨.polynomial 34,[82, 28, 0, 15, 14],⟨areaIndex (2,1,8),true,(987373/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(987373/1000000)⟩, ⟨areaIndex (2,7,8),true,(7637/31250)⟩, ⟨areaIndex (3,7,8),true,(178583/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(170617/1000000)⟩, ⟨areaIndex (2,4,7),true,(116523/1000000)⟩, ⟨areaIndex (3,4,7),true,(37341/250000)⟩,
    ⟨areaIndex (4,1,7),true,(455613/1000000)⟩] ++ state2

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
  exact false_of_endpoints (l := 0) (u := 52)
    (index := areaIndex (2,1,8)) (low := (987373/1000000)) (high := (1482528013/1570000000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpmmmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
