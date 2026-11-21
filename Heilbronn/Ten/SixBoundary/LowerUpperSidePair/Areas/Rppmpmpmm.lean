module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmpmm

/-! Scalar-area row `rppmpmpmm` of the six-contact BIRR proof. -/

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

namespace rppmpmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩,
    ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.affine (0,4,5,6))

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.affine (0,5,6,7))

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.affine (0,5,7,8))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (4,5,6,7))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.affine (4,5,8,9))

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.affine (4,7,8,9))

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.affine (0,4,5,7))

def clause25 : Clause := [(rel25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[8, 34, 31],⟨areaIndex (4,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[8, 31, 14],⟨areaIndex (0,7,8),false,(223233/500000)⟩⟩,
    ⟨.polynomial 2,[8, 28, 14],⟨areaIndex (0,5,7),false,(538543/1000000)⟩⟩, ⟨.polynomial 2,[9, 33, 15],⟨areaIndex (0,7,9),false,(352543/1000000)⟩⟩,
    ⟨.polynomial 3,[6, 26, 18],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 4,[44, 34, 43, 42, 14],⟨areaIndex (0,2,8),true,(3713/31250)⟩⟩,
    ⟨.polynomial 5,[45, 34, 44, 42, 15],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩, ⟨.polynomial 6,[42, 34, 40, 38, 4],⟨areaIndex (0,4,6),true,(27181/200000)⟩⟩,
    ⟨.polynomial 7,[16, 4, 40, 38, 36],⟨areaIndex (0,4,7),false,(347157/1000000)⟩⟩, ⟨.polynomial 8,[44, 25, 1, 27, 8],⟨areaIndex (0,4,7),true,(135169/1000000)⟩⟩,
    ⟨.polynomial 9,[45, 23, 40, 27, 17],⟨areaIndex (4,5,7),true,(173963/1000000)⟩⟩, ⟨.polynomial 10,[41, 27, 38, 0, 2],⟨areaIndex (5,6,7),true,(1896/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(1896/15625)⟩, ⟨areaIndex (4,5,7),true,(173963/1000000)⟩, ⟨areaIndex (0,4,7),true,(135169/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(347157/1000000)⟩, ⟨areaIndex (0,4,6),true,(27181/200000)⟩, ⟨areaIndex (0,2,9),true,(3713/31250)⟩,
    ⟨areaIndex (0,2,8),true,(3713/31250)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (0,7,9),false,(352543/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(538543/1000000)⟩, ⟨areaIndex (0,7,8),false,(223233/500000)⟩, ⟨areaIndex (4,5,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[2, 25, 42, 27, 10],⟨areaIndex (4,5,7),true,(40501/200000)⟩⟩, ⟨.polynomial 12,[7, 34, 42, 38, 17],⟨areaIndex (0,3,8),true,(54497/500000)⟩⟩,
    ⟨.polynomial 13,[0, 31, 43, 37, 15],⟨areaIndex (0,4,8),true,(380667/1000000)⟩⟩, ⟨.polynomial 14,[0, 26, 44, 29, 15],⟨areaIndex (0,8,9),true,(75929/500000)⟩⟩,
    ⟨.polynomial 15,[9, 36, 44, 40, 19],⟨areaIndex (0,3,9),true,(61707/500000)⟩⟩, ⟨.polynomial 16,[0, 31, 1, 39, 12],⟨areaIndex (0,4,9),true,(175031/1000000)⟩⟩,
    ⟨.polynomial 17,[0, 29, 46, 32, 23],⟨areaIndex (4,5,9),true,(64767/250000)⟩⟩, ⟨.polynomial 18,[41, 29, 38, 33, 14],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 19,[28, 12, 51],⟨areaIndex (4,5,6),false,(132023/250000)⟩⟩, ⟨.polynomial 20,[52, 48, 9],⟨areaIndex (0,5,7),true,(19209/62500)⟩⟩,
    ⟨.polynomial 21,[0, 29, 35],⟨areaIndex (0,7,8),false,(209061/500000)⟩⟩, ⟨.polynomial 22,[10, 39, 11],⟨areaIndex (4,5,6),true,(416849/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(416849/1000000)⟩, ⟨areaIndex (0,7,8),false,(209061/500000)⟩, ⟨areaIndex (0,5,7),true,(19209/62500)⟩,
    ⟨areaIndex (4,5,6),false,(132023/250000)⟩, ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,5,9),true,(64767/250000)⟩,
    ⟨areaIndex (0,4,9),true,(175031/1000000)⟩, ⟨areaIndex (0,3,9),true,(61707/500000)⟩, ⟨areaIndex (0,8,9),true,(75929/500000)⟩,
    ⟨areaIndex (0,4,8),true,(380667/1000000)⟩, ⟨areaIndex (0,3,8),true,(54497/500000)⟩, ⟨areaIndex (4,5,7),true,(40501/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[3, 11, 40],⟨areaIndex (5,6,7),false,(232587/1000000)⟩⟩, ⟨.polynomial 23,[6, 39, 36],⟨areaIndex (4,5,8),true,(111267/250000)⟩⟩,
    ⟨.polynomial 24,[6, 40, 36],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 0,[35, 58, 3],⟨areaIndex (0,4,6),false,(61787/250000)⟩⟩,
    ⟨.polynomial 6,[63, 55, 18, 59, 0],⟨areaIndex (0,5,7),true,(31201/100000)⟩⟩, ⟨.polynomial 9,[64, 42, 0, 3, 36],⟨areaIndex (4,5,7),true,(248523/1000000)⟩⟩,
    ⟨.polynomial 10,[1, 46, 57, 0, 5],⟨areaIndex (0,4,7),true,(224129/1000000)⟩⟩, ⟨.polynomial 11,[0, 44, 2, 4, 8],⟨areaIndex (4,5,7),true,(276901/1000000)⟩⟩,
    ⟨.polynomial 25,[1, 3, 0],⟨areaIndex (0,4,5),true,(10163/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(10163/12500)⟩, ⟨areaIndex (4,5,7),true,(276901/1000000)⟩, ⟨areaIndex (0,4,7),true,(224129/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(248523/1000000)⟩, ⟨areaIndex (0,5,7),true,(31201/100000)⟩, ⟨areaIndex (0,4,6),false,(61787/250000)⟩,
    ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,5,8),true,(111267/250000)⟩, ⟨areaIndex (5,6,7),false,(232587/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  have hb2 := replay_sound hs hx hrel hb1 areaSteps2_checked
  exact false_of_endpoints (l := 0) (u := 41)
    (index := areaIndex (0,4,5)) (low := (10163/12500)) (high := (34759349289/45917449000)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpmpmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
