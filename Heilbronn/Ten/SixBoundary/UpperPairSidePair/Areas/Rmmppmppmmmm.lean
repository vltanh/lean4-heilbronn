module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmppmmmm

/-! Scalar-area row `rmmppmppmmmm` of the six-contact IIRR proof. -/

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


namespace rmmppmppmmmm

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,5,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,3,5⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.fan (4,5,7) 6)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (0,5,6) 7)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.fan (3,4,5) 7)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨3,0,2,4,5⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨0,2,3,4,5⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (0,4,1) 6)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.fan (2,4,5) 7)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[4, 27, 12],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[5, 25, 12],⟨areaIndex (0,4,7),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 1,[6, 28, 26],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 2,[3, 17, 10],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩,
    ⟨.polynomial 3,[36, 32, 35, 34, 9],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 4,[0, 30, 36, 34, 8],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 5,[35, 29, 33, 30, 5],⟨areaIndex (0,4,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 6,[39, 26, 1, 29, 13],⟨areaIndex (2,3,5),true,(108731/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 24, 28, 26, 4],⟨areaIndex (2,3,4),true,(65931/500000)⟩⟩, ⟨.polynomial 8,[4, 27, 38, 0, 11],⟨areaIndex (0,3,4),true,(214503/1000000)⟩⟩,
    ⟨.polynomial 9,[39, 19, 3, 22, 7],⟨areaIndex (0,4,6),true,(133911/1000000)⟩⟩, ⟨.polynomial 10,[5, 29, 40, 3, 13],⟨areaIndex (0,3,5),true,(7901/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7901/50000)⟩, ⟨areaIndex (0,4,6),true,(133911/1000000)⟩, ⟨areaIndex (0,3,4),true,(214503/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(65931/500000)⟩, ⟨areaIndex (2,3,5),true,(108731/1000000)⟩, ⟨areaIndex (0,4,7),true,(128181/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩,
    ⟨areaIndex (4,5,7),false,(570997/1000000)⟩, ⟨areaIndex (0,4,7),false,(384997/1000000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[0, 23, 41, 27, 13],⟨areaIndex (0,5,7),true,(31167/250000)⟩⟩, ⟨.polynomial 12,[0, 22, 36, 24, 11],⟨areaIndex (5,6,7),true,(9751/100000)⟩⟩,
    ⟨.polynomial 0,[18, 3, 26],⟨areaIndex (0,5,6),false,(265043/500000)⟩⟩, ⟨.polynomial 1,[19, 2, 26],⟨areaIndex (0,4,7),false,(353329/1000000)⟩⟩,
    ⟨.polynomial 1,[20, 9, 3],⟨areaIndex (4,5,7),false,(126037/250000)⟩⟩, ⟨.polynomial 13,[29, 26, 3],⟨areaIndex (4,5,7),true,(28351/100000)⟩⟩,
    ⟨.polynomial 3,[50, 46, 49, 8, 23],⟨areaIndex (0,2,4),true,(83791/500000)⟩⟩, ⟨.polynomial 4,[0, 44, 50, 48, 22],⟨areaIndex (0,2,5),true,(97899/1000000)⟩⟩,
    ⟨.polynomial 5,[49, 43, 9, 7, 5],⟨areaIndex (0,4,7),true,(153251/1000000)⟩⟩, ⟨.polynomial 6,[53, 40, 1, 12, 27],⟨areaIndex (2,3,5),true,(114717/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 38, 42, 40, 18],⟨areaIndex (2,3,4),true,(26569/200000)⟩⟩, ⟨.polynomial 8,[4, 41, 52, 0, 25],⟨areaIndex (0,3,4),true,(116309/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(116309/500000)⟩, ⟨areaIndex (2,3,4),true,(26569/200000)⟩, ⟨areaIndex (2,3,5),true,(114717/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(153251/1000000)⟩, ⟨areaIndex (0,2,5),true,(97899/1000000)⟩, ⟨areaIndex (0,2,4),true,(83791/500000)⟩,
    ⟨areaIndex (4,5,7),true,(28351/100000)⟩, ⟨areaIndex (4,5,7),false,(126037/250000)⟩, ⟨areaIndex (0,4,7),false,(353329/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(265043/500000)⟩, ⟨areaIndex (5,6,7),true,(9751/100000)⟩, ⟨areaIndex (0,5,7),true,(31167/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 14,[53, 34, 13, 37, 27],⟨areaIndex (4,5,6),true,(94073/1000000)⟩⟩, ⟨.polynomial 9,[54, 34, 4, 0, 8],⟨areaIndex (0,4,6),true,(78309/500000)⟩⟩,
    ⟨.polynomial 10,[6, 44, 55, 4, 28],⟨areaIndex (0,3,5),true,(164627/1000000)⟩⟩, ⟨.polynomial 11,[0, 9, 56, 42, 28],⟨areaIndex (0,5,7),true,(31909/250000)⟩⟩,
    ⟨.polynomial 12,[0, 37, 51, 10, 12],⟨areaIndex (5,6,7),true,(54109/500000)⟩⟩, ⟨.polynomial 0,[33, 3, 4],⟨areaIndex (0,5,6),false,(253153/500000)⟩⟩,
    ⟨.polynomial 1,[34, 2, 12],⟨areaIndex (0,4,7),false,(345851/1000000)⟩⟩, ⟨.polynomial 1,[35, 10, 3],⟨areaIndex (4,5,7),false,(47611/100000)⟩⟩,
    ⟨.polynomial 15,[4, 55, 3],⟨areaIndex (0,5,6),true,(164427/500000)⟩⟩, ⟨.polynomial 13,[8, 42, 4],⟨areaIndex (4,5,7),true,(295291/1000000)⟩⟩,
    ⟨.polynomial 3,[66, 62, 65, 10, 39],⟨areaIndex (0,2,4),true,(170923/1000000)⟩⟩, ⟨.polynomial 4,[0, 60, 66, 64, 38],⟨areaIndex (0,2,5),true,(49139/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(49139/500000)⟩, ⟨areaIndex (0,2,4),true,(170923/1000000)⟩, ⟨areaIndex (4,5,7),true,(295291/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(164427/500000)⟩, ⟨areaIndex (4,5,7),false,(47611/100000)⟩, ⟨areaIndex (0,4,7),false,(345851/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(253153/500000)⟩, ⟨areaIndex (5,6,7),true,(54109/500000)⟩, ⟨areaIndex (0,5,7),true,(31909/250000)⟩,
    ⟨areaIndex (0,3,5),true,(164627/1000000)⟩, ⟨areaIndex (0,4,6),true,(78309/500000)⟩, ⟨areaIndex (4,5,6),true,(94073/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 5,[65, 59, 10, 8, 6],⟨areaIndex (0,4,7),true,(83479/500000)⟩⟩, ⟨.polynomial 6,[69, 56, 1, 14, 43],⟨areaIndex (2,3,5),true,(57467/500000)⟩⟩,
    ⟨.polynomial 7,[0, 54, 58, 56, 34],⟨areaIndex (2,3,4),true,(132881/1000000)⟩⟩, ⟨.polynomial 8,[4, 57, 68, 0, 41],⟨areaIndex (0,3,4),true,(235233/1000000)⟩⟩,
    ⟨.polynomial 14,[69, 50, 14, 53, 43],⟨areaIndex (4,5,6),true,(96653/1000000)⟩⟩, ⟨.polynomial 9,[70, 50, 4, 0, 9],⟨areaIndex (0,4,6),true,(84727/500000)⟩⟩,
    ⟨.polynomial 10,[6, 60, 71, 4, 44],⟨areaIndex (0,3,5),true,(5159/31250)⟩⟩, ⟨.polynomial 11,[0, 9, 72, 58, 44],⟨areaIndex (0,5,7),true,(65009/500000)⟩⟩,
    ⟨.polynomial 12,[0, 53, 67, 10, 13],⟨areaIndex (5,6,7),true,(57183/500000)⟩⟩, ⟨.polynomial 0,[49, 12, 4],⟨areaIndex (0,4,6),false,(33149/100000)⟩⟩,
    ⟨.polynomial 0,[50, 4, 5],⟨areaIndex (0,5,6),false,(49089/100000)⟩⟩, ⟨.polynomial 1,[51, 10, 3],⟨areaIndex (4,5,7),false,(460021/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(460021/1000000)⟩, ⟨areaIndex (0,5,6),false,(49089/100000)⟩, ⟨areaIndex (0,4,6),false,(33149/100000)⟩,
    ⟨areaIndex (5,6,7),true,(57183/500000)⟩, ⟨areaIndex (0,5,7),true,(65009/500000)⟩, ⟨areaIndex (0,3,5),true,(5159/31250)⟩,
    ⟨areaIndex (0,4,6),true,(84727/500000)⟩, ⟨areaIndex (4,5,6),true,(96653/1000000)⟩, ⟨areaIndex (0,3,4),true,(235233/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(132881/1000000)⟩, ⟨areaIndex (2,3,5),true,(57467/500000)⟩, ⟨areaIndex (0,4,7),true,(83479/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 15,[4, 71, 3],⟨areaIndex (0,5,6),true,(42173/125000)⟩⟩, ⟨.polynomial 13,[8, 58, 4],⟨areaIndex (4,5,7),true,(304019/1000000)⟩⟩,
    ⟨.polynomial 3,[82, 78, 81, 10, 55],⟨areaIndex (0,2,4),true,(85703/500000)⟩⟩, ⟨.polynomial 4,[0, 76, 82, 80, 54],⟨areaIndex (0,2,5),true,(98333/1000000)⟩⟩,
    ⟨.polynomial 5,[81, 75, 10, 8, 5],⟨areaIndex (0,4,7),true,(176361/1000000)⟩⟩, ⟨.polynomial 6,[85, 72, 1, 14, 59],⟨areaIndex (2,3,5),true,(2299/20000)⟩⟩,
    ⟨.polynomial 7,[0, 70, 74, 72, 50],⟨areaIndex (2,3,4),true,(132883/1000000)⟩⟩, ⟨.polynomial 8,[4, 73, 84, 0, 57],⟨areaIndex (0,3,4),true,(235609/1000000)⟩⟩,
    ⟨.polynomial 14,[85, 66, 14, 69, 59],⟨areaIndex (4,5,6),true,(98111/1000000)⟩⟩, ⟨.polynomial 9,[86, 66, 4, 0, 9],⟨areaIndex (0,4,6),true,(35583/200000)⟩⟩,
    ⟨.polynomial 10,[6, 76, 87, 4, 60],⟨areaIndex (0,3,5),true,(165143/1000000)⟩⟩, ⟨.polynomial 11,[0, 9, 88, 74, 60],⟨areaIndex (0,5,7),true,(13169/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(13169/100000)⟩, ⟨areaIndex (0,3,5),true,(165143/1000000)⟩, ⟨areaIndex (0,4,6),true,(35583/200000)⟩,
    ⟨areaIndex (4,5,6),true,(98111/1000000)⟩, ⟨areaIndex (0,3,4),true,(235609/1000000)⟩, ⟨areaIndex (2,3,4),true,(132883/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(2299/20000)⟩, ⟨areaIndex (0,4,7),true,(176361/1000000)⟩, ⟨areaIndex (0,2,5),true,(98333/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(85703/500000)⟩, ⟨areaIndex (4,5,7),true,(304019/1000000)⟩, ⟨areaIndex (0,5,6),true,(42173/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 16,[11, 69, 83, 3, 14],⟨areaIndex (5,6,7),true,(61089/500000)⟩⟩, ⟨.polynomial 0,[65, 3, 4],⟨areaIndex (0,5,6),false,(480971/1000000)⟩⟩,
    ⟨.polynomial 1,[66, 2, 12],⟨areaIndex (0,4,7),false,(40161/125000)⟩⟩, ⟨.polynomial 1,[67, 10, 3],⟨areaIndex (4,5,7),false,(224473/500000)⟩⟩,
    ⟨.polynomial 17,[65, 79, 14],⟨areaIndex (3,4,7),false,(47433/100000)⟩⟩, ⟨.polynomial 13,[8, 74, 4],⟨areaIndex (4,5,7),true,(313289/1000000)⟩⟩,
    ⟨.polynomial 3,[98, 94, 97, 10, 71],⟨areaIndex (0,2,4),true,(6859/40000)⟩⟩, ⟨.polynomial 4,[0, 92, 98, 96, 70],⟨areaIndex (0,2,5),true,(98341/1000000)⟩⟩,
    ⟨.polynomial 5,[97, 91, 10, 8, 6],⟨areaIndex (0,4,7),true,(22863/125000)⟩⟩, ⟨.polynomial 6,[101, 88, 1, 14, 75],⟨areaIndex (2,3,5),true,(14369/125000)⟩⟩,
    ⟨.polynomial 8,[3, 88, 99, 15, 72],⟨areaIndex (0,3,4),true,(117831/500000)⟩⟩, ⟨.polynomial 18,[75, 6, 2, 89, 5],⟨areaIndex (0,3,4),false,(185237/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(185237/250000)⟩, ⟨areaIndex (0,3,4),true,(117831/500000)⟩, ⟨areaIndex (2,3,5),true,(14369/125000)⟩,
    ⟨areaIndex (0,4,7),true,(22863/125000)⟩, ⟨areaIndex (0,2,5),true,(98341/1000000)⟩, ⟨areaIndex (0,2,4),true,(6859/40000)⟩,
    ⟨areaIndex (4,5,7),true,(313289/1000000)⟩, ⟨areaIndex (3,4,7),false,(47433/100000)⟩, ⟨areaIndex (4,5,7),false,(224473/500000)⟩,
    ⟨areaIndex (0,4,7),false,(40161/125000)⟩, ⟨areaIndex (0,5,6),false,(480971/1000000)⟩, ⟨areaIndex (5,6,7),true,(61089/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 14,[101, 82, 14, 85, 75],⟨areaIndex (4,5,6),true,(99073/1000000)⟩⟩, ⟨.polynomial 9,[102, 82, 4, 0, 9],⟨areaIndex (0,4,6),true,(92063/500000)⟩⟩,
    ⟨.polynomial 10,[6, 92, 103, 4, 76],⟨areaIndex (0,3,5),true,(165151/1000000)⟩⟩, ⟨.polynomial 11,[0, 9, 104, 90, 76],⟨areaIndex (0,5,7),true,(2669/20000)⟩⟩,
    ⟨.polynomial 12,[0, 85, 99, 10, 13],⟨areaIndex (5,6,7),true,(129313/1000000)⟩⟩, ⟨.polynomial 0,[81, 3, 4],⟨areaIndex (0,5,6),false,(236899/500000)⟩⟩,
    ⟨.polynomial 1,[82, 2, 12],⟨areaIndex (0,4,7),false,(155129/500000)⟩⟩, ⟨.polynomial 1,[83, 10, 3],⟨areaIndex (4,5,7),false,(440643/1000000)⟩⟩,
    ⟨.polynomial 15,[2, 103, 3],⟨areaIndex (0,5,7),false,(50297/200000)⟩⟩, ⟨.polynomial 17,[82, 96, 15],⟨areaIndex (3,4,7),false,(23253/50000)⟩⟩,
    ⟨.polynomial 13,[9, 91, 5],⟨areaIndex (4,5,7),true,(160693/500000)⟩⟩, ⟨.polynomial 3,[115, 111, 114, 12, 88],⟨areaIndex (0,2,4),true,(34297/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(34297/200000)⟩, ⟨areaIndex (4,5,7),true,(160693/500000)⟩, ⟨areaIndex (3,4,7),false,(23253/50000)⟩,
    ⟨areaIndex (0,5,7),false,(50297/200000)⟩, ⟨areaIndex (4,5,7),false,(440643/1000000)⟩, ⟨areaIndex (0,4,7),false,(155129/500000)⟩,
    ⟨areaIndex (0,5,6),false,(236899/500000)⟩, ⟨areaIndex (5,6,7),true,(129313/1000000)⟩, ⟨areaIndex (0,5,7),true,(2669/20000)⟩,
    ⟨areaIndex (0,3,5),true,(165151/1000000)⟩, ⟨areaIndex (0,4,6),true,(92063/500000)⟩, ⟨areaIndex (4,5,6),true,(99073/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 4,[0, 109, 115, 113, 87],⟨areaIndex (0,2,5),true,(49171/500000)⟩⟩, ⟨.polynomial 5,[114, 108, 11, 9, 7],⟨areaIndex (0,4,7),true,(188083/1000000)⟩⟩,
    ⟨.polynomial 19,[118, 104, 11, 31, 14],⟨areaIndex (2,3,5),true,(4669/40000)⟩⟩, ⟨.polynomial 7,[0, 103, 107, 105, 83],⟨areaIndex (2,3,4),true,(5327/40000)⟩⟩,
    ⟨.polynomial 8,[4, 106, 117, 0, 90],⟨areaIndex (0,3,4),true,(29487/125000)⟩⟩, ⟨.polynomial 18,[93, 7, 3, 107, 6],⟨areaIndex (0,3,4),false,(689263/1000000)⟩⟩,
    ⟨.polynomial 14,[119, 100, 16, 103, 93],⟨areaIndex (4,5,6),true,(99779/1000000)⟩⟩, ⟨.polynomial 9,[120, 100, 5, 0, 11],⟨areaIndex (0,4,6),true,(189061/1000000)⟩⟩,
    ⟨.polynomial 10,[7, 110, 121, 5, 94],⟨areaIndex (0,3,5),true,(6661/40000)⟩⟩, ⟨.polynomial 11,[0, 10, 122, 108, 94],⟨areaIndex (0,5,7),true,(33873/250000)⟩⟩,
    ⟨.polynomial 11,[13, 95, 123, 109, 11],⟨areaIndex (0,3,5),false,(30063/62500)⟩⟩, ⟨.polynomial 12,[1, 104, 118, 12, 16],⟨areaIndex (5,6,7),true,(136949/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(136949/1000000)⟩, ⟨areaIndex (0,3,5),false,(30063/62500)⟩, ⟨areaIndex (0,5,7),true,(33873/250000)⟩,
    ⟨areaIndex (0,3,5),true,(6661/40000)⟩, ⟨areaIndex (0,4,6),true,(189061/1000000)⟩, ⟨areaIndex (4,5,6),true,(99779/1000000)⟩,
    ⟨areaIndex (0,3,4),false,(689263/1000000)⟩, ⟨areaIndex (0,3,4),true,(29487/125000)⟩, ⟨areaIndex (2,3,4),true,(5327/40000)⟩,
    ⟨areaIndex (2,3,5),true,(4669/40000)⟩, ⟨areaIndex (0,4,7),true,(188083/1000000)⟩, ⟨areaIndex (0,2,5),true,(49171/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 0,[100, 4, 5],⟨areaIndex (0,5,6),false,(468157/1000000)⟩⟩, ⟨.polynomial 1,[101, 3, 14],⟨areaIndex (0,4,7),false,(300119/1000000)⟩⟩,
    ⟨.polynomial 1,[102, 12, 4],⟨areaIndex (4,5,7),false,(216711/500000)⟩⟩, ⟨.polynomial 15,[2, 122, 3],⟨areaIndex (0,5,7),false,(3722/15625)⟩⟩,
    ⟨.polynomial 17,[101, 115, 17],⟨areaIndex (3,4,7),false,(456963/1000000)⟩⟩, ⟨.polynomial 13,[10, 110, 5],⟨areaIndex (4,5,7),true,(5152/15625)⟩⟩,
    ⟨.polynomial 20,[134, 131, 17, 13, 7],⟨areaIndex (0,2,4),true,(182409/1000000)⟩⟩, ⟨.polynomial 4,[0, 128, 134, 132, 106],⟨areaIndex (0,2,5),true,(99583/1000000)⟩⟩,
    ⟨.polynomial 5,[133, 127, 12, 10, 7],⟨areaIndex (0,4,7),true,(192581/1000000)⟩⟩, ⟨.polynomial 19,[137, 123, 12, 17, 15],⟨areaIndex (2,3,5),true,(62907/500000)⟩⟩,
    ⟨.polynomial 7,[0, 122, 126, 124, 102],⟨areaIndex (2,3,4),true,(33667/250000)⟩⟩, ⟨.polynomial 8,[4, 125, 136, 0, 109],⟨areaIndex (0,3,4),true,(24551/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(24551/100000)⟩, ⟨areaIndex (2,3,4),true,(33667/250000)⟩, ⟨areaIndex (2,3,5),true,(62907/500000)⟩,
    ⟨areaIndex (0,4,7),true,(192581/1000000)⟩, ⟨areaIndex (0,2,5),true,(99583/1000000)⟩, ⟨areaIndex (0,2,4),true,(182409/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(5152/15625)⟩, ⟨areaIndex (3,4,7),false,(456963/1000000)⟩, ⟨areaIndex (0,5,7),false,(3722/15625)⟩,
    ⟨areaIndex (4,5,7),false,(216711/500000)⟩, ⟨areaIndex (0,4,7),false,(300119/1000000)⟩, ⟨areaIndex (0,5,6),false,(468157/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 21,[5, 6, 3, 127, 112],⟨areaIndex (2,4,7),true,(256007/1000000)⟩⟩, ⟨.polynomial 18,[1, 7, 4, 127, 113],⟨areaIndex (3,4,7),true,(70873/250000)⟩⟩,
    ⟨.polynomial 18,[114, 9, 5, 128, 8],⟨areaIndex (0,3,4),false,(80471/125000)⟩⟩, ⟨.polynomial 14,[140, 121, 19, 124, 114],⟨areaIndex (4,5,6),true,(100339/1000000)⟩⟩,
    ⟨.polynomial 9,[141, 121, 7, 0, 13],⟨areaIndex (0,4,6),true,(38699/200000)⟩⟩, ⟨.polynomial 10,[9, 131, 142, 7, 115],⟨areaIndex (0,3,5),true,(174523/1000000)⟩⟩,
    ⟨.polynomial 11,[0, 12, 143, 129, 115],⟨areaIndex (0,5,7),true,(8757/62500)⟩⟩, ⟨.polynomial 11,[15, 116, 144, 130, 13],⟨areaIndex (0,3,5),false,(54219/125000)⟩⟩,
    ⟨.polynomial 22,[10, 14, 135, 131, 117],⟨areaIndex (2,5,7),true,(1521/12500)⟩⟩, ⟨.polynomial 12,[2, 126, 140, 15, 19],⟨areaIndex (5,6,7),true,(18199/125000)⟩⟩,
    ⟨.polynomial 0,[122, 5, 6],⟨areaIndex (0,5,6),false,(463163/1000000)⟩⟩, ⟨.polynomial 1,[123, 4, 17],⟨areaIndex (0,4,7),false,(287157/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(287157/1000000)⟩, ⟨areaIndex (0,5,6),false,(463163/1000000)⟩, ⟨areaIndex (5,6,7),true,(18199/125000)⟩,
    ⟨areaIndex (2,5,7),true,(1521/12500)⟩, ⟨areaIndex (0,3,5),false,(54219/125000)⟩, ⟨areaIndex (0,5,7),true,(8757/62500)⟩,
    ⟨areaIndex (0,3,5),true,(174523/1000000)⟩, ⟨areaIndex (0,4,6),true,(38699/200000)⟩, ⟨areaIndex (4,5,6),true,(100339/1000000)⟩,
    ⟨areaIndex (0,3,4),false,(80471/125000)⟩, ⟨areaIndex (3,4,7),true,(70873/250000)⟩, ⟨areaIndex (2,4,7),true,(256007/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 1,[124, 15, 5],⟨areaIndex (4,5,7),false,(26519/62500)⟩⟩, ⟨.polynomial 23,[124, 8, 131],⟨areaIndex (0,1,6),false,(531971/1000000)⟩⟩,
    ⟨.polynomial 15,[7, 145, 4],⟨areaIndex (0,5,6),true,(23669/62500)⟩⟩, ⟨.polynomial 15,[4, 146, 5],⟨areaIndex (0,5,7),false,(224571/1000000)⟩⟩,
    ⟨.polynomial 24,[15, 7, 22],⟨areaIndex (2,4,5),true,(141483/200000)⟩⟩, ⟨.polynomial 17,[15, 140, 23],⟨areaIndex (3,4,5),true,(35311/50000)⟩⟩,
    ⟨.polynomial 17,[127, 141, 24],⟨areaIndex (3,4,7),false,(448621/1000000)⟩⟩, ⟨.polynomial 13,[15, 136, 9],⟨areaIndex (4,5,7),true,(338931/1000000)⟩⟩,
    ⟨.polynomial 20,[160, 157, 24, 20, 12],⟨areaIndex (0,2,4),true,(51291/250000)⟩⟩, ⟨.polynomial 4,[0, 154, 160, 158, 132],⟨areaIndex (0,2,5),true,(102169/1000000)⟩⟩,
    ⟨.polynomial 5,[159, 153, 17, 15, 11],⟨areaIndex (0,4,7),true,(49471/250000)⟩⟩, ⟨.polynomial 19,[163, 5, 17, 24, 20],⟨areaIndex (2,3,5),true,(138529/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(138529/1000000)⟩, ⟨areaIndex (0,4,7),true,(49471/250000)⟩, ⟨areaIndex (0,2,5),true,(102169/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(51291/250000)⟩, ⟨areaIndex (4,5,7),true,(338931/1000000)⟩, ⟨areaIndex (3,4,7),false,(448621/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(35311/50000)⟩, ⟨areaIndex (2,4,5),true,(141483/200000)⟩, ⟨areaIndex (0,5,7),false,(224571/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(23669/62500)⟩, ⟨areaIndex (0,1,6),false,(531971/1000000)⟩, ⟨areaIndex (4,5,7),false,(26519/62500)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 7,[0, 148, 152, 6, 128],⟨areaIndex (2,3,4),true,(34691/250000)⟩⟩, ⟨.polynomial 8,[4, 7, 162, 0, 135],⟨areaIndex (0,3,4),true,(134549/500000)⟩⟩,
    ⟨.polynomial 21,[5, 6, 3, 9, 138],⟨areaIndex (2,4,7),true,(276781/1000000)⟩⟩, ⟨.polynomial 18,[1, 7, 4, 9, 139],⟨areaIndex (3,4,7),true,(152547/500000)⟩⟩,
    ⟨.polynomial 18,[140, 9, 5, 10, 8],⟨areaIndex (0,3,4),false,(589663/1000000)⟩⟩, ⟨.polynomial 14,[166, 147, 24, 150, 140],⟨areaIndex (4,5,6),true,(100843/1000000)⟩⟩,
    ⟨.polynomial 9,[167, 147, 7, 0, 17],⟨areaIndex (0,4,6),true,(199143/1000000)⟩⟩, ⟨.polynomial 10,[9, 13, 168, 7, 141],⟨areaIndex (0,3,5),true,(46941/250000)⟩⟩,
    ⟨.polynomial 11,[0, 12, 169, 155, 141],⟨areaIndex (0,5,7),true,(73553/500000)⟩⟩, ⟨.polynomial 11,[17, 142, 170, 156, 13],⟨areaIndex (0,3,5),false,(96729/250000)⟩⟩,
    ⟨.polynomial 22,[10, 14, 17, 157, 143],⟨areaIndex (2,5,7),true,(129387/1000000)⟩⟩, ⟨.polynomial 25,[4, 151, 20, 153, 21],⟨areaIndex (4,5,6),true,(5051/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(5051/50000)⟩, ⟨areaIndex (2,5,7),true,(129387/1000000)⟩, ⟨areaIndex (0,3,5),false,(96729/250000)⟩,
    ⟨areaIndex (0,5,7),true,(73553/500000)⟩, ⟨areaIndex (0,3,5),true,(46941/250000)⟩, ⟨areaIndex (0,4,6),true,(199143/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(100843/1000000)⟩, ⟨areaIndex (0,3,4),false,(589663/1000000)⟩, ⟨areaIndex (3,4,7),true,(152547/500000)⟩,
    ⟨areaIndex (2,4,7),true,(276781/1000000)⟩, ⟨areaIndex (0,3,4),true,(134549/500000)⟩, ⟨areaIndex (2,3,4),true,(34691/250000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 12,[3, 153, 167, 16, 24],⟨areaIndex (5,6,7),true,(15741/100000)⟩⟩, ⟨.polynomial 0,[149, 6, 1],⟨areaIndex (0,5,6),false,(228417/500000)⟩⟩,
    ⟨.polynomial 1,[150, 5, 18],⟨areaIndex (0,4,7),false,(3387/12500)⟩⟩, ⟨.polynomial 1,[151, 16, 6],⟨areaIndex (4,5,7),false,(412007/1000000)⟩⟩,
    ⟨.polynomial 23,[151, 9, 158],⟨areaIndex (0,1,6),false,(526323/1000000)⟩⟩, ⟨.polynomial 15,[8, 172, 4],⟨areaIndex (0,5,6),true,(99379/250000)⟩⟩,
    ⟨.polynomial 15,[4, 173, 5],⟨areaIndex (0,5,7),false,(25803/125000)⟩⟩, ⟨.polynomial 15,[5, 10, 174],⟨areaIndex (5,6,7),false,(27091/125000)⟩⟩,
    ⟨.polynomial 24,[17, 9, 24],⟨areaIndex (2,4,5),true,(745099/1000000)⟩⟩, ⟨.polynomial 17,[17, 168, 25],⟨areaIndex (3,4,5),true,(29481/40000)⟩⟩,
    ⟨.polynomial 13,[10, 163, 9],⟨areaIndex (4,5,7),true,(35143/100000)⟩⟩, ⟨.polynomial 20,[187, 184, 25, 21, 13],⟨areaIndex (0,2,4),true,(237869/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(237869/1000000)⟩, ⟨areaIndex (4,5,7),true,(35143/100000)⟩, ⟨areaIndex (3,4,5),true,(29481/40000)⟩,
    ⟨areaIndex (2,4,5),true,(745099/1000000)⟩, ⟨areaIndex (5,6,7),false,(27091/125000)⟩, ⟨areaIndex (0,5,7),false,(25803/125000)⟩,
    ⟨areaIndex (0,5,6),true,(99379/250000)⟩, ⟨areaIndex (0,1,6),false,(526323/1000000)⟩, ⟨areaIndex (4,5,7),false,(412007/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(3387/12500)⟩, ⟨areaIndex (0,5,6),false,(228417/500000)⟩, ⟨areaIndex (5,6,7),true,(15741/100000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 4,[0, 181, 187, 185, 159],⟨areaIndex (0,2,5),true,(21177/200000)⟩⟩, ⟨.polynomial 5,[186, 180, 18, 16, 11],⟨areaIndex (0,4,7),true,(205407/1000000)⟩⟩,
    ⟨.polynomial 19,[190, 4, 18, 25, 21],⟨areaIndex (2,3,5),true,(160427/1000000)⟩⟩, ⟨.polynomial 26,[0, 176, 180, 5, 159],⟨areaIndex (2,3,4),true,(150637/1000000)⟩⟩,
    ⟨.polynomial 8,[4, 6, 189, 0, 162],⟨areaIndex (0,3,4),true,(78059/250000)⟩⟩, ⟨.polynomial 21,[5, 6, 3, 8, 165],⟨areaIndex (2,4,7),true,(312607/1000000)⟩⟩,
    ⟨.polynomial 14,[191, 172, 23, 175, 165],⟨areaIndex (4,5,6),true,(20297/200000)⟩⟩, ⟨.polynomial 9,[192, 172, 5, 0, 15],⟨areaIndex (0,4,6),true,(12953/62500)⟩⟩,
    ⟨.polynomial 10,[7, 10, 193, 5, 166],⟨areaIndex (0,3,5),true,(105643/500000)⟩⟩, ⟨.polynomial 11,[0, 10, 194, 180, 166],⟨areaIndex (0,5,7),true,(79643/500000)⟩⟩,
    ⟨.polynomial 11,[15, 167, 195, 181, 11],⟨areaIndex (0,3,5),false,(2051/6250)⟩⟩, ⟨.polynomial 22,[8, 12, 14, 182, 168],⟨areaIndex (2,5,7),true,(36057/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(36057/250000)⟩, ⟨areaIndex (0,3,5),false,(2051/6250)⟩, ⟨areaIndex (0,5,7),true,(79643/500000)⟩,
    ⟨areaIndex (0,3,5),true,(105643/500000)⟩, ⟨areaIndex (0,4,6),true,(12953/62500)⟩, ⟨areaIndex (4,5,6),true,(20297/200000)⟩,
    ⟨areaIndex (2,4,7),true,(312607/1000000)⟩, ⟨areaIndex (0,3,4),true,(78059/250000)⟩, ⟨areaIndex (2,3,4),true,(150637/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(160427/1000000)⟩, ⟨areaIndex (0,4,7),true,(205407/1000000)⟩, ⟨areaIndex (0,2,5),true,(21177/200000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 25,[4, 176, 18, 178, 19],⟨areaIndex (4,5,6),true,(5343/50000)⟩⟩, ⟨.polynomial 16,[19, 178, 192, 0, 17],⟨areaIndex (0,4,6),true,(13527/62500)⟩⟩,
    ⟨.polynomial 12,[4, 179, 193, 15, 18],⟨areaIndex (0,4,7),true,(13697/62500)⟩⟩, ⟨.polynomial 12,[5, 180, 194, 16, 24],⟨areaIndex (5,6,7),true,(17529/100000)⟩⟩,
    ⟨.polynomial 0,[176, 2, 3],⟨areaIndex (0,5,6),false,(86741/200000)⟩⟩, ⟨.polynomial 1,[2, 7, 18],⟨areaIndex (0,4,5),true,(182467/250000)⟩⟩,
    ⟨.polynomial 24,[12, 6, 19],⟨areaIndex (2,4,5),true,(161653/200000)⟩⟩, ⟨.polynomial 24,[177, 7, 20],⟨areaIndex (2,4,7),false,(200321/500000)⟩⟩,
    ⟨.polynomial 13,[7, 185, 4],⟨areaIndex (4,5,7),true,(7503/20000)⟩⟩, ⟨.polynomial 20,[209, 3, 20, 16, 10],⟨areaIndex (0,2,4),true,(30759/100000)⟩⟩,
    ⟨.polynomial 5,[4, 201, 8, 12, 5],⟨areaIndex (0,4,7),true,(47199/200000)⟩⟩, ⟨.polynomial 21,[1, 2, 0, 4, 3],⟨areaIndex (0,4,5),true,(19103/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(19103/25000)⟩, ⟨areaIndex (0,4,7),true,(47199/200000)⟩, ⟨areaIndex (0,2,4),true,(30759/100000)⟩,
    ⟨areaIndex (4,5,7),true,(7503/20000)⟩, ⟨areaIndex (2,4,7),false,(200321/500000)⟩, ⟨areaIndex (2,4,5),true,(161653/200000)⟩,
    ⟨areaIndex (0,4,5),true,(182467/250000)⟩, ⟨areaIndex (0,5,6),false,(86741/200000)⟩, ⟨areaIndex (5,6,7),true,(17529/100000)⟩,
    ⟨areaIndex (0,4,7),true,(13697/62500)⟩, ⟨areaIndex (0,4,6),true,(13527/62500)⟩, ⟨areaIndex (4,5,6),true,(5343/50000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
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
  have hb5 := replay_sound hs hx hrel hb4 areaSteps5_checked
  have hb6 := replay_sound hs hx hrel hb5 areaSteps6_checked
  have hb7 := replay_sound hs hx hrel hb6 areaSteps7_checked
  have hb8 := replay_sound hs hx hrel hb7 areaSteps8_checked
  have hb9 := replay_sound hs hx hrel hb8 areaSteps9_checked
  have hb10 := replay_sound hs hx hrel hb9 areaSteps10_checked
  have hb11 := replay_sound hs hx hrel hb10 areaSteps11_checked
  have hb12 := replay_sound hs hx hrel hb11 areaSteps12_checked
  have hb13 := replay_sound hs hx hrel hb12 areaSteps13_checked
  have hb14 := replay_sound hs hx hrel hb13 areaSteps14_checked
  exact false_of_endpoints (l := 0) (u := 184)
    (index := areaIndex (0,4,5)) (low := (19103/25000)) (high := (34759349289/45917449000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmppmmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
