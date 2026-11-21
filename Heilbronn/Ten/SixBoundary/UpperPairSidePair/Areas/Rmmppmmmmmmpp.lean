module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmmmmmpp

/-! Scalar-area row `rmmppmmmmmmpp` of the six-contact IIRR proof. -/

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


namespace rmmppmmmmmmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,6,8),false,(453670419089/658301000000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(347/500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(279/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,6,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,3,6) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,6,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,4,5⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨5,2,3,4,6⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨6,2,3,5,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨7,2,3,4,6⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.fan (0,2,8) 9)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.fan (0,4,6) 7)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.fan (2,4,5) 6)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.fan (2,4,6) 7)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (3,4,5) 6)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.fan (3,5,6) 7)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (4,5,7) 6)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨2,0,5,6,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨3,2,4,6,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨4,0,2,3,5⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨6,0,2,3,4⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨6,0,3,4,5⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨6,2,3,4,5⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (_p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 42, 18],⟨areaIndex (0,1,6),false,(223233/500000)⟩⟩, ⟨.polynomial 1,[12, 33, 25],⟨areaIndex (2,3,7),false,(278657/1000000)⟩⟩,
    ⟨.polynomial 2,[10, 34, 32],⟨areaIndex (6,7,8),false,(219571/500000)⟩⟩, ⟨.polynomial 3,[53, 47, 52, 49, 19],⟨areaIndex (0,3,5),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 4,[54, 47, 52, 50, 19],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 5,[0, 44, 53, 49, 18],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 6,[0, 46, 53, 50, 18],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩, ⟨.polynomial 7,[57, 41, 1, 43, 23],⟨areaIndex (2,3,5),true,(108731/1000000)⟩⟩,
    ⟨.polynomial 8,[4, 35, 53, 36, 14],⟨areaIndex (0,3,4),true,(297641/1000000)⟩⟩, ⟨.polynomial 9,[2, 29, 50, 43, 23],⟨areaIndex (2,4,7),true,(35289/200000)⟩⟩,
    ⟨.polynomial 10,[1, 31, 52, 38, 24],⟨areaIndex (3,4,6),true,(73087/250000)⟩⟩, ⟨.polynomial 11,[2, 31, 52, 39, 25],⟨areaIndex (3,4,7),true,(194959/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(194959/1000000)⟩, ⟨areaIndex (3,4,6),true,(73087/250000)⟩, ⟨areaIndex (2,4,7),true,(35289/200000)⟩,
    ⟨areaIndex (0,3,4),true,(297641/1000000)⟩, ⟨areaIndex (2,3,5),true,(108731/1000000)⟩, ⟨areaIndex (0,2,4),true,(123703/500000)⟩,
    ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (0,3,5),true,(108407/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(219571/500000)⟩, ⟨areaIndex (2,3,7),false,(278657/1000000)⟩, ⟨areaIndex (0,1,6),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[3, 31, 56, 39, 19],⟨areaIndex (0,4,8),true,(253981/1000000)⟩⟩, ⟨.polynomial 13,[57, 31, 55, 35, 26],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 14,[6, 0, 48, 40, 21],⟨areaIndex (2,5,6),true,(23601/100000)⟩⟩, ⟨.polynomial 15,[0, 39, 47, 41, 26],⟨areaIndex (5,6,7),true,(51539/500000)⟩⟩,
    ⟨.polynomial 16,[6, 40, 48, 4, 14],⟨areaIndex (4,6,7),true,(123953/1000000)⟩⟩, ⟨.polynomial 17,[49, 40, 47, 41, 14],⟨areaIndex (2,3,7),true,(118171/1000000)⟩⟩,
    ⟨.polynomial 18,[5, 47, 55, 51, 22],⟨areaIndex (0,2,8),true,(79947/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[69, 12, 0, 22, 21, 20, 19],⟨areaIndex (0,2,9),true,(98481/500000)⟩⟩,
    ⟨.polynomial 19,[0, 57, 49],⟨areaIndex (0,2,8),true,(191481/500000)⟩⟩, ⟨.polynomial 20,[62, 59, 4],⟨areaIndex (0,4,6),true,(309953/1000000)⟩⟩,
    ⟨.polynomial 1,[4, 54, 46],⟨areaIndex (2,3,6),true,(304171/1000000)⟩⟩, ⟨.polynomial 21,[33, 8, 9],⟨areaIndex (2,4,6),false,(549731/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(549731/1000000)⟩, ⟨areaIndex (2,3,6),true,(304171/1000000)⟩, ⟨areaIndex (0,4,6),true,(309953/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(191481/500000)⟩, ⟨areaIndex (0,2,9),true,(98481/500000)⟩, ⟨areaIndex (0,2,8),true,(79947/250000)⟩,
    ⟨areaIndex (2,3,7),true,(118171/1000000)⟩, ⟨areaIndex (4,6,7),true,(123953/1000000)⟩, ⟨areaIndex (5,6,7),true,(51539/500000)⟩,
    ⟨areaIndex (2,5,6),true,(23601/100000)⟩, ⟨areaIndex (4,5,6),true,(110559/1000000)⟩, ⟨areaIndex (0,4,8),true,(253981/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[14, 56, 7],⟨areaIndex (2,4,6),true,(196699/500000)⟩⟩, ⟨.polynomial 23,[32, 51, 11],⟨areaIndex (3,4,6),false,(48179/100000)⟩⟩,
    ⟨.polynomial 24,[51, 50, 10],⟨areaIndex (3,5,6),true,(144539/500000)⟩⟩, ⟨.polynomial 25,[13, 10, 11],⟨areaIndex (4,5,7),true,(33759/100000)⟩⟩,
    ⟨.polynomial 5,[21, 67, 76, 72, 41],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩, ⟨.polynomial 6,[0, 16, 8, 73, 41],⟨areaIndex (0,2,4),true,(178959/500000)⟩⟩,
    ⟨.polynomial 26,[1, 61, 9, 15, 39],⟨areaIndex (0,2,6),true,(36733/200000)⟩⟩, ⟨.polynomial 27,[8, 58, 66, 20, 36],⟨areaIndex (2,3,4),true,(162593/1000000)⟩⟩,
    ⟨.polynomial 28,[2, 60, 76, 0, 42],⟨areaIndex (0,3,4),true,(100757/250000)⟩⟩, ⟨.polynomial 9,[3, 5, 74, 67, 47],⟨areaIndex (2,4,7),true,(244877/1000000)⟩⟩,
    ⟨.polynomial 10,[1, 20, 12, 62, 48],⟨areaIndex (3,4,6),true,(343021/1000000)⟩⟩, ⟨.polynomial 11,[2, 7, 76, 63, 49],⟨areaIndex (3,4,7),true,(132497/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(132497/500000)⟩, ⟨areaIndex (3,4,6),true,(343021/1000000)⟩, ⟨areaIndex (2,4,7),true,(244877/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(100757/250000)⟩, ⟨areaIndex (2,3,4),true,(162593/1000000)⟩, ⟨areaIndex (0,2,6),true,(36733/200000)⟩,
    ⟨areaIndex (0,2,4),true,(178959/500000)⟩, ⟨areaIndex (0,2,5),true,(106969/1000000)⟩, ⟨areaIndex (4,5,7),true,(33759/100000)⟩,
    ⟨areaIndex (3,5,6),true,(144539/500000)⟩, ⟨areaIndex (3,4,6),false,(48179/100000)⟩, ⟨areaIndex (2,4,6),true,(196699/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 13,[80, 54, 14, 58, 49],⟨areaIndex (4,5,6),true,(28519/250000)⟩⟩, ⟨.polynomial 29,[6, 2, 15, 14, 13],⟨areaIndex (0,3,6),true,(143051/500000)⟩⟩,
    ⟨.polynomial 30,[0, 1, 16, 11, 12],⟨areaIndex (0,5,6),true,(63429/250000)⟩⟩, ⟨.polynomial 31,[17, 56, 0, 57, 38],⟨areaIndex (4,5,6),true,(117413/1000000)⟩⟩,
    ⟨.polynomial 32,[17, 0, 15, 13, 14],⟨areaIndex (2,5,6),true,(310169/1000000)⟩⟩, ⟨.polynomial 16,[7, 65, 73, 5, 39],⟨areaIndex (4,6,7),true,(85083/500000)⟩⟩,
    ⟨.polynomial 21,[52, 1, 2],⟨areaIndex (2,4,6),false,(234359/500000)⟩⟩, ⟨.polynomial 22,[9, 75, 1],⟨areaIndex (2,4,6),true,(508043/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(508043/1000000)⟩, ⟨areaIndex (2,4,6),false,(234359/500000)⟩, ⟨areaIndex (4,6,7),true,(85083/500000)⟩,
    ⟨areaIndex (2,5,6),true,(310169/1000000)⟩, ⟨areaIndex (4,5,6),true,(117413/1000000)⟩, ⟨areaIndex (0,5,6),true,(63429/250000)⟩,
    ⟨areaIndex (0,3,6),true,(143051/500000)⟩, ⟨areaIndex (4,5,6),true,(28519/250000)⟩] ++ state2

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,4,6)) (low := (508043/1000000)) (high := (234359/500000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmmmmmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
