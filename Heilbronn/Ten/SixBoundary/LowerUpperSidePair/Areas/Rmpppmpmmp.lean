module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmpmmp

/-! Scalar-area row `rmpppmpmmp` of the six-contact BIRR proof. -/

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

namespace rmpppmpmmp

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(260683245673673/480094307000000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,7,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (0,7,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(279/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,7,8) false ((260683245673673/480094307000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,7,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,7,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,1,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,7,8) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,4,6,7,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨4,0,5,1,7⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨5,0,1,7,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨8,0,2,3,7⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨8,0,2,1,6⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,0,5,1,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,0,1,6,7⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨8,0,1,6,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,0,1,7,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,0,6,7,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,2,3,6,7⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,3,6,7,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,0,2,3,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.affine (3,4,8,9))

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.affine (4,1,7,8))

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.affine (4,1,8,9))

def clause31 : Clause := [(rel31.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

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
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 35, 20],⟨areaIndex (0,4,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 0,[11, 39, 21],⟨areaIndex (0,5,7),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 1,[8, 31, 15],⟨areaIndex (0,1,9),false,(316233/500000)⟩⟩, ⟨.polynomial 2,[8, 35, 34],⟨areaIndex (6,7,8),false,(269733/500000)⟩⟩,
    ⟨.polynomial 3,[6, 28, 21],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[7, 29, 27],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[50, 39, 49, 47, 17],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 5,[46, 37, 44, 39, 6],⟨areaIndex (0,6,8),true,(6339/40000)⟩⟩,
    ⟨.polynomial 6,[48, 27, 46, 29, 17],⟨areaIndex (4,5,7),true,(110559/1000000)⟩⟩, ⟨.polynomial 7,[49, 24, 43, 0, 7],⟨areaIndex (4,5,8),true,(366937/1000000)⟩⟩,
    ⟨.polynomial 8,[46, 25, 44, 26, 8],⟨areaIndex (5,1,8),true,(190107/1000000)⟩⟩, ⟨.polynomial 9,[49, 26, 41, 2, 9],⟨areaIndex (4,7,8),true,(26669/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(26669/100000)⟩, ⟨areaIndex (5,1,8),true,(190107/1000000)⟩, ⟨areaIndex (4,5,8),true,(366937/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(110559/1000000)⟩, ⟨areaIndex (0,6,8),true,(6339/40000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (6,7,8),false,(269733/500000)⟩,
    ⟨areaIndex (0,1,9),false,(316233/500000)⟩, ⟨areaIndex (0,5,7),false,(384997/1000000)⟩, ⟨areaIndex (0,4,7),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[5, 35, 42, 40, 15],⟨areaIndex (0,3,8),true,(129501/1000000)⟩⟩, ⟨.polynomial 11,[6, 27, 5, 39, 19],⟨areaIndex (2,6,8),true,(9193/50000)⟩⟩,
    ⟨.polynomial 12,[1, 2, 44, 39, 14],⟨areaIndex (0,4,8),true,(420201/1000000)⟩⟩, ⟨.polynomial 12,[2, 3, 45, 40, 23],⟨areaIndex (3,7,8),true,(62901/200000)⟩⟩,
    ⟨.polynomial 13,[1, 5, 49, 6, 23],⟨areaIndex (4,1,8),true,(408737/1000000)⟩⟩, ⟨.polynomial 14,[23, 11, 2, 30, 0],⟨areaIndex (0,8,9),false,(197269/1000000)⟩⟩,
    ⟨.polynomial 15,[51, 33, 48, 7, 25],⟨areaIndex (1,7,8),true,(120027/500000)⟩⟩, ⟨.polynomial 16,[25, 15, 11, 0, 49],⟨areaIndex (1,6,8),false,(581401/1000000)⟩⟩,
    ⟨.polynomial 17,[53, 32, 12, 33, 0],⟨areaIndex (0,8,9),true,(3409/25000)⟩⟩, ⟨.polynomial 18,[51, 34, 0, 2, 27],⟨areaIndex (7,8,9),true,(118851/1000000)⟩⟩,
    ⟨.polynomial 19,[14, 0, 52, 34, 18],⟨areaIndex (0,8,9),true,(77277/500000)⟩⟩, ⟨.polynomial 19,[15, 1, 53, 35, 5],⟨areaIndex (6,7,8),true,(84531/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(84531/200000)⟩, ⟨areaIndex (0,8,9),true,(77277/500000)⟩, ⟨areaIndex (7,8,9),true,(118851/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(3409/25000)⟩, ⟨areaIndex (1,6,8),false,(581401/1000000)⟩, ⟨areaIndex (1,7,8),true,(120027/500000)⟩,
    ⟨areaIndex (0,8,9),false,(197269/1000000)⟩, ⟨areaIndex (4,1,8),true,(408737/1000000)⟩, ⟨areaIndex (3,7,8),true,(62901/200000)⟩,
    ⟨areaIndex (0,4,8),true,(420201/1000000)⟩, ⟨areaIndex (2,6,8),true,(9193/50000)⟩, ⟨areaIndex (0,3,8),true,(129501/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 20,[52, 7, 50, 49, 25],⟨areaIndex (2,4,8),true,(373961/1000000)⟩⟩, ⟨.polynomial 21,[53, 1, 11, 9, 28],⟨areaIndex (3,6,8),true,(59873/500000)⟩⟩,
    ⟨.polynomial 22,[30, 20, 1, 39, 9],⟨areaIndex (2,8,9),false,(246693/1000000)⟩⟩, ⟨.polynomial 23,[52, 5, 49, 15, 21],⟨areaIndex (3,7,8),true,(6192/15625)⟩⟩,
    ⟨.polynomial 24,[2, 6, 0, 40, 24],⟨areaIndex (3,8,9),true,(47349/500000)⟩⟩, ⟨.polynomial 25,[12, 41, 47, 42, 9],⟨areaIndex (4,8,9),true,(110009/1000000)⟩⟩,
    ⟨.polynomial 26,[72, 1, 7, 57, 3],⟨areaIndex (0,3,9),true,(23491/250000)⟩⟩, ⟨.polynomial 27,[0, 1, 8, 55, 26],⟨areaIndex (0,4,9),true,(168947/1000000)⟩⟩,
    ⟨.polynomial 28,[29, 26, 0, 45, 9],⟨areaIndex (4,1,9),false,(496869/1000000)⟩⟩, ⟨.polynomial 29,[35, 57, 4],⟨areaIndex (4,8,9),false,(144563/1000000)⟩⟩,
    ⟨.polynomial 30,[53, 22, 15],⟨areaIndex (4,1,8),true,(9371/15625)⟩⟩, ⟨.polynomial 31,[2, 1, 48],⟨areaIndex (4,1,8),false,(34277/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(34277/62500)⟩, ⟨areaIndex (4,1,8),true,(9371/15625)⟩, ⟨areaIndex (4,8,9),false,(144563/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(496869/1000000)⟩, ⟨areaIndex (0,4,9),true,(168947/1000000)⟩, ⟨areaIndex (0,3,9),true,(23491/250000)⟩,
    ⟨areaIndex (4,8,9),true,(110009/1000000)⟩, ⟨areaIndex (3,8,9),true,(47349/500000)⟩, ⟨areaIndex (3,7,8),true,(6192/15625)⟩,
    ⟨areaIndex (2,8,9),false,(246693/1000000)⟩, ⟨areaIndex (3,6,8),true,(59873/500000)⟩, ⟨areaIndex (2,4,8),true,(373961/1000000)⟩] ++ state1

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (4,1,8)) (low := (9371/15625)) (high := (34277/62500)) hb2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpppmpmmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
