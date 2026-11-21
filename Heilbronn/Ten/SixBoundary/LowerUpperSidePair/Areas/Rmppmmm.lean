module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmppmmm

/-! Scalar-area row `rmppmmm` of the six-contact BIRR proof. -/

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

namespace rmppmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(279/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,1,8) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,4,1,6,7⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,1,6,7,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨1,0,2,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨8,0,1,6,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,3,6,7,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.affine (0,3,1,6))

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.affine (0,4,1,7))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (0,1,6,7))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.affine (0,1,8,9))

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.affine (0,7,8,9))

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.affine (1,6,8,9))

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.affine (6,7,8,9))

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.quad (4,1,9,8) [7] false)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (0,1,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (0,7,8) 9)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (2,1,8) 6)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (6,7,8) 9)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨0,3,1,8,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨6,0,2,1,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨6,0,1,7,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,3,4,1⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨9,0,4,1,6⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (0,1,6,8))

def clause37 : Clause := [(rel37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,1,9,8) [7] false (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[9, 36, 34],⟨areaIndex (4,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[10, 36, 20],⟨areaIndex (0,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[10, 36, 33],⟨areaIndex (1,6,8),false,(316233/500000)⟩⟩, ⟨.polynomial 3,[8, 30, 18],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 3,[9, 31, 24],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 4,[9, 25, 18],⟨areaIndex (3,1,9),false,(433419/1000000)⟩⟩,
    ⟨.polynomial 5,[50, 39, 49, 45, 16],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 6,[44, 39, 42, 41, 5],⟨areaIndex (0,4,6),true,(115723/1000000)⟩⟩,
    ⟨.polynomial 7,[42, 38, 41, 40, 6],⟨areaIndex (0,6,8),true,(143073/1000000)⟩⟩, ⟨.polynomial 8,[53, 33, 50, 38, 16],⟨areaIndex (0,3,8),true,(6331/62500)⟩⟩,
    ⟨.polynomial 9,[51, 31, 0, 35, 14],⟨areaIndex (0,3,7),true,(35219/250000)⟩⟩, ⟨.polynomial 10,[48, 28, 3, 30, 10],⟨areaIndex (0,4,7),true,(14883/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14883/125000)⟩, ⟨areaIndex (0,3,7),true,(35219/250000)⟩, ⟨areaIndex (0,3,8),true,(6331/62500)⟩,
    ⟨areaIndex (0,6,8),true,(143073/1000000)⟩, ⟨areaIndex (0,4,6),true,(115723/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(433419/1000000)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(316233/500000)⟩, ⟨areaIndex (0,1,7),false,(316233/500000)⟩, ⟨areaIndex (4,1,6),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[55, 26, 45, 40, 18],⟨areaIndex (0,1,6),true,(19519/200000)⟩⟩, ⟨.polynomial 12,[6, 37, 46, 42, 19],⟨areaIndex (0,3,8),true,(113293/1000000)⟩⟩,
    ⟨.polynomial 13,[47, 26, 5, 27, 11],⟨areaIndex (0,8,9),true,(61543/500000)⟩⟩, ⟨.polynomial 14,[53, 30, 0, 42, 11],⟨areaIndex (0,4,9),true,(68699/500000)⟩⟩,
    ⟨.polynomial 15,[0, 27, 1, 32, 11],⟨areaIndex (0,7,9),true,(41407/250000)⟩⟩, ⟨.polynomial 16,[44, 29, 39, 32, 13],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 17,[45, 29, 38, 34, 13],⟨areaIndex (3,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 18,[41, 30, 0, 31, 15],⟨areaIndex (6,7,9),true,(67167/500000)⟩⟩,
    ⟨.polynomial 19,[38, 32, 2, 33, 15],⟨areaIndex (1,6,9),true,(126301/500000)⟩⟩, ⟨.polynomial 20,[61, 8, 47],⟨areaIndex (0,3,1),true,(56719/200000)⟩⟩,
    ⟨.polynomial 21,[31, 10, 41],⟨areaIndex (0,1,7),false,(303201/500000)⟩⟩, ⟨.polynomial 22,[10, 0, 55],⟨areaIndex (1,6,7),false,(415807/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,7),false,(415807/1000000)⟩, ⟨areaIndex (0,1,7),false,(303201/500000)⟩, ⟨areaIndex (0,3,1),true,(56719/200000)⟩,
    ⟨areaIndex (1,6,9),true,(126301/500000)⟩, ⟨areaIndex (6,7,9),true,(67167/500000)⟩, ⟨areaIndex (3,7,9),true,(29567/250000)⟩,
    ⟨areaIndex (4,6,9),true,(29567/250000)⟩, ⟨areaIndex (0,7,9),true,(41407/250000)⟩, ⟨areaIndex (0,4,9),true,(68699/500000)⟩,
    ⟨areaIndex (0,8,9),true,(61543/500000)⟩, ⟨areaIndex (0,3,8),true,(113293/1000000)⟩, ⟨areaIndex (0,1,6),true,(19519/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[32, 9, 37],⟨areaIndex (0,1,9),false,(30119/50000)⟩⟩, ⟨.polynomial 24,[8, 10, 36],⟨areaIndex (0,7,8),true,(190857/500000)⟩⟩,
    ⟨.polynomial 25,[5, 39, 38],⟨areaIndex (1,6,8),true,(219301/500000)⟩⟩, ⟨.polynomial 26,[7, 39, 38],⟨areaIndex (6,7,8),true,(160167/500000)⟩⟩,
    ⟨.polynomial 27,[23],⟨areaIndex (4,1,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[7, 66, 62, 32, 31, 30, 29],⟨areaIndex (0,1,9),true,(126863/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[70, 22, 21, 33, 32, 31, 30],⟨areaIndex (0,6,9),true,(112853/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[20, 19, 5, 34, 33, 32, 31],⟨areaIndex (0,7,9),true,(49161/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[55, 49, 4, 35, 34, 33, 32],⟨areaIndex (6,7,9),true,(31/200)⟩⟩, ⟨.polynomial 28,[3, 18, 46],⟨areaIndex (0,1,8),true,(361769/500000)⟩⟩,
    ⟨.polynomial 29,[2, 19, 45],⟨areaIndex (0,7,8),true,(41273/100000)⟩⟩, ⟨.polynomial 30,[41, 63, 8],⟨areaIndex (2,6,8),false,(395583/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(395583/1000000)⟩, ⟨areaIndex (0,7,8),true,(41273/100000)⟩, ⟨areaIndex (0,1,8),true,(361769/500000)⟩,
    ⟨areaIndex (6,7,9),true,(31/200)⟩, ⟨areaIndex (0,7,9),true,(49161/250000)⟩, ⟨areaIndex (0,6,9),true,(112853/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(126863/250000)⟩, ⟨areaIndex (4,1,9),true,(302739/1000000)⟩, ⟨areaIndex (6,7,8),true,(160167/500000)⟩,
    ⟨areaIndex (1,6,8),true,(219301/500000)⟩, ⟨areaIndex (0,7,8),true,(190857/500000)⟩, ⟨areaIndex (0,1,9),false,(30119/50000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 31,[3, 48, 47],⟨areaIndex (6,7,8),true,(341/1000)⟩⟩, ⟨.polynomial 32,[15, 22, 23, 7, 45],⟨areaIndex (0,3,9),true,(11289/100000)⟩⟩,
    ⟨.polynomial 7,[25, 3, 4, 70, 15],⟨areaIndex (0,6,8),true,(177389/1000000)⟩⟩, ⟨.polynomial 33,[81, 12, 0, 67, 3],⟨areaIndex (0,1,6),true,(144817/1000000)⟩⟩,
    ⟨.polynomial 34,[0, 3, 72, 13, 16],⟨areaIndex (0,6,8),true,(216861/1000000)⟩⟩, ⟨.polynomial 35,[3, 12, 11, 68, 35],⟨areaIndex (0,4,9),true,(93869/500000)⟩⟩,
    ⟨.polynomial 36,[0, 21, 11, 13, 17],⟨areaIndex (4,6,9),true,(67721/500000)⟩⟩, ⟨.polynomial 19,[14, 55, 0, 56, 38],⟨areaIndex (1,6,9),true,(278617/1000000)⟩⟩,
    ⟨.polynomial 37,[4, 52, 3],⟨areaIndex (1,6,8),false,(114197/250000)⟩⟩, ⟨.polynomial 25,[1, 58, 57],⟨areaIndex (1,6,8),true,(464617/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(464617/1000000)⟩, ⟨areaIndex (1,6,8),false,(114197/250000)⟩, ⟨areaIndex (1,6,9),true,(278617/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(67721/500000)⟩, ⟨areaIndex (0,4,9),true,(93869/500000)⟩, ⟨areaIndex (0,6,8),true,(216861/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(144817/1000000)⟩, ⟨areaIndex (0,6,8),true,(177389/1000000)⟩, ⟨areaIndex (0,3,9),true,(11289/100000)⟩,
    ⟨areaIndex (6,7,8),true,(341/1000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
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
  have hb3 := replay_sound hs hx hrel hb2 areaSteps3_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,6,8)) (low := (464617/1000000)) (high := (114197/250000)) hb3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmppmmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
