module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmmp

/-! Scalar-area row `rmmppmmmp` of the six-contact IIRR proof. -/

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


namespace rmmppmmmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,6,8),false,(453670419089/658301000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (2,6,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,6),false,(4646561/10000000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (0,6,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(347/500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(347/500)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,3,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,6,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,6,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,6) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC042 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,6,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,6,8) 7)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (2,3,6) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨2,0,3,6,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,0,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,3,4,6,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨3,0,2,4,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,2,3,1,6⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨6,2,3,4,7⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨6,2,3,1,7⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨6,2,3,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,2,3,6⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,0,2,6,7⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,0,6,7,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.quad (0,8,4,5) [6, 7, 9] true)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.fan (0,4,8) 9)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.fan (0,6,8) 9)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (0,7,8) 9)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (2,4,6) 7)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.fan (2,4,8) 9)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.fan (2,7,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (3,1,6) 7)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (3,7,8) 9)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨2,0,3,1,6⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨2,0,1,6,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨4,2,5,6,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨6,0,2,7,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨6,0,2,8,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨8,0,4,6,7⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,0,2,6,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,0,6,7,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (0,6,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (2,6,8) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (2,6,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨2,0,3,7,8⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨6,0,7,8,9⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨7,0,2,6,8⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨7,0,6,8,9⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7, 9] true (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[16, 51, 21],⟨areaIndex (0,7,8),false,(269733/500000)⟩⟩, ⟨.polynomial 0,[17, 52, 50],⟨areaIndex (6,7,8),false,(176733/500000)⟩⟩,
    ⟨.polynomial 1,[16, 40, 32],⟨areaIndex (2,3,7),false,(278657/1000000)⟩⟩, ⟨.polynomial 2,[61, 45, 59, 50, 21],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 3,[62, 41, 59, 49, 18],⟨areaIndex (0,2,8),true,(39379/250000)⟩⟩, ⟨.polynomial 4,[62, 44, 0, 48, 16],⟨areaIndex (0,2,4),true,(2358/15625)⟩⟩,
    ⟨.polynomial 5,[52, 45, 51, 47, 15],⟨areaIndex (2,3,4),true,(7997/62500)⟩⟩, ⟨.polynomial 6,[65, 42, 60, 0, 22],⟨areaIndex (0,3,4),true,(37303/250000)⟩⟩,
    ⟨.polynomial 7,[0, 30, 60, 41, 15],⟨areaIndex (0,4,9),true,(23357/200000)⟩⟩, ⟨.polynomial 8,[2, 34, 50, 44, 21],⟨areaIndex (3,4,6),true,(103763/500000)⟩⟩,
    ⟨.polynomial 9,[6, 35, 52, 42, 18],⟨areaIndex (2,1,6),true,(211007/1000000)⟩⟩, ⟨.polynomial 10,[52, 41, 49, 1, 25],⟨areaIndex (4,6,7),true,(97377/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(97377/1000000)⟩, ⟨areaIndex (2,1,6),true,(211007/1000000)⟩, ⟨areaIndex (3,4,6),true,(103763/500000)⟩,
    ⟨areaIndex (0,4,9),true,(23357/200000)⟩, ⟨areaIndex (0,3,4),true,(37303/250000)⟩, ⟨areaIndex (2,3,4),true,(7997/62500)⟩,
    ⟨areaIndex (0,2,4),true,(2358/15625)⟩, ⟨areaIndex (0,2,8),true,(39379/250000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (2,3,7),false,(278657/1000000)⟩, ⟨areaIndex (6,7,8),false,(176733/500000)⟩, ⟨areaIndex (0,7,8),false,(269733/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[1, 42, 50, 44, 26],⟨areaIndex (1,6,7),true,(98073/1000000)⟩⟩, ⟨.polynomial 12,[51, 42, 50, 43, 27],⟨areaIndex (6,7,8),true,(24343/125000)⟩⟩,
    ⟨.polynomial 13,[52, 42, 50, 44, 12],⟨areaIndex (2,3,7),true,(73407/500000)⟩⟩, ⟨.polynomial 14,[10, 44, 65, 60, 24],⟨areaIndex (0,3,8),true,(33437/250000)⟩⟩,
    ⟨.polynomial 15,[11, 2, 65, 53, 32],⟨areaIndex (2,7,8),true,(154591/500000)⟩⟩, ⟨.polynomial 16,[12, 37, 65, 54, 33],⟨areaIndex (2,8,9),true,(54579/500000)⟩⟩,
    ⟨.polynomial 17,[2, 42, 68, 52, 24],⟨areaIndex (0,4,8),true,(299011/1000000)⟩⟩, ⟨.polynomial 18,[69, 38, 67, 5, 18],⟨areaIndex (6,8,9),true,(38303/250000)⟩⟩,
    ⟨.polynomial 19,[11, 39, 68, 43, 24],⟨areaIndex (0,7,9),true,(125871/1000000)⟩⟩, ⟨.polynomial 20,[65, 43, 3, 54, 26],⟨areaIndex (2,4,9),true,(60647/500000)⟩⟩,
    ⟨.polynomial 21,[55, 41, 49, 45, 26],⟨areaIndex (3,7,9),true,(279/2500)⟩⟩, ⟨.polynomial 22,[40],⟨areaIndex (4,5,8),true,(25439/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(25439/125000)⟩, ⟨areaIndex (3,7,9),true,(279/2500)⟩, ⟨areaIndex (2,4,9),true,(60647/500000)⟩,
    ⟨areaIndex (0,7,9),true,(125871/1000000)⟩, ⟨areaIndex (6,8,9),true,(38303/250000)⟩, ⟨areaIndex (0,4,8),true,(299011/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(54579/500000)⟩, ⟨areaIndex (2,7,8),true,(154591/500000)⟩, ⟨areaIndex (0,3,8),true,(33437/250000)⟩,
    ⟨areaIndex (2,3,7),true,(73407/500000)⟩, ⟨areaIndex (6,7,8),true,(24343/125000)⟩, ⟨areaIndex (1,6,7),true,(98073/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[82, 18, 19, 27, 26, 25, 24],⟨areaIndex (0,2,9),true,(126389/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[17, 6, 28, 27, 26, 25],⟨areaIndex (0,4,9),true,(61121/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[72, 67, 63, 29, 28, 27, 26],⟨areaIndex (2,6,9),true,(392181/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[12, 67, 10, 30, 29, 28, 27],⟨areaIndex (2,7,9),true,(33327/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[58, 16, 14, 31, 30, 29, 28],⟨areaIndex (6,7,9),true,(60971/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,8, false⟩,[35, 53, 32, 31, 30, 29],⟨areaIndex (6,8,9),false,(17993/62500)⟩⟩,
    ⟨.polynomial 23,[4, 78, 52],⟨areaIndex (0,4,8),true,(154121/500000)⟩⟩, ⟨.polynomial 0,[47, 82, 17],⟨areaIndex (0,7,8),false,(218861/500000)⟩⟩,
    ⟨.polynomial 24,[48, 80, 12],⟨areaIndex (0,6,9),false,(239627/500000)⟩⟩, ⟨.polynomial 25,[12, 81, 52],⟨areaIndex (0,7,8),true,(311871/1000000)⟩⟩,
    ⟨.polynomial 1,[19, 72, 64],⟨areaIndex (2,3,6),true,(166407/500000)⟩⟩, ⟨.polynomial 26,[75, 73, 23],⟨areaIndex (2,4,6),true,(283377/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(283377/1000000)⟩, ⟨areaIndex (2,3,6),true,(166407/500000)⟩, ⟨areaIndex (0,7,8),true,(311871/1000000)⟩,
    ⟨areaIndex (0,6,9),false,(239627/500000)⟩, ⟨areaIndex (0,7,8),false,(218861/500000)⟩, ⟨areaIndex (0,4,8),true,(154121/500000)⟩,
    ⟨areaIndex (6,8,9),false,(17993/62500)⟩, ⟨areaIndex (6,7,9),true,(60971/500000)⟩, ⟨areaIndex (2,7,9),true,(33327/200000)⟩,
    ⟨areaIndex (2,6,9),true,(392181/1000000)⟩, ⟨areaIndex (0,4,9),true,(61121/500000)⟩, ⟨areaIndex (0,2,9),true,(126389/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 27,[14, 18, 58],⟨areaIndex (2,4,8),true,(80863/250000)⟩⟩, ⟨.polynomial 28,[9, 19, 56],⟨areaIndex (2,7,8),true,(368793/1000000)⟩⟩,
    ⟨.polynomial 29,[69, 68, 25],⟨areaIndex (3,1,6),true,(284073/1000000)⟩⟩, ⟨.polynomial 30,[16, 66, 58],⟨areaIndex (3,7,8),true,(186/625)⟩⟩,
    ⟨.polynomial 2,[98, 82, 96, 33, 58],⟨areaIndex (2,3,1),true,(56611/500000)⟩⟩, ⟨.polynomial 31,[99, 30, 97, 6, 56],⟨areaIndex (0,2,6),true,(49361/500000)⟩⟩,
    ⟨.polynomial 3,[100, 79, 0, 87, 56],⟨areaIndex (0,2,8),true,(158661/1000000)⟩⟩, ⟨.polynomial 32,[99, 80, 0, 32, 53],⟨areaIndex (0,2,6),true,(103803/1000000)⟩⟩,
    ⟨.polynomial 5,[9, 7, 89, 8, 53],⟨areaIndex (2,3,4),true,(165203/1000000)⟩⟩, ⟨.polynomial 8,[0, 70, 9, 80, 57],⟨areaIndex (3,4,6),true,(53523/250000)⟩⟩,
    ⟨.polynomial 33,[1, 68, 9, 79, 53],⟨areaIndex (2,4,9),true,(133269/1000000)⟩⟩, ⟨.polynomial 34,[11, 23, 10, 73, 60],⟨areaIndex (4,6,8),true,(6119/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(6119/62500)⟩, ⟨areaIndex (2,4,9),true,(133269/1000000)⟩, ⟨areaIndex (3,4,6),true,(53523/250000)⟩,
    ⟨areaIndex (2,3,4),true,(165203/1000000)⟩, ⟨areaIndex (0,2,6),true,(103803/1000000)⟩, ⟨areaIndex (0,2,8),true,(158661/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(49361/500000)⟩, ⟨areaIndex (2,3,1),true,(56611/500000)⟩, ⟨areaIndex (3,7,8),true,(186/625)⟩,
    ⟨areaIndex (3,1,6),true,(284073/1000000)⟩, ⟨areaIndex (2,7,8),true,(368793/1000000)⟩, ⟨areaIndex (2,4,8),true,(80863/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 9,[7, 73, 90, 9, 56],⟨areaIndex (2,1,6),true,(107559/500000)⟩⟩, ⟨.polynomial 35,[5, 35, 99, 87, 58],⟨areaIndex (0,6,7),true,(10449/100000)⟩⟩,
    ⟨.polynomial 36,[6, 30, 100, 23, 59],⟨areaIndex (0,6,9),true,(7103/20000)⟩⟩, ⟨.polynomial 10,[15, 81, 89, 5, 65],⟨areaIndex (4,6,7),true,(99567/1000000)⟩⟩,
    ⟨.polynomial 13,[90, 12, 14, 82, 50],⟨areaIndex (2,3,7),true,(175333/1000000)⟩⟩, ⟨.polynomial 13,[91, 13, 15, 83, 50],⟨areaIndex (6,7,8),true,(55601/250000)⟩⟩,
    ⟨.polynomial 37,[23, 0, 20, 6, 70],⟨areaIndex (4,7,8),true,(17073/125000)⟩⟩, ⟨.polynomial 38,[24, 74, 103, 0, 23],⟨areaIndex (4,8,9),true,(94509/1000000)⟩⟩,
    ⟨.polynomial 18,[106, 75, 104, 2, 24],⟨areaIndex (6,8,9),true,(97351/500000)⟩⟩, ⟨.polynomial 39,[32, 0, 105, 30, 24],⟨areaIndex (2,8,9),true,(2549/20000)⟩⟩,
    ⟨.polynomial 40,[7, 77, 106, 29, 28],⟨areaIndex (0,7,9),true,(3853/25000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[24, 23, 96, 62, 61, 60, 59],⟨areaIndex (2,6,9),true,(408847/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(408847/1000000)⟩, ⟨areaIndex (0,7,9),true,(3853/25000)⟩, ⟨areaIndex (2,8,9),true,(2549/20000)⟩,
    ⟨areaIndex (6,8,9),true,(97351/500000)⟩, ⟨areaIndex (4,8,9),true,(94509/1000000)⟩, ⟨areaIndex (4,7,8),true,(17073/125000)⟩,
    ⟨areaIndex (6,7,8),true,(55601/250000)⟩, ⟨areaIndex (2,3,7),true,(175333/1000000)⟩, ⟨areaIndex (4,6,7),true,(99567/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(7103/20000)⟩, ⟨areaIndex (0,6,7),true,(10449/100000)⟩, ⟨areaIndex (2,1,6),true,(107559/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[7, 100, 22, 63, 62, 61, 60],⟨areaIndex (2,7,9),true,(19067/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[91, 9, 7, 64, 63, 62, 61],⟨areaIndex (6,7,9),true,(130083/1000000)⟩⟩,
    ⟨.polynomial 0,[78, 12, 28],⟨areaIndex (6,7,8),false,(61821/200000)⟩⟩, ⟨.polynomial 24,[79, 111, 6],⟨areaIndex (0,6,9),false,(109441/250000)⟩⟩,
    ⟨.polynomial 41,[14, 5, 2],⟨areaIndex (0,6,9),true,(388693/1000000)⟩⟩, ⟨.polynomial 41,[1, 15, 3],⟨areaIndex (0,7,9),false,(203191/1000000)⟩⟩,
    ⟨.polynomial 25,[7, 114, 85],⟨areaIndex (0,7,8),true,(8503/25000)⟩⟩, ⟨.polynomial 26,[107, 105, 15],⟨areaIndex (2,4,6),true,(285567/1000000)⟩⟩,
    ⟨.polynomial 27,[21, 10, 12],⟨areaIndex (2,4,8),true,(88807/250000)⟩⟩, ⟨.polynomial 42,[78, 107, 15],⟨areaIndex (2,7,8),false,(247869/500000)⟩⟩,
    ⟨.polynomial 43,[10, 12, 13],⟨areaIndex (2,6,8),true,(730999/1000000)⟩⟩, ⟨.polynomial 28,[10, 13, 90],⟨areaIndex (2,7,8),true,(5139/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5139/12500)⟩, ⟨areaIndex (2,6,8),true,(730999/1000000)⟩, ⟨areaIndex (2,7,8),false,(247869/500000)⟩,
    ⟨areaIndex (2,4,8),true,(88807/250000)⟩, ⟨areaIndex (2,4,6),true,(285567/1000000)⟩, ⟨areaIndex (0,7,8),true,(8503/25000)⟩,
    ⟨areaIndex (0,7,9),false,(203191/1000000)⟩, ⟨areaIndex (0,6,9),true,(388693/1000000)⟩, ⟨areaIndex (0,6,9),false,(109441/250000)⟩,
    ⟨areaIndex (6,7,8),false,(61821/200000)⟩, ⟨areaIndex (6,7,9),true,(130083/1000000)⟩, ⟨areaIndex (2,7,9),true,(19067/100000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 44,[130, 0, 126, 117, 69],⟨areaIndex (0,2,8),true,(84123/500000)⟩⟩, ⟨.polynomial 32,[129, 2, 0, 24, 83],⟨areaIndex (0,2,6),true,(55161/500000)⟩⟩,
    ⟨.polynomial 34,[6, 50, 5, 100, 87],⟨areaIndex (4,6,8),true,(50849/500000)⟩⟩, ⟨.polynomial 35,[1, 21, 125, 113, 84],⟨areaIndex (0,6,7),true,(54909/500000)⟩⟩,
    ⟨.polynomial 45,[0, 19, 126, 14, 12],⟨areaIndex (6,7,8),true,(255067/1000000)⟩⟩, ⟨.polynomial 46,[9, 0, 115, 2, 86],⟨areaIndex (4,6,7),true,(101457/1000000)⟩⟩,
    ⟨.polynomial 47,[132, 1, 11, 116, 8],⟨areaIndex (0,6,7),true,(13957/125000)⟩⟩, ⟨.polynomial 48,[0, 98, 12, 17, 16],⟨areaIndex (0,7,9),true,(176729/1000000)⟩⟩,
    ⟨.polynomial 48,[1, 99, 13, 18, 14],⟨areaIndex (6,7,8),true,(268849/1000000)⟩⟩, ⟨.polynomial 40,[16, 100, 129, 19, 15],⟨areaIndex (6,8,9),true,(118721/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[112, 4, 1, 85, 84, 83, 82],⟨areaIndex (6,7,9),true,(28653/200000)⟩⟩, ⟨.polynomial 24,[99, 131, 1],⟨areaIndex (0,6,9),false,(24689/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(24689/62500)⟩, ⟨areaIndex (6,7,9),true,(28653/200000)⟩, ⟨areaIndex (6,8,9),true,(118721/500000)⟩,
    ⟨areaIndex (6,7,8),true,(268849/1000000)⟩, ⟨areaIndex (0,7,9),true,(176729/1000000)⟩, ⟨areaIndex (0,6,7),true,(13957/125000)⟩,
    ⟨areaIndex (4,6,7),true,(101457/1000000)⟩, ⟨areaIndex (6,7,8),true,(255067/1000000)⟩, ⟨areaIndex (0,6,7),true,(54909/500000)⟩,
    ⟨areaIndex (4,6,8),true,(50849/500000)⟩, ⟨areaIndex (0,2,6),true,(55161/500000)⟩, ⟨areaIndex (0,2,8),true,(84123/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 41,[5, 4, 1],⟨areaIndex (0,6,9),true,(8633/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(8633/20000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,6,9)) (low := (8633/20000)) (high := (24689/62500)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
