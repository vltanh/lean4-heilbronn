module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppppm

/-! Scalar-area row `rmpppppm` of the six-contact BIRR proof. -/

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

namespace rmpppppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,7,8),false,(260683245673673/480094307000000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩,
    ⟨areaIndex (2,7,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(347/500)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,7,8) false ((260683245673673/480094307000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,7,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cost_seed p.originalDomain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,7,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 7)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,4,6,7,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,2,3,5,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,2,5,7,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨5,2,4,7,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨7,2,4,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨7,2,5,1,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨8,2,6,7,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨9,4,6,7,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.affine (2,3,5,6))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (2,4,5,7))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.affine (2,4,6,7))

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.affine (2,6,7,8))

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.affine (4,5,7,8))

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.affine (4,5,7,9))

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.affine (4,5,8,9))

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (4,6,8,9))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (4,7,8,9))

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.affine (5,6,8,9))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (6,7,8,9))

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.fan (2,4,1) 7)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.fan (2,5,8) 6)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (2,5,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.fan (6,7,8) 9)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨4,2,5,1,7⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨5,2,4,6,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨9,2,6,7,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨9,3,4,5,6⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (2,4,8,9))

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.affine (2,5,6,8))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (2,5,6,9))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (2,5,8,9))

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.affine (4,5,6,7))

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨7,2,4,5,1⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨8,2,5,6,9⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨9,2,4,5,6⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨7,4,5,1,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[12, 38, 25],⟨areaIndex (2,4,7),false,(7103/10000)⟩⟩, ⟨.polynomial 0,[13, 41, 26],⟨areaIndex (2,5,7),false,(5243/10000)⟩⟩,
    ⟨.polynomial 1,[11, 38, 17],⟨areaIndex (2,6,8),false,(219571/500000)⟩⟩, ⟨.polynomial 1,[12, 39, 38],⟨areaIndex (6,7,8),false,(312571/500000)⟩⟩,
    ⟨.polynomial 2,[11, 35, 25],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 2,[12, 36, 32],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 3,[12, 33, 23],⟨areaIndex (3,5,9),false,(201267/500000)⟩⟩, ⟨.polynomial 4,[11, 32, 26],⟨areaIndex (4,7,8),false,(23607/50000)⟩⟩,
    ⟨.polynomial 5,[50, 44, 49, 46, 7],⟨areaIndex (2,5,6),true,(51521/500000)⟩⟩, ⟨.polynomial 6,[50, 43, 48, 45, 8],⟨areaIndex (2,6,8),true,(25479/200000)⟩⟩,
    ⟨.polynomial 7,[57, 42, 54, 43, 16],⟨areaIndex (2,3,4),true,(3527/20000)⟩⟩, ⟨.polynomial 8,[0, 35, 53, 42, 19],⟨areaIndex (2,4,9),true,(132949/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(132949/1000000)⟩, ⟨areaIndex (2,3,4),true,(3527/20000)⟩, ⟨areaIndex (2,6,8),true,(25479/200000)⟩,
    ⟨areaIndex (2,5,6),true,(51521/500000)⟩, ⟨areaIndex (4,7,8),false,(23607/50000)⟩, ⟨areaIndex (3,5,9),false,(201267/500000)⟩,
    ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (6,7,8),false,(312571/500000)⟩,
    ⟨areaIndex (2,6,8),false,(219571/500000)⟩, ⟨areaIndex (2,5,7),false,(5243/10000)⟩, ⟨areaIndex (2,4,7),false,(7103/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 9,[52, 36, 0, 37, 24],⟨areaIndex (4,7,9),true,(100641/1000000)⟩⟩, ⟨.polynomial 10,[55, 32, 50, 38, 17],⟨areaIndex (2,5,7),true,(98067/500000)⟩⟩,
    ⟨.polynomial 11,[55, 29, 50, 36, 11],⟨areaIndex (4,6,7),true,(118171/1000000)⟩⟩, ⟨.polynomial 12,[55, 34, 49, 40, 13],⟨areaIndex (4,7,8),true,(17259/100000)⟩⟩,
    ⟨.polynomial 13,[56, 32, 50, 39, 8],⟨areaIndex (2,1,7),true,(191657/1000000)⟩⟩, ⟨.polynomial 14,[0, 36, 51, 37, 15],⟨areaIndex (1,7,8),true,(157097/1000000)⟩⟩,
    ⟨.polynomial 15,[62, 2, 52, 50, 23],⟨areaIndex (2,4,8),true,(386157/1000000)⟩⟩, ⟨.polynomial 16,[9, 32, 53, 33, 15],⟨areaIndex (2,8,9),true,(24439/200000)⟩⟩,
    ⟨.polynomial 17,[13, 14, 51, 37, 47],⟨areaIndex (4,5,9),false,(108013/200000)⟩⟩, ⟨.polynomial 18,[52, 35, 49, 42, 16],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 19,[46, 36, 0, 39, 16],⟨areaIndex (5,6,9),true,(126301/500000)⟩⟩, ⟨.polynomial 20,[1, 36, 10, 37, 17],⟨areaIndex (6,7,9),true,(139193/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(139193/1000000)⟩, ⟨areaIndex (5,6,9),true,(126301/500000)⟩, ⟨areaIndex (4,6,9),true,(29567/250000)⟩,
    ⟨areaIndex (4,5,9),false,(108013/200000)⟩, ⟨areaIndex (2,8,9),true,(24439/200000)⟩, ⟨areaIndex (2,4,8),true,(386157/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(157097/1000000)⟩, ⟨areaIndex (2,1,7),true,(191657/1000000)⟩, ⟨areaIndex (4,7,8),true,(17259/100000)⟩,
    ⟨areaIndex (4,6,7),true,(118171/1000000)⟩, ⟨areaIndex (2,5,7),true,(98067/500000)⟩, ⟨areaIndex (4,7,9),true,(100641/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[70, 15, 54],⟨areaIndex (2,3,5),true,(144521/500000)⟩⟩, ⟨.polynomial 22,[37, 11, 50],⟨areaIndex (2,4,7),false,(303583/500000)⟩⟩,
    ⟨.polynomial 23,[67, 62, 11],⟨areaIndex (2,4,7),true,(304171/1000000)⟩⟩, ⟨.polynomial 24,[63, 17, 36],⟨areaIndex (6,7,8),false,(590747/1000000)⟩⟩,
    ⟨.polynomial 25,[53, 12, 47],⟨areaIndex (4,5,8),true,(35859/100000)⟩⟩, ⟨.polynomial 26,[54, 8, 47],⟨areaIndex (4,7,9),false,(70813/200000)⟩⟩,
    ⟨.polynomial 27,[9, 24, 47],⟨areaIndex (4,5,8),false,(296663/500000)⟩⟩, ⟨.polynomial 27,[2, 25, 48],⟨areaIndex (4,5,9),true,(305329/1000000)⟩⟩,
    ⟨.polynomial 28,[10, 53, 46],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩, ⟨.polynomial 29,[3, 27, 46],⟨areaIndex (4,7,8),false,(203663/500000)⟩⟩,
    ⟨.polynomial 30,[11, 51, 48],⟨areaIndex (5,6,8),true,(219301/500000)⟩⟩, ⟨.polynomial 31,[11, 49, 48],⟨areaIndex (6,7,8),true,(325193/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(325193/1000000)⟩, ⟨areaIndex (5,6,8),true,(219301/500000)⟩, ⟨areaIndex (4,7,8),false,(203663/500000)⟩,
    ⟨areaIndex (4,6,8),true,(76067/250000)⟩, ⟨areaIndex (4,5,9),true,(305329/1000000)⟩, ⟨areaIndex (4,5,8),false,(296663/500000)⟩,
    ⟨areaIndex (4,7,9),false,(70813/200000)⟩, ⟨areaIndex (4,5,8),true,(35859/100000)⟩, ⟨areaIndex (6,7,8),false,(590747/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(304171/1000000)⟩, ⟨areaIndex (2,4,7),false,(303583/500000)⟩, ⟨areaIndex (2,3,5),true,(144521/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[11, 78, 73, 39, 38, 37, 36],⟨areaIndex (2,5,9),true,(63741/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[83, 78, 27, 40, 39, 38, 37],⟨areaIndex (2,6,9),true,(5119/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[83, 11, 72, 41, 40, 39, 38],⟨areaIndex (2,7,9),true,(199523/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[68, 24, 3, 42, 41, 40, 39],⟨areaIndex (6,7,9),true,(16319/100000)⟩⟩,
    ⟨.polynomial 0,[52, 13, 65],⟨areaIndex (2,5,7),false,(499129/1000000)⟩⟩, ⟨.polynomial 32,[52, 14, 64],⟨areaIndex (2,1,7),false,(118637/200000)⟩⟩,
    ⟨.polynomial 33,[52, 33, 7],⟨areaIndex (2,6,8),false,(11083/31250)⟩⟩, ⟨.polynomial 34,[6, 23, 60],⟨areaIndex (2,5,8),true,(725123/1000000)⟩⟩,
    ⟨.polynomial 35,[4, 58, 57],⟨areaIndex (6,7,8),true,(34919/100000)⟩⟩, ⟨.polynomial 5,[87, 81, 86, 31, 19],⟨areaIndex (2,5,6),true,(68171/500000)⟩⟩,
    ⟨.polynomial 6,[87, 80, 27, 82, 20],⟨areaIndex (2,6,8),true,(20681/125000)⟩⟩, ⟨.polynomial 36,[89, 70, 20, 73, 58],⟨areaIndex (4,5,7),true,(93733/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(93733/1000000)⟩, ⟨areaIndex (2,6,8),true,(20681/125000)⟩, ⟨areaIndex (2,5,6),true,(68171/500000)⟩,
    ⟨areaIndex (6,7,8),true,(34919/100000)⟩, ⟨areaIndex (2,5,8),true,(725123/1000000)⟩, ⟨areaIndex (2,6,8),false,(11083/31250)⟩,
    ⟨areaIndex (2,1,7),false,(118637/200000)⟩, ⟨areaIndex (2,5,7),false,(499129/1000000)⟩, ⟨areaIndex (6,7,9),true,(16319/100000)⟩,
    ⟨areaIndex (2,7,9),true,(199523/500000)⟩, ⟨areaIndex (2,6,9),true,(5119/50000)⟩, ⟨areaIndex (2,5,9),true,(63741/125000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 37,[90, 13, 2, 19, 58],⟨areaIndex (4,5,6),true,(197077/500000)⟩⟩, ⟨.polynomial 38,[0, 68, 1, 14, 18],⟨areaIndex (5,6,7),true,(13107/100000)⟩⟩,
    ⟨.polynomial 11,[91, 5, 86, 17, 7],⟨areaIndex (4,6,7),true,(171353/1000000)⟩⟩, ⟨.polynomial 12,[24, 70, 85, 3, 17],⟨areaIndex (2,5,7),true,(229149/1000000)⟩⟩,
    ⟨.polynomial 13,[25, 34, 86, 75, 18],⟨areaIndex (2,1,7),true,(55153/200000)⟩⟩, ⟨.polynomial 13,[26, 35, 87, 76, 11],⟨areaIndex (4,7,8),true,(189361/1000000)⟩⟩,
    ⟨.polynomial 14,[1, 73, 88, 74, 13],⟨areaIndex (1,7,8),true,(180691/1000000)⟩⟩, ⟨.polynomial 39,[99, 26, 11, 87, 61],⟨areaIndex (2,4,8),true,(80083/200000)⟩⟩,
    ⟨.polynomial 40,[66, 50, 0, 73, 27],⟨areaIndex (2,8,9),false,(130867/500000)⟩⟩, ⟨.polynomial 16,[10, 70, 91, 71, 29],⟨areaIndex (2,8,9),true,(135301/1000000)⟩⟩,
    ⟨.polynomial 41,[90, 75, 85, 29, 64],⟨areaIndex (4,8,9),true,(100751/1000000)⟩⟩, ⟨.polynomial 42,[102, 27, 22, 90, 52],⟨areaIndex (2,4,9),true,(94177/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(94177/500000)⟩, ⟨areaIndex (4,8,9),true,(100751/1000000)⟩, ⟨areaIndex (2,8,9),true,(135301/1000000)⟩,
    ⟨areaIndex (2,8,9),false,(130867/500000)⟩, ⟨areaIndex (2,4,8),true,(80083/200000)⟩, ⟨areaIndex (1,7,8),true,(180691/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(189361/1000000)⟩, ⟨areaIndex (2,1,7),true,(55153/200000)⟩, ⟨areaIndex (2,5,7),true,(229149/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(171353/1000000)⟩, ⟨areaIndex (5,6,7),true,(13107/100000)⟩, ⟨areaIndex (4,5,6),true,(197077/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 43,[22, 73, 21, 74, 3],⟨areaIndex (6,7,9),true,(178167/1000000)⟩⟩, ⟨.polynomial 44,[92, 38, 89, 29, 54],⟨areaIndex (4,6,9),true,(64451/500000)⟩⟩,
    ⟨.polynomial 19,[30, 76, 0, 79, 56],⟨areaIndex (5,6,9),true,(55221/200000)⟩⟩, ⟨.polynomial 21,[109, 17, 93],⟨areaIndex (2,3,5),true,(161171/500000)⟩⟩,
    ⟨.polynomial 22,[76, 12, 16],⟨areaIndex (2,4,7),false,(286709/500000)⟩⟩, ⟨.polynomial 23,[106, 101, 14],⟨areaIndex (2,4,7),true,(357353/1000000)⟩⟩,
    ⟨.polynomial 45,[6, 8, 7],⟨areaIndex (2,4,8),true,(212203/500000)⟩⟩, ⟨.polynomial 46,[21, 77, 20],⟨areaIndex (5,6,8),false,(59451/100000)⟩⟩,
    ⟨.polynomial 47,[22, 30, 5],⟨areaIndex (2,5,9),true,(514827/1000000)⟩⟩, ⟨.polynomial 48,[0, 11, 86],⟨areaIndex (2,5,8),true,(92891/125000)⟩⟩,
    ⟨.polynomial 48,[80, 12, 87],⟨areaIndex (2,5,9),false,(667999/1000000)⟩⟩, ⟨.polynomial 49,[23, 20, 21],⟨areaIndex (4,5,6),true,(99039/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(99039/250000)⟩, ⟨areaIndex (2,5,9),false,(667999/1000000)⟩, ⟨areaIndex (2,5,8),true,(92891/125000)⟩,
    ⟨areaIndex (2,5,9),true,(514827/1000000)⟩, ⟨areaIndex (5,6,8),false,(59451/100000)⟩, ⟨areaIndex (2,4,8),true,(212203/500000)⟩,
    ⟨areaIndex (2,4,7),true,(357353/1000000)⟩, ⟨areaIndex (2,4,7),false,(286709/500000)⟩, ⟨areaIndex (2,3,5),true,(161171/500000)⟩,
    ⟨areaIndex (5,6,9),true,(55221/200000)⟩, ⟨areaIndex (4,6,9),true,(64451/500000)⟩, ⟨areaIndex (6,7,9),true,(178167/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 25,[24, 41, 91],⟨areaIndex (4,7,8),false,(406593/1000000)⟩⟩, ⟨.polynomial 25,[25, 19, 92],⟨areaIndex (4,5,8),true,(188047/500000)⟩⟩,
    ⟨.polynomial 27,[0, 68, 91],⟨areaIndex (4,5,9),true,(322833/1000000)⟩⟩, ⟨.polynomial 28,[13, 16, 89],⟨areaIndex (4,6,8),true,(322653/1000000)⟩⟩,
    ⟨.polynomial 30,[13, 93, 90],⟨areaIndex (5,6,8),true,(92421/200000)⟩⟩, ⟨.polynomial 30,[9, 94, 91],⟨areaIndex (5,6,9),false,(40851/100000)⟩⟩,
    ⟨.polynomial 31,[17, 92, 91],⟨areaIndex (6,7,8),true,(364167/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[15, 121, 9, 82, 81, 80, 79],⟨areaIndex (2,5,9),true,(538463/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[126, 121, 33, 83, 82, 81, 80],⟨areaIndex (2,6,9),true,(56379/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[111, 9, 4, 84, 83, 82, 81],⟨areaIndex (5,6,9),true,(276343/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[111, 31, 3, 85, 84, 83, 82],⟨areaIndex (6,7,9),true,(188323/1000000)⟩⟩, ⟨.polynomial 0,[95, 17, 35],⟨areaIndex (2,5,7),false,(222607/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(222607/500000)⟩, ⟨areaIndex (6,7,9),true,(188323/1000000)⟩, ⟨areaIndex (5,6,9),true,(276343/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(56379/500000)⟩, ⟨areaIndex (2,5,9),true,(538463/1000000)⟩, ⟨areaIndex (6,7,8),true,(364167/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(40851/100000)⟩, ⟨areaIndex (5,6,8),true,(92421/200000)⟩, ⟨areaIndex (4,6,8),true,(322653/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(322833/1000000)⟩, ⟨areaIndex (4,5,8),true,(188047/500000)⟩, ⟨areaIndex (4,7,8),false,(406593/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 32,[95, 18, 107],⟨areaIndex (2,1,7),false,(540003/1000000)⟩⟩, ⟨.polynomial 33,[95, 39, 8],⟨areaIndex (2,6,8),false,(297853/1000000)⟩⟩,
    ⟨.polynomial 34,[6, 28, 103],⟨areaIndex (2,5,8),true,(191691/250000)⟩⟩, ⟨.polynomial 35,[4, 101, 100],⟨areaIndex (6,7,8),true,(374323/1000000)⟩⟩,
    ⟨.polynomial 50,[24, 30, 132, 8, 98],⟨areaIndex (2,3,9),true,(10453/100000)⟩⟩, ⟨.polynomial 5,[131, 125, 130, 37, 24],⟨areaIndex (2,5,6),true,(149721/1000000)⟩⟩,
    ⟨.polynomial 6,[131, 124, 23, 126, 25],⟨areaIndex (2,6,8),true,(181389/1000000)⟩⟩, ⟨.polynomial 36,[133, 114, 25, 117, 102],⟨areaIndex (4,5,7),true,(98727/1000000)⟩⟩,
    ⟨.polynomial 10,[134, 111, 5, 0, 61],⟨areaIndex (2,5,7),true,(118183/500000)⟩⟩, ⟨.polynomial 11,[134, 5, 129, 17, 7],⟨areaIndex (4,6,7),true,(217619/1000000)⟩⟩,
    ⟨.polynomial 51,[28, 114, 1, 117, 9],⟨areaIndex (4,5,7),true,(102251/1000000)⟩⟩, ⟨.polynomial 12,[29, 114, 129, 0, 22],⟨areaIndex (2,5,7),true,(128133/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(128133/500000)⟩, ⟨areaIndex (4,5,7),true,(102251/1000000)⟩, ⟨areaIndex (4,6,7),true,(217619/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(118183/500000)⟩, ⟨areaIndex (4,5,7),true,(98727/1000000)⟩, ⟨areaIndex (2,6,8),true,(181389/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(149721/1000000)⟩, ⟨areaIndex (2,3,9),true,(10453/100000)⟩, ⟨areaIndex (6,7,8),true,(374323/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(191691/250000)⟩, ⟨areaIndex (2,6,8),false,(297853/1000000)⟩, ⟨areaIndex (2,1,7),false,(540003/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 13,[30, 41, 130, 119, 23],⟨areaIndex (2,1,7),true,(317547/1000000)⟩⟩, ⟨.polynomial 14,[0, 116, 131, 117, 13],⟨areaIndex (1,7,8),true,(2113/10000)⟩⟩,
    ⟨.polynomial 52,[11, 112, 7, 115, 30],⟨areaIndex (2,8,9),true,(927/6250)⟩⟩, ⟨.polynomial 53,[25, 113, 23, 116, 31],⟨areaIndex (4,8,9),true,(21861/200000)⟩⟩,
    ⟨.polynomial 42,[11, 25, 20, 131, 93],⟨areaIndex (2,4,9),true,(208237/1000000)⟩⟩, ⟨.polynomial 54,[0, 19, 20, 26, 30],⟨areaIndex (4,6,9),true,(140639/1000000)⟩⟩,
    ⟨.polynomial 19,[27, 116, 0, 119, 96],⟨areaIndex (5,6,9),true,(147349/500000)⟩⟩, ⟨.polynomial 19,[97, 25, 1, 120, 117],⟨areaIndex (4,5,9),false,(20073/40000)⟩⟩,
    ⟨.polynomial 23,[145, 140, 10],⟨areaIndex (2,4,7),true,(403619/1000000)⟩⟩, ⟨.polynomial 45,[4, 6, 5],⟨areaIndex (2,4,8),true,(232931/500000)⟩⟩,
    ⟨.polynomial 26,[11, 2, 124],⟨areaIndex (4,7,9),false,(153287/500000)⟩⟩, ⟨.polynomial 27,[3, 101, 124],⟨areaIndex (4,5,8),false,(277543/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(277543/500000)⟩, ⟨areaIndex (4,7,9),false,(153287/500000)⟩, ⟨areaIndex (2,4,8),true,(232931/500000)⟩,
    ⟨areaIndex (2,4,7),true,(403619/1000000)⟩, ⟨areaIndex (4,5,9),false,(20073/40000)⟩, ⟨areaIndex (5,6,9),true,(147349/500000)⟩,
    ⟨areaIndex (4,6,9),true,(140639/1000000)⟩, ⟨areaIndex (2,4,9),true,(208237/1000000)⟩, ⟨areaIndex (4,8,9),true,(21861/200000)⟩,
    ⟨areaIndex (2,8,9),true,(927/6250)⟩, ⟨areaIndex (1,7,8),true,(2113/10000)⟩, ⟨areaIndex (2,1,7),true,(317547/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 29,[1, 102, 121],⟨areaIndex (4,7,8),false,(71967/200000)⟩⟩, ⟨.polynomial 30,[6, 126, 123],⟨areaIndex (5,6,8),true,(240349/500000)⟩⟩,
    ⟨.polynomial 0,[5, 14, 15],⟨areaIndex (2,4,5),true,(95267/125000)⟩⟩, ⟨.polynomial 0,[123, 6, 16],⟨areaIndex (2,5,7),false,(39043/100000)⟩⟩,
    ⟨.polynomial 32,[123, 7, 135],⟨areaIndex (2,1,7),false,(493737/1000000)⟩⟩, ⟨.polynomial 33,[23, 22, 3],⟨areaIndex (2,5,8),true,(25369/31250)⟩⟩,
    ⟨.polynomial 33,[124, 24, 4],⟨areaIndex (2,6,8),false,(265881/1000000)⟩⟩, ⟨.polynomial 6,[156, 149, 9, 151, 0],⟨areaIndex (2,4,7),true,(405697/1000000)⟩⟩,
    ⟨.polynomial 36,[5, 139, 0, 142, 127],⟨areaIndex (4,5,7),true,(54833/500000)⟩⟩, ⟨.polynomial 10,[6, 136, 3, 0, 9],⟨areaIndex (2,5,7),true,(144037/500000)⟩⟩,
    ⟨.polynomial 51,[2, 138, 0, 141, 5],⟨areaIndex (4,5,7),true,(65339/500000)⟩⟩, ⟨.polynomial 12,[3, 138, 153, 0, 7],⟨areaIndex (4,7,8),true,(8223/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(8223/25000)⟩, ⟨areaIndex (4,5,7),true,(65339/500000)⟩, ⟨areaIndex (2,5,7),true,(144037/500000)⟩,
    ⟨areaIndex (4,5,7),true,(54833/500000)⟩, ⟨areaIndex (2,4,7),true,(405697/1000000)⟩, ⟨areaIndex (2,6,8),false,(265881/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(25369/31250)⟩, ⟨areaIndex (2,1,7),false,(493737/1000000)⟩, ⟨areaIndex (2,5,7),false,(39043/100000)⟩,
    ⟨areaIndex (2,4,5),true,(95267/125000)⟩, ⟨areaIndex (5,6,8),true,(240349/500000)⟩, ⟨areaIndex (4,7,8),false,(71967/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 13,[4, 22, 154, 143, 11],⟨areaIndex (2,1,7),true,(104399/250000)⟩⟩, ⟨.polynomial 13,[8, 12, 155, 144, 5],⟨areaIndex (1,7,8),false,(139417/500000)⟩⟩,
    ⟨.polynomial 14,[1, 141, 156, 142, 0],⟨areaIndex (2,5,7),true,(5793/15625)⟩⟩, ⟨.polynomial 55,[146, 142, 3, 143, 1],⟨areaIndex (4,5,7),true,(140723/1000000)⟩⟩,
    ⟨.polynomial 22,[8, 1, 0],⟨areaIndex (2,4,5),true,(229293/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(229293/250000)⟩, ⟨areaIndex (4,5,7),true,(140723/1000000)⟩, ⟨areaIndex (2,5,7),true,(5793/15625)⟩,
    ⟨areaIndex (1,7,8),false,(139417/500000)⟩, ⟨areaIndex (2,1,7),true,(104399/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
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
  have hb4 := replay_sound hs hx hrel hb3 areaSteps4_checked
  have hb5 := replay_sound hs hx hrel hb4 areaSteps5_checked
  have hb6 := replay_sound hs hx hrel hb5 areaSteps6_checked
  have hb7 := replay_sound hs hx hrel hb6 areaSteps7_checked
  have hb8 := replay_sound hs hx hrel hb7 areaSteps8_checked
  have hb9 := replay_sound hs hx hrel hb8 areaSteps9_checked
  have hb10 := replay_sound hs hx hrel hb9 areaSteps10_checked
  exact false_of_endpoints (l := 0) (u := 137)
    (index := areaIndex (2,4,5)) (low := (229293/250000)) (high := (8963/10000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpppppm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
