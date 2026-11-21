module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpmpppm

/-! Scalar-area row `rmpmpppm` of the six-contact BIRR proof. -/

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

namespace rmpmpppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,6),false,(12021371561063/24860297000000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (3,7,8),false,(260683245673673/480094307000000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,7,8),false,(174239288766899/214807390000000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(347/500)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (5,1,6) true ((12021371561063/24860297000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (3,7,8) false ((260683245673673/480094307000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,7,8) false ((174239288766899/214807390000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.originalDomain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,7,8) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (2,7,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,1,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (5,1,6) 7)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨2,6,7,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨1,2,4,7,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,2,4,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨7,5,1,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,2,6,7,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨9,3,6,7,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.affine (2,4,1,7))

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.affine (2,4,6,7))

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.affine (2,1,6,7))

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.affine (2,6,7,8))

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.affine (4,1,7,9))

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.affine (4,1,8,9))

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.affine (4,6,8,9))

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.affine (4,7,8,9))

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.affine (5,1,7,8))

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (1,6,8,9))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (6,7,8,9))

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.quad (4,1,9,8) [7] false)

def clause30 : Clause := [(rel30.index facts true).getD []]

def terms31 : SignedPoly := [(1,[(4,5,8)]), (1,[(3,4,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause31.Holds (areaVars W) := by
  apply signed_clause hs terms31 _ (by decide +kernel)
  simpa [terms31,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.1

def rel32 : Relation := (.fan (2,1,8) 6)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.fan (2,1,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (6,7,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨2,4,6,7,8⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨2,1,6,7,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨8,2,4,5,1⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨8,2,4,5,7⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨8,4,6,7,9⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨9,2,3,4,1⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.affine (2,3,1,6))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (2,4,8,9))

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.affine (2,1,8,9))

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (3,4,8,9))

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.affine (4,1,7,8))

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨9,2,1,6,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨9,3,4,1,6⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨9,4,6,7,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (2,1,6,8))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (2,1,6,9))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (3,1,8,9))

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (2,1,9) 6)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨8,2,3,1,6⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨8,3,4,1,6⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨9,2,4,1,6⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨6,2,1,8,9⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (2,4,1,9))

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨2,4,1,6,7⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,1,9,8) [7] false (by decide +kernel),
    clause31_holds p hs,
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 45, 30],⟨areaIndex (2,1,6),false,(3263/10000)⟩⟩, ⟨.polynomial 1,[13, 41, 27],⟨areaIndex (2,1,7),false,(154589/250000)⟩⟩,
    ⟨.polynomial 2,[11, 39, 18],⟨areaIndex (2,6,8),false,(219571/500000)⟩⟩, ⟨.polynomial 2,[12, 40, 39],⟨areaIndex (6,7,8),false,(312571/500000)⟩⟩,
    ⟨.polynomial 3,[13, 37, 18],⟨areaIndex (2,7,9),false,(312571/500000)⟩⟩, ⟨.polynomial 4,[13, 36, 27],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[14, 37, 33],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 5,[14, 34, 24],⟨areaIndex (3,1,9),false,(433419/1000000)⟩⟩,
    ⟨.polynomial 6,[12, 29, 28],⟨areaIndex (1,6,7),false,(148779/500000)⟩⟩, ⟨.polynomial 7,[46, 42, 44, 43, 4],⟨areaIndex (2,6,8),true,(58539/500000)⟩⟩,
    ⟨.polynomial 8,[52, 29, 48, 36, 15],⟨areaIndex (2,1,7),true,(88007/500000)⟩⟩, ⟨.polynomial 9,[52, 27, 48, 35, 8],⟨areaIndex (4,6,7),true,(118171/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(118171/1000000)⟩, ⟨areaIndex (2,1,7),true,(88007/500000)⟩, ⟨areaIndex (2,6,8),true,(58539/500000)⟩,
    ⟨areaIndex (1,6,7),false,(148779/500000)⟩, ⟨areaIndex (3,1,9),false,(433419/1000000)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,7,9),false,(312571/500000)⟩, ⟨areaIndex (6,7,8),false,(312571/500000)⟩,
    ⟨areaIndex (2,6,8),false,(219571/500000)⟩, ⟨areaIndex (2,1,7),false,(154589/250000)⟩, ⟨areaIndex (2,1,6),false,(3263/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[52, 31, 46, 38, 10],⟨areaIndex (4,7,8),true,(73169/500000)⟩⟩, ⟨.polynomial 11,[34, 29, 33, 32, 4],⟨areaIndex (5,7,8),true,(58133/500000)⟩⟩,
    ⟨.polynomial 12,[58, 1, 48, 46, 20],⟨areaIndex (2,4,8),true,(19083/50000)⟩⟩, ⟨.polynomial 13,[5, 29, 49, 30, 11],⟨areaIndex (2,8,9),true,(6033/50000)⟩⟩,
    ⟨.polynomial 14,[8, 9, 47, 33, 43],⟨areaIndex (4,1,9),false,(294319/500000)⟩⟩, ⟨.polynomial 15,[48, 32, 45, 39, 11],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 16,[49, 32, 45, 41, 11],⟨areaIndex (3,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 17,[47, 33, 0, 34, 13],⟨areaIndex (6,7,9),true,(67167/500000)⟩⟩,
    ⟨.polynomial 18,[45, 35, 2, 37, 13],⟨areaIndex (1,6,9),true,(126301/500000)⟩⟩, ⟨.polynomial 19,[33, 10, 47],⟨areaIndex (2,4,7),false,(360671/500000)⟩⟩,
    ⟨.polynomial 20,[63, 59, 10],⟨areaIndex (2,4,7),true,(304171/1000000)⟩⟩, ⟨.polynomial 21,[22, 60, 14],⟨areaIndex (2,1,7),false,(265429/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,1,7),false,(265429/500000)⟩, ⟨areaIndex (2,4,7),true,(304171/1000000)⟩, ⟨areaIndex (2,4,7),false,(360671/500000)⟩,
    ⟨areaIndex (1,6,9),true,(126301/500000)⟩, ⟨areaIndex (6,7,9),true,(67167/500000)⟩, ⟨areaIndex (3,7,9),true,(29567/250000)⟩,
    ⟨areaIndex (4,6,9),true,(29567/250000)⟩, ⟨areaIndex (4,1,9),false,(294319/500000)⟩, ⟨areaIndex (2,8,9),true,(6033/50000)⟩,
    ⟨areaIndex (2,4,8),true,(19083/50000)⟩, ⟨areaIndex (5,7,8),true,(58133/500000)⟩, ⟨areaIndex (4,7,8),true,(73169/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[61, 14, 33],⟨areaIndex (6,7,8),false,(75133/125000)⟩⟩, ⟨.polynomial 23,[51, 8, 43],⟨areaIndex (4,7,9),false,(201319/500000)⟩⟩,
    ⟨.polynomial 24,[9, 19, 43],⟨areaIndex (4,1,8),false,(641899/1000000)⟩⟩, ⟨.polynomial 25,[9, 49, 42],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 26,[2, 21, 42],⟨areaIndex (4,7,8),false,(455899/1000000)⟩⟩, ⟨.polynomial 27,[50, 15, 48],⟨areaIndex (5,1,8),true,(151133/500000)⟩⟩,
    ⟨.polynomial 28,[9, 47, 45],⟨areaIndex (1,6,8),true,(219301/500000)⟩⟩, ⟨.polynomial 29,[11, 46, 45],⟨areaIndex (6,7,8),true,(160167/500000)⟩⟩,
    ⟨.polynomial 30,[25],⟨areaIndex (4,1,9),true,(302739/1000000)⟩⟩, ⟨.polynomial 31,[65],⟨areaIndex (4,5,8),true,(279/1000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[80, 76, 72, 37, 36, 35, 34],⟨areaIndex (2,1,9),true,(505363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[64, 23, 3, 38, 37, 36, 35],⟨areaIndex (6,7,9),true,(32373/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(32373/200000)⟩, ⟨areaIndex (2,1,9),true,(505363/1000000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,9),true,(302739/1000000)⟩, ⟨areaIndex (6,7,8),true,(160167/500000)⟩, ⟨areaIndex (1,6,8),true,(219301/500000)⟩,
    ⟨areaIndex (5,1,8),true,(151133/500000)⟩, ⟨areaIndex (4,7,8),false,(455899/1000000)⟩, ⟨areaIndex (4,6,8),true,(76067/250000)⟩,
    ⟨areaIndex (4,1,8),false,(641899/1000000)⟩, ⟨areaIndex (4,7,9),false,(201319/500000)⟩, ⟨areaIndex (6,7,8),false,(75133/125000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[46, 75, 5],⟨areaIndex (2,6,8),false,(395583/1000000)⟩⟩, ⟨.polynomial 33,[2, 21, 54],⟨areaIndex (2,1,8),true,(719023/1000000)⟩⟩,
    ⟨.polynomial 34,[2, 53, 52],⟨areaIndex (6,7,8),true,(69573/200000)⟩⟩, ⟨.polynomial 35,[80, 73, 24, 76, 17],⟨areaIndex (2,6,8),true,(3467/25000)⟩⟩,
    ⟨.polynomial 36,[29, 0, 2, 77, 49],⟨areaIndex (2,1,6),true,(112531/1000000)⟩⟩, ⟨.polynomial 8,[83, 60, 3, 67, 14],⟨areaIndex (2,1,7),true,(102361/500000)⟩⟩,
    ⟨.polynomial 9,[83, 3, 79, 14, 5],⟨areaIndex (4,6,7),true,(153313/1000000)⟩⟩, ⟨.polynomial 10,[20, 62, 77, 69, 19],⟨areaIndex (4,7,8),true,(174867/1000000)⟩⟩,
    ⟨.polynomial 11,[65, 5, 64, 63, 35],⟨areaIndex (5,7,8),true,(137789/1000000)⟩⟩, ⟨.polynomial 12,[89, 1, 79, 77, 51],⟨areaIndex (2,4,8),true,(386547/1000000)⟩⟩,
    ⟨.polynomial 37,[0, 16, 8, 12, 57],⟨areaIndex (4,1,8),true,(14167/40000)⟩⟩, ⟨.polynomial 38,[1, 2, 81, 13, 58],⟨areaIndex (4,7,8),true,(68863/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(68863/250000)⟩, ⟨areaIndex (4,1,8),true,(14167/40000)⟩, ⟨areaIndex (2,4,8),true,(386547/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(137789/1000000)⟩, ⟨areaIndex (4,7,8),true,(174867/1000000)⟩, ⟨areaIndex (4,6,7),true,(153313/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(102361/500000)⟩, ⟨areaIndex (2,1,6),true,(112531/1000000)⟩, ⟨areaIndex (2,6,8),true,(3467/25000)⟩,
    ⟨areaIndex (6,7,8),true,(69573/200000)⟩, ⟨areaIndex (2,1,8),true,(719023/1000000)⟩, ⟨areaIndex (2,6,8),false,(395583/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 13,[8, 62, 82, 63, 23],⟨areaIndex (2,8,9),true,(32209/250000)⟩⟩, ⟨.polynomial 39,[81, 66, 76, 2, 56],⟨areaIndex (4,8,9),true,(19013/200000)⟩⟩,
    ⟨.polynomial 40,[22, 64, 2, 65, 43],⟨areaIndex (6,7,8),true,(184307/500000)⟩⟩, ⟨.polynomial 41,[94, 18, 16, 82, 43],⟨areaIndex (2,4,9),true,(43349/250000)⟩⟩,
    ⟨.polynomial 42,[97, 11, 82],⟨areaIndex (2,3,1),true,(298531/1000000)⟩⟩, ⟨.polynomial 19,[65, 11, 79],⟨areaIndex (2,4,7),false,(346317/500000)⟩⟩,
    ⟨.polynomial 20,[95, 91, 11],⟨areaIndex (2,4,7),true,(339313/1000000)⟩⟩, ⟨.polynomial 43,[3, 6, 5],⟨areaIndex (2,4,8),true,(397297/1000000)⟩⟩,
    ⟨.polynomial 44,[21, 7, 73],⟨areaIndex (2,1,8),true,(727199/1000000)⟩⟩, ⟨.polynomial 44,[67, 8, 74],⟨areaIndex (2,1,9),false,(705349/1000000)⟩⟩,
    ⟨.polynomial 22,[95, 18, 67],⟨areaIndex (6,7,8),false,(289731/500000)⟩⟩, ⟨.polynomial 45,[90, 86, 9],⟨areaIndex (3,4,8),true,(56213/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(56213/200000)⟩, ⟨areaIndex (6,7,8),false,(289731/500000)⟩, ⟨areaIndex (2,1,9),false,(705349/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(727199/1000000)⟩, ⟨areaIndex (2,4,8),true,(397297/1000000)⟩, ⟨areaIndex (2,4,7),true,(339313/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(346317/500000)⟩, ⟨areaIndex (2,3,1),true,(298531/1000000)⟩, ⟨areaIndex (2,4,9),true,(43349/250000)⟩,
    ⟨areaIndex (6,7,8),true,(184307/500000)⟩, ⟨areaIndex (4,8,9),true,(19013/200000)⟩, ⟨areaIndex (2,8,9),true,(32209/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 46,[86, 12, 79],⟨areaIndex (4,1,8),true,(115363/250000)⟩⟩, ⟨.polynomial 24,[0, 54, 78],⟨areaIndex (4,1,9),true,(408191/1000000)⟩⟩,
    ⟨.polynomial 26,[14, 55, 76],⟨areaIndex (4,7,9),true,(222191/1000000)⟩⟩, ⟨.polynomial 31,[3],⟨areaIndex (4,5,8),true,(56213/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[11, 106, 7, 67, 66, 65, 64],⟨areaIndex (2,1,9),true,(104659/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[110, 106, 25, 68, 67, 66, 65],⟨areaIndex (2,6,9),true,(52729/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[95, 23, 15, 69, 68, 67, 66],⟨areaIndex (6,7,9),true,(23077/125000)⟩⟩, ⟨.polynomial 33,[2, 18, 84],⟨areaIndex (2,1,8),true,(745131/1000000)⟩⟩,
    ⟨.polynomial 34,[1, 83, 82],⟨areaIndex (6,7,8),true,(46327/125000)⟩⟩, ⟨.polynomial 47,[16, 20, 113, 4, 79],⟨areaIndex (2,3,9),true,(9397/100000)⟩⟩,
    ⟨.polynomial 35,[111, 104, 14, 107, 16],⟨areaIndex (2,6,8),true,(4579/31250)⟩⟩, ⟨.polynomial 36,[29, 0, 3, 108, 80],⟨areaIndex (2,1,6),true,(122413/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(122413/1000000)⟩, ⟨areaIndex (2,6,8),true,(4579/31250)⟩, ⟨areaIndex (2,3,9),true,(9397/100000)⟩,
    ⟨areaIndex (6,7,8),true,(46327/125000)⟩, ⟨areaIndex (2,1,8),true,(745131/1000000)⟩, ⟨areaIndex (6,7,9),true,(23077/125000)⟩,
    ⟨areaIndex (2,6,9),true,(52729/500000)⟩, ⟨areaIndex (2,1,9),true,(104659/200000)⟩, ⟨areaIndex (4,5,8),true,(56213/200000)⟩,
    ⟨areaIndex (4,7,9),true,(222191/1000000)⟩, ⟨areaIndex (4,1,9),true,(408191/1000000)⟩, ⟨areaIndex (4,1,8),true,(115363/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 10,[17, 91, 106, 98, 43],⟨areaIndex (2,1,7),true,(52697/250000)⟩⟩, ⟨.polynomial 11,[94, 4, 93, 92, 64],⟨areaIndex (5,7,8),true,(1449/10000)⟩⟩,
    ⟨.polynomial 48,[118, 13, 6, 14, 81],⟨areaIndex (2,4,8),true,(40739/100000)⟩⟩, ⟨.polynomial 38,[0, 1, 109, 11, 86],⟨areaIndex (4,7,8),true,(283487/1000000)⟩⟩,
    ⟨.polynomial 13,[5, 90, 110, 91, 17],⟨areaIndex (2,8,9),true,(134899/1000000)⟩⟩, ⟨.polynomial 39,[17, 94, 104, 16, 84],⟨areaIndex (4,8,9),true,(55741/500000)⟩⟩,
    ⟨.polynomial 41,[8, 16, 13, 109, 70],⟨areaIndex (2,4,9),true,(40157/200000)⟩⟩, ⟨.polynomial 49,[21, 72, 0, 96, 17],⟨areaIndex (2,8,9),false,(12937/62500)⟩⟩,
    ⟨.polynomial 50,[15, 95, 14, 97, 0],⟨areaIndex (1,6,9),true,(141247/500000)⟩⟩, ⟨.polynomial 51,[112, 0, 109, 19, 73],⟨areaIndex (4,6,9),true,(74101/500000)⟩⟩,
    ⟨.polynomial 14,[113, 99, 109, 20, 75],⟨areaIndex (3,1,9),true,(159341/500000)⟩⟩, ⟨.polynomial 18,[21, 98, 1, 100, 76],⟨areaIndex (1,6,9),true,(176891/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(176891/500000)⟩, ⟨areaIndex (3,1,9),true,(159341/500000)⟩, ⟨areaIndex (4,6,9),true,(74101/500000)⟩,
    ⟨areaIndex (1,6,9),true,(141247/500000)⟩, ⟨areaIndex (2,8,9),false,(12937/62500)⟩, ⟨areaIndex (2,4,9),true,(40157/200000)⟩,
    ⟨areaIndex (4,8,9),true,(55741/500000)⟩, ⟨areaIndex (2,8,9),true,(134899/1000000)⟩, ⟨areaIndex (4,7,8),true,(283487/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(40739/100000)⟩, ⟨areaIndex (5,7,8),true,(1449/10000)⟩, ⟨areaIndex (2,1,7),true,(52697/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 52,[2, 98, 21, 99, 77],⟨areaIndex (6,7,9),true,(117757/500000)⟩⟩, ⟨.polynomial 42,[130, 13, 115],⟨areaIndex (2,3,1),true,(308413/1000000)⟩⟩,
    ⟨.polynomial 19,[98, 13, 112],⟨areaIndex (2,4,7),false,(85821/125000)⟩⟩, ⟨.polynomial 43,[8, 10, 9],⟨areaIndex (2,4,8),true,(223583/500000)⟩⟩,
    ⟨.polynomial 53,[16, 98, 17],⟨areaIndex (1,6,8),false,(164561/250000)⟩⟩, ⟨.polynomial 54,[17, 23, 5],⟨areaIndex (2,1,9),true,(581653/1000000)⟩⟩,
    ⟨.polynomial 44,[0, 13, 107],⟨areaIndex (2,1,8),true,(50597/62500)⟩⟩, ⟨.polynomial 44,[101, 14, 108],⟨areaIndex (2,1,9),false,(349643/500000)⟩⟩,
    ⟨.polynomial 22,[129, 21, 101],⟨areaIndex (6,7,8),false,(285807/500000)⟩⟩, ⟨.polynomial 45,[124, 120, 15],⟨areaIndex (3,4,8),true,(148741/500000)⟩⟩,
    ⟨.polynomial 55,[11, 121, 111],⟨areaIndex (3,1,8),true,(252341/500000)⟩⟩, ⟨.polynomial 46,[121, 19, 114],⟨areaIndex (4,1,8),true,(469487/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(469487/1000000)⟩, ⟨areaIndex (3,1,8),true,(252341/500000)⟩, ⟨areaIndex (3,4,8),true,(148741/500000)⟩,
    ⟨areaIndex (6,7,8),false,(285807/500000)⟩, ⟨areaIndex (2,1,9),false,(349643/500000)⟩, ⟨areaIndex (2,1,8),true,(50597/62500)⟩,
    ⟨areaIndex (2,1,9),true,(581653/1000000)⟩, ⟨areaIndex (1,6,8),false,(164561/250000)⟩, ⟨areaIndex (2,4,8),true,(223583/500000)⟩,
    ⟨areaIndex (2,4,7),false,(85821/125000)⟩, ⟨areaIndex (2,3,1),true,(308413/1000000)⟩, ⟨areaIndex (6,7,9),true,(117757/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 24,[0, 89, 113],⟨areaIndex (4,1,9),true,(208113/500000)⟩⟩, ⟨.polynomial 26,[21, 90, 111],⟨areaIndex (4,7,9),true,(115113/500000)⟩⟩,
    ⟨.polynomial 28,[14, 115, 113],⟨areaIndex (1,6,8),true,(269891/500000)⟩⟩, ⟨.polynomial 29,[14, 114, 113],⟨areaIndex (6,7,8),true,(210757/500000)⟩⟩,
    ⟨.polynomial 31,[6],⟨areaIndex (4,5,8),true,(148741/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[146, 142, 30, 104, 103, 102, 101],⟨areaIndex (2,6,9),true,(53799/500000)⟩⟩,
    ⟨.polynomial 32,[112, 30, 3],⟨areaIndex (2,6,8),false,(26499/100000)⟩⟩, ⟨.polynomial 56,[31, 1, 19],⟨areaIndex (2,1,9),true,(583793/1000000)⟩⟩,
    ⟨.polynomial 56,[12, 32, 2],⟨areaIndex (1,6,9),false,(18771/40000)⟩⟩, ⟨.polynomial 47,[19, 28, 149, 1, 115],⟨areaIndex (2,3,9),true,(25857/250000)⟩⟩,
    ⟨.polynomial 35,[147, 140, 18, 143, 3],⟨areaIndex (2,4,7),true,(400499/1000000)⟩⟩, ⟨.polynomial 35,[148, 141, 19, 144, 20],⟨areaIndex (2,6,8),true,(77289/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(77289/500000)⟩, ⟨areaIndex (2,4,7),true,(400499/1000000)⟩, ⟨areaIndex (2,3,9),true,(25857/250000)⟩,
    ⟨areaIndex (1,6,9),false,(18771/40000)⟩, ⟨areaIndex (2,1,9),true,(583793/1000000)⟩, ⟨areaIndex (2,6,8),false,(26499/100000)⟩,
    ⟨areaIndex (2,6,9),true,(53799/500000)⟩, ⟨areaIndex (4,5,8),true,(148741/500000)⟩, ⟨areaIndex (6,7,8),true,(210757/500000)⟩,
    ⟨areaIndex (1,6,8),true,(269891/500000)⟩, ⟨areaIndex (4,7,9),true,(115113/500000)⟩, ⟨areaIndex (4,1,9),true,(208113/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 36,[35, 0, 17, 145, 117],⟨areaIndex (2,1,6),true,(132987/1000000)⟩⟩, ⟨.polynomial 10,[2, 128, 143, 135, 80],⟨areaIndex (2,1,7),true,(223269/1000000)⟩⟩,
    ⟨.polynomial 11,[131, 10, 130, 129, 101],⟨areaIndex (5,7,8),true,(20101/125000)⟩⟩, ⟨.polynomial 48,[155, 15, 20, 17, 118],⟨areaIndex (2,4,8),true,(91857/200000)⟩⟩,
    ⟨.polynomial 57,[156, 13, 4, 17, 122],⟨areaIndex (3,6,8),true,(138281/1000000)⟩⟩, ⟨.polynomial 38,[1, 2, 147, 12, 124],⟨areaIndex (4,7,8),true,(15637/50000)⟩⟩,
    ⟨.polynomial 13,[6, 128, 148, 129, 21],⟨areaIndex (2,8,9),true,(138061/1000000)⟩⟩, ⟨.polynomial 58,[21, 16, 2, 19, 122],⟨areaIndex (4,6,8),true,(72809/200000)⟩⟩,
    ⟨.polynomial 59,[20, 131, 0, 133, 27],⟨areaIndex (4,8,9),true,(23553/200000)⟩⟩, ⟨.polynomial 41,[11, 20, 13, 148, 109],⟨areaIndex (2,4,9),true,(224591/1000000)⟩⟩,
    ⟨.polynomial 60,[0, 34, 16, 21, 26],⟨areaIndex (4,6,9),true,(44417/250000)⟩⟩, ⟨.polynomial 14,[150, 136, 146, 22, 112],⟨areaIndex (3,1,9),true,(323791/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(323791/1000000)⟩, ⟨areaIndex (4,6,9),true,(44417/250000)⟩, ⟨areaIndex (2,4,9),true,(224591/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(23553/200000)⟩, ⟨areaIndex (4,6,8),true,(72809/200000)⟩, ⟨areaIndex (2,8,9),true,(138061/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(15637/50000)⟩, ⟨areaIndex (3,6,8),true,(138281/1000000)⟩, ⟨areaIndex (2,4,8),true,(91857/200000)⟩,
    ⟨areaIndex (5,7,8),true,(20101/125000)⟩, ⟨areaIndex (2,1,7),true,(223269/1000000)⟩, ⟨areaIndex (2,1,6),true,(132987/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 18,[23, 135, 1, 137, 113],⟨areaIndex (1,6,9),true,(377627/1000000)⟩⟩, ⟨.polynomial 18,[114, 16, 2, 138, 136],⟨areaIndex (4,1,9),false,(560361/1000000)⟩⟩,
    ⟨.polynomial 52,[3, 136, 24, 137, 115],⟨areaIndex (6,7,9),true,(259359/1000000)⟩⟩, ⟨.polynomial 42,[168, 14, 153],⟨areaIndex (2,3,1),true,(318987/1000000)⟩⟩,
    ⟨.polynomial 19,[136, 14, 150],⟨areaIndex (2,4,7),false,(674087/1000000)⟩⟩, ⟨.polynomial 43,[7, 10, 8],⟨areaIndex (2,4,8),true,(480417/1000000)⟩⟩,
    ⟨.polynomial 53,[17, 136, 18],⟨areaIndex (1,6,8),false,(31981/50000)⟩⟩, ⟨.polynomial 44,[137, 12, 144],⟨areaIndex (2,1,9),false,(174031/250000)⟩⟩,
    ⟨.polynomial 45,[159, 155, 11],⟨areaIndex (3,4,8),true,(60753/200000)⟩⟩, ⟨.polynomial 55,[9, 156, 146],⟨areaIndex (3,1,8),true,(509791/1000000)⟩⟩,
    ⟨.polynomial 46,[156, 16, 149],⟨areaIndex (4,1,8),true,(24937/50000)⟩⟩, ⟨.polynomial 23,[157, 9, 149],⟨areaIndex (4,7,9),false,(374361/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(374361/1000000)⟩, ⟨areaIndex (4,1,8),true,(24937/50000)⟩, ⟨areaIndex (3,1,8),true,(509791/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(60753/200000)⟩, ⟨areaIndex (2,1,9),false,(174031/250000)⟩, ⟨areaIndex (1,6,8),false,(31981/50000)⟩,
    ⟨areaIndex (2,4,8),true,(480417/1000000)⟩, ⟨areaIndex (2,4,7),false,(674087/1000000)⟩, ⟨areaIndex (2,3,1),true,(318987/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(259359/1000000)⟩, ⟨areaIndex (4,1,9),false,(560361/1000000)⟩, ⟨areaIndex (1,6,9),true,(377627/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 24,[1, 125, 149],⟨areaIndex (4,1,9),true,(445479/1000000)⟩⟩, ⟨.polynomial 25,[14, 16, 148],⟨areaIndex (4,6,8),true,(388433/1000000)⟩⟩,
    ⟨.polynomial 26,[2, 127, 148],⟨areaIndex (4,7,8),false,(213811/500000)⟩⟩, ⟨.polynomial 28,[14, 152, 150],⟨areaIndex (1,6,8),true,(563627/1000000)⟩⟩,
    ⟨.polynomial 29,[13, 151, 150],⟨areaIndex (6,7,8),true,(445359/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[182, 178, 29, 140, 139, 138, 137],⟨areaIndex (2,6,9),true,(54897/500000)⟩⟩,
    ⟨.polynomial 32,[29, 30, 2],⟨areaIndex (2,1,8),true,(106399/125000)⟩⟩, ⟨.polynomial 32,[149, 30, 3],⟨areaIndex (2,6,8),false,(230571/1000000)⟩⟩,
    ⟨.polynomial 56,[31, 2, 19],⟨areaIndex (2,1,9),true,(77551/125000)⟩⟩, ⟨.polynomial 56,[13, 32, 3],⟨areaIndex (1,6,9),false,(453343/1000000)⟩⟩,
    ⟨.polynomial 47,[18, 27, 186, 1, 152],⟨areaIndex (2,3,9),true,(109727/1000000)⟩⟩, ⟨.polynomial 35,[184, 177, 17, 180, 3],⟨areaIndex (2,4,7),true,(14803/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(14803/31250)⟩, ⟨areaIndex (2,3,9),true,(109727/1000000)⟩, ⟨areaIndex (1,6,9),false,(453343/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(77551/125000)⟩, ⟨areaIndex (2,6,8),false,(230571/1000000)⟩, ⟨areaIndex (2,1,8),true,(106399/125000)⟩,
    ⟨areaIndex (2,6,9),true,(54897/500000)⟩, ⟨areaIndex (6,7,8),true,(445359/1000000)⟩, ⟨areaIndex (1,6,8),true,(563627/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(213811/500000)⟩, ⟨areaIndex (4,6,8),true,(388433/1000000)⟩, ⟨areaIndex (4,1,9),true,(445479/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 35,[185, 178, 18, 181, 19],⟨areaIndex (2,6,8),true,(162027/1000000)⟩⟩, ⟨.polynomial 36,[35, 0, 6, 182, 154],⟨areaIndex (2,1,6),true,(14219/100000)⟩⟩,
    ⟨.polynomial 9,[187, 9, 183, 12, 6],⟨areaIndex (4,6,7),true,(336307/1000000)⟩⟩, ⟨.polynomial 61,[1, 162, 9, 11, 5],⟨areaIndex (2,6,8),true,(20709/125000)⟩⟩,
    ⟨.polynomial 10,[4, 167, 182, 174, 13],⟨areaIndex (2,1,7),true,(3968/15625)⟩⟩, ⟨.polynomial 57,[193, 13, 1, 19, 159],⟨areaIndex (3,6,8),true,(18453/125000)⟩⟩,
    ⟨.polynomial 58,[21, 14, 0, 19, 157],⟨areaIndex (4,6,8),true,(98817/250000)⟩⟩, ⟨.polynomial 59,[20, 166, 0, 168, 24],⟨areaIndex (4,8,9),true,(129987/1000000)⟩⟩,
    ⟨.polynomial 41,[9, 19, 11, 183, 144],⟨areaIndex (2,4,9),true,(122951/500000)⟩⟩, ⟨.polynomial 49,[25, 146, 0, 170, 20],⟨areaIndex (2,8,9),false,(177219/1000000)⟩⟩,
    ⟨.polynomial 62,[1, 169, 16, 2, 0],⟨areaIndex (4,6,9),true,(8383/40000)⟩⟩, ⟨.polynomial 50,[14, 170, 17, 172, 13],⟨areaIndex (2,8,9),true,(29959/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(29959/200000)⟩, ⟨areaIndex (4,6,9),true,(8383/40000)⟩, ⟨areaIndex (2,8,9),false,(177219/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(122951/500000)⟩, ⟨areaIndex (4,8,9),true,(129987/1000000)⟩, ⟨areaIndex (4,6,8),true,(98817/250000)⟩,
    ⟨areaIndex (3,6,8),true,(18453/125000)⟩, ⟨areaIndex (2,1,7),true,(3968/15625)⟩, ⟨areaIndex (2,6,8),true,(20709/125000)⟩,
    ⟨areaIndex (4,6,7),true,(336307/1000000)⟩, ⟨areaIndex (2,1,6),true,(14219/100000)⟩, ⟨areaIndex (2,6,8),true,(162027/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 18,[23, 171, 1, 173, 149],⟨areaIndex (1,6,9),true,(83303/200000)⟩⟩, ⟨.polynomial 18,[150, 15, 2, 174, 172],⟨areaIndex (4,1,9),false,(251699/500000)⟩⟩,
    ⟨.polynomial 63,[5, 30, 0],⟨areaIndex (2,4,1),false,(47681/50000)⟩⟩, ⟨.polynomial 20,[200, 196, 12],⟨areaIndex (2,4,7),true,(522307/1000000)⟩⟩,
    ⟨.polynomial 44,[170, 4, 177],⟨areaIndex (2,1,9),false,(68439/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[206, 202, 13, 164, 163, 162, 161],⟨areaIndex (2,6,9),true,(112819/1000000)⟩⟩,
    ⟨.polynomial 1,[2, 13, 188],⟨areaIndex (2,4,1),true,(869259/1000000)⟩⟩, ⟨.polynomial 1,[4, 14, 189],⟨areaIndex (2,4,7),false,(151667/250000)⟩⟩,
    ⟨.polynomial 56,[3, 2, 7],⟨areaIndex (2,1,6),false,(9691/62500)⟩⟩, ⟨.polynomial 64,[2, 202, 206, 16, 0],⟨areaIndex (2,4,7),true,(673683/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(673683/1000000)⟩, ⟨areaIndex (2,1,6),false,(9691/62500)⟩, ⟨areaIndex (2,4,7),false,(151667/250000)⟩,
    ⟨areaIndex (2,4,1),true,(869259/1000000)⟩, ⟨areaIndex (2,6,9),true,(112819/1000000)⟩, ⟨areaIndex (2,1,9),false,(68439/100000)⟩,
    ⟨areaIndex (2,4,7),true,(522307/1000000)⟩, ⟨areaIndex (2,4,1),false,(47681/50000)⟩, ⟨areaIndex (4,1,9),false,(251699/500000)⟩,
    ⟨areaIndex (1,6,9),true,(83303/200000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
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
  have hb11 := replay_sound hs hx hrel hb10 areaSteps11_checked
  have hb12 := replay_sound hs hx hrel hb11 areaSteps12_checked
  have hb13 := replay_sound hs hx hrel hb12 areaSteps13_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (2,4,7)) (low := (673683/1000000)) (high := (151667/250000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmpmpppm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
