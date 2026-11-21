module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmpppm

/-! Scalar-area row `rppmpmpppm` of the six-contact BIRR proof. -/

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

namespace rppmpmpppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (1,8,9),false,(3505826817068943/12904724294000000)⟩, ⟨areaIndex (5,1,9),false,(297140336344849/607688739109375)⟩,
    ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,6),false,(2486447/5123000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,1,7),true,(279/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (1,8,9) true ((3505826817068943/12904724294000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC049 p),
    cap_seed hs (5,1,9) true ((297140336344849/607688739109375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,6) true ((2486447/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,1) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (4,1,8) 7)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (4,1,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.fan (5,1,9) 7)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,3,5,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,3,4,6,7⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨1,0,3,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨1,2,3,4,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨6,0,2,3,5⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨6,2,3,5,1⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨7,2,3,5,1⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,2,4,1,7⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨9,4,1,7,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.affine (2,3,5,7))

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.affine (2,3,1,6))

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.affine (2,3,1,8))

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.affine (2,5,7,8))

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.affine (3,4,1,8))

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.affine (4,5,6,7))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (4,5,8,9))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (4,1,7,8))

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.affine (4,1,8,9))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (4,7,8,9))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (5,1,7,8))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (2,4,8,9))

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (2,5,1,6))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (3,5,1,7))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (4,5,1,8))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.fan (2,4,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨5,2,3,1,7⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨1,3,5,7,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.affine (4,5,1,9))

def clause52 : Clause := [(rel52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 53, 39],⟨areaIndex (0,3,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[19, 54, 35],⟨areaIndex (0,4,6),false,(223233/500000)⟩⟩,
    ⟨.polynomial 2,[19, 56, 55],⟨areaIndex (5,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 3,[17, 50, 43],⟨areaIndex (2,3,7),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[10, 37, 27],⟨areaIndex (4,7,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 5,[11, 34, 26],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 6,[11, 31, 28],⟨areaIndex (5,1,7),false,(37871/125000)⟩⟩, ⟨.polynomial 7,[58, 50, 56, 51, 15],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩,
    ⟨.polynomial 7,[59, 51, 57, 52, 23],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩, ⟨.polynomial 8,[1, 41, 57, 52, 20],⟨areaIndex (2,4,8),true,(326361/1000000)⟩⟩,
    ⟨.polynomial 8,[2, 42, 58, 53, 22],⟨areaIndex (3,4,1),true,(476613/1000000)⟩⟩, ⟨.polynomial 9,[0, 46, 54, 48, 17],⟨areaIndex (3,4,5),true,(2167/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(2167/10000)⟩, ⟨areaIndex (3,4,1),true,(476613/1000000)⟩, ⟨areaIndex (2,4,8),true,(326361/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(44673/200000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (5,1,7),false,(37871/125000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,7,8),false,(547371/1000000)⟩, ⟨areaIndex (2,3,7),false,(3263/10000)⟩,
    ⟨areaIndex (5,1,6),false,(12727/40000)⟩, ⟨areaIndex (0,4,6),false,(223233/500000)⟩, ⟨areaIndex (0,3,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[1, 41, 54, 44, 22],⟨areaIndex (4,1,9),true,(65531/200000)⟩⟩, ⟨.polynomial 11,[1, 40, 53, 49, 22],⟨areaIndex (4,5,7),true,(94983/1000000)⟩⟩,
    ⟨.polynomial 12,[69, 37, 66, 5, 30],⟨areaIndex (3,1,7),true,(107843/1000000)⟩⟩, ⟨.polynomial 13,[66, 47, 63, 6, 26],⟨areaIndex (2,1,8),true,(367147/1000000)⟩⟩,
    ⟨.polynomial 14,[49, 37, 48, 38, 10],⟨areaIndex (1,7,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 15,[73, 58, 71, 67, 16],⟨areaIndex (2,5,6),true,(27183/250000)⟩⟩,
    ⟨.polynomial 16,[0, 57, 64, 59, 15],⟨areaIndex (2,3,6),true,(11333/100000)⟩⟩, ⟨.polynomial 17,[66, 4, 64, 59, 12],⟨areaIndex (2,3,7),true,(59373/500000)⟩⟩,
    ⟨.polynomial 17,[67, 5, 65, 60, 16],⟨areaIndex (5,1,7),true,(22051/200000)⟩⟩, ⟨.polynomial 18,[70, 53, 5, 64, 33],⟨areaIndex (3,1,8),true,(256793/1000000)⟩⟩,
    ⟨.polynomial 19,[12, 5, 6, 52, 28],⟨areaIndex (2,7,8),true,(199179/1000000)⟩⟩, ⟨.polynomial 20,[55, 43, 52, 6, 18],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(14063/100000)⟩, ⟨areaIndex (2,7,8),true,(199179/1000000)⟩, ⟨areaIndex (3,1,8),true,(256793/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(22051/200000)⟩, ⟨areaIndex (2,3,7),true,(59373/500000)⟩, ⟨areaIndex (2,3,6),true,(11333/100000)⟩,
    ⟨areaIndex (2,5,6),true,(27183/250000)⟩, ⟨areaIndex (1,7,8),true,(133713/1000000)⟩, ⟨areaIndex (2,1,8),true,(367147/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(107843/1000000)⟩, ⟨areaIndex (4,5,7),true,(94983/1000000)⟩, ⟨areaIndex (4,1,9),true,(65531/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[11, 48, 53, 52, 28],⟨areaIndex (4,5,9),true,(103837/500000)⟩⟩, ⟨.polynomial 22,[12, 45, 54, 47, 29],⟨areaIndex (4,7,9),true,(144001/1000000)⟩⟩,
    ⟨.polynomial 23,[6, 73, 66],⟨areaIndex (2,3,5),true,(152373/500000)⟩⟩, ⟨.polynomial 24,[8, 73, 66],⟨areaIndex (2,3,1),true,(29933/100000)⟩⟩,
    ⟨.polynomial 25,[0, 41, 6],⟨areaIndex (2,1,8),true,(416623/1000000)⟩⟩, ⟨.polynomial 26,[76, 6, 55],⟨areaIndex (2,5,8),true,(385179/1000000)⟩⟩,
    ⟨.polynomial 27,[40, 8, 62],⟨areaIndex (3,4,1),true,(154633/250000)⟩⟩, ⟨.polynomial 27,[42, 41, 63],⟨areaIndex (3,1,8),false,(117571/200000)⟩⟩,
    ⟨.polynomial 28,[18, 63, 59],⟨areaIndex (4,5,6),true,(280983/1000000)⟩⟩, ⟨.polynomial 29,[8, 62, 57],⟨areaIndex (4,5,8),true,(196837/500000)⟩⟩,
    ⟨.polynomial 30,[67, 40, 17],⟨areaIndex (4,7,8),false,(253329/500000)⟩⟩, ⟨.polynomial 31,[41, 64, 11],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,7,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,8),true,(196837/500000)⟩,
    ⟨areaIndex (4,5,6),true,(280983/1000000)⟩, ⟨areaIndex (3,1,8),false,(117571/200000)⟩, ⟨areaIndex (3,4,1),true,(154633/250000)⟩,
    ⟨areaIndex (2,5,8),true,(385179/1000000)⟩, ⟨areaIndex (2,1,8),true,(416623/1000000)⟩, ⟨areaIndex (2,3,1),true,(29933/100000)⟩,
    ⟨areaIndex (2,3,5),true,(152373/500000)⟩, ⟨areaIndex (4,7,9),true,(144001/1000000)⟩, ⟨areaIndex (4,5,9),true,(103837/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[10, 65, 56],⟨areaIndex (4,7,8),true,(330001/1000000)⟩⟩, ⟨.polynomial 33,[16, 63, 20],⟨areaIndex (5,1,8),true,(42121/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[10, 86, 9, 41, 40, 39, 38],⟨areaIndex (2,1,9),true,(109739/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[79, 25, 65, 42, 41, 40, 39],⟨areaIndex (5,7,9),true,(4677/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[18, 46, 43, 42, 41, 40],⟨areaIndex (1,8,9),false,(65829/250000)⟩⟩, ⟨.polynomial 6,[20, 1, 63],⟨areaIndex (5,1,9),true,(59359/200000)⟩⟩,
    ⟨.polynomial 34,[15, 85, 91, 30, 57],⟨areaIndex (3,5,8),true,(45271/200000)⟩⟩, ⟨.polynomial 7,[15, 86, 92, 12, 11],⟨areaIndex (2,3,4),true,(239917/1000000)⟩⟩,
    ⟨.polynomial 7,[16, 87, 93, 13, 59],⟨areaIndex (3,1,8),true,(37941/125000)⟩⟩, ⟨.polynomial 35,[14, 83, 87, 0, 55],⟨areaIndex (3,1,9),true,(51617/200000)⟩⟩,
    ⟨.polynomial 8,[2, 78, 94, 89, 57],⟨areaIndex (2,4,8),true,(94811/250000)⟩⟩, ⟨.polynomial 36,[3, 76, 0, 89, 57],⟨areaIndex (2,4,9),true,(173303/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(173303/1000000)⟩, ⟨areaIndex (2,4,8),true,(94811/250000)⟩, ⟨areaIndex (3,1,9),true,(51617/200000)⟩,
    ⟨areaIndex (3,1,8),true,(37941/125000)⟩, ⟨areaIndex (2,3,4),true,(239917/1000000)⟩, ⟨areaIndex (3,5,8),true,(45271/200000)⟩,
    ⟨areaIndex (5,1,9),true,(59359/200000)⟩, ⟨areaIndex (1,8,9),false,(65829/250000)⟩, ⟨areaIndex (5,7,9),true,(4677/50000)⟩,
    ⟨areaIndex (2,1,9),true,(109739/250000)⟩, ⟨areaIndex (5,1,8),true,(42121/125000)⟩, ⟨areaIndex (4,7,8),true,(330001/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 37,[96, 14, 1, 85, 54],⟨areaIndex (2,4,5),true,(52579/125000)⟩⟩, ⟨.polynomial 9,[18, 15, 92, 86, 55],⟨areaIndex (3,4,5),true,(22963/62500)⟩⟩,
    ⟨.polynomial 10,[19, 79, 92, 82, 60],⟨areaIndex (4,1,9),true,(183689/500000)⟩⟩, ⟨.polynomial 38,[2, 91, 98, 1, 65],⟨areaIndex (4,5,7),true,(8941/62500)⟩⟩,
    ⟨.polynomial 39,[99, 9, 22, 92, 66],⟨areaIndex (5,7,8),true,(55507/500000)⟩⟩, ⟨.polynomial 13,[25, 85, 101, 8, 64],⟨areaIndex (2,1,8),true,(27537/62500)⟩⟩,
    ⟨.polynomial 40,[23, 76, 8, 87, 18],⟨areaIndex (3,1,7),true,(32627/200000)⟩⟩, ⟨.polynomial 14,[88, 31, 87, 77, 19],⟨areaIndex (1,7,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 15,[112, 97, 110, 37, 55],⟨areaIndex (2,5,6),true,(57337/500000)⟩⟩, ⟨.polynomial 41,[111, 91, 110, 24, 55],⟨areaIndex (5,1,6),true,(23329/200000)⟩⟩,
    ⟨.polynomial 16,[1, 97, 104, 99, 55],⟨areaIndex (2,3,6),true,(115067/1000000)⟩⟩, ⟨.polynomial 17,[106, 4, 104, 99, 55],⟨areaIndex (5,1,7),true,(63007/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(63007/500000)⟩, ⟨areaIndex (2,3,6),true,(115067/1000000)⟩, ⟨areaIndex (5,1,6),true,(23329/200000)⟩,
    ⟨areaIndex (2,5,6),true,(57337/500000)⟩, ⟨areaIndex (1,7,8),true,(155321/1000000)⟩, ⟨areaIndex (3,1,7),true,(32627/200000)⟩,
    ⟨areaIndex (2,1,8),true,(27537/62500)⟩, ⟨areaIndex (5,7,8),true,(55507/500000)⟩, ⟨areaIndex (4,5,7),true,(8941/62500)⟩,
    ⟨areaIndex (4,1,9),true,(183689/500000)⟩, ⟨areaIndex (3,4,5),true,(22963/62500)⟩, ⟨areaIndex (2,4,5),true,(52579/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 19,[13, 4, 6, 23, 66],⟨areaIndex (2,7,8),true,(278577/1000000)⟩⟩, ⟨.polynomial 42,[104, 23, 16, 27, 67],⟨areaIndex (3,5,8),true,(36391/125000)⟩⟩,
    ⟨.polynomial 20,[94, 82, 91, 6, 27],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 43,[15, 0, 24, 92, 27],⟨areaIndex (2,8,9),true,(543/4000)⟩⟩,
    ⟨.polynomial 21,[13, 88, 93, 22, 23],⟨areaIndex (4,5,9),true,(234577/1000000)⟩⟩, ⟨.polynomial 24,[6, 111, 104],⟨areaIndex (2,3,1),true,(301067/1000000)⟩⟩,
    ⟨.polynomial 44,[18, 2, 95],⟨areaIndex (2,4,8),true,(402053/1000000)⟩⟩, ⟨.polynomial 45,[10, 113, 9],⟨areaIndex (2,5,1),true,(324319/1000000)⟩⟩,
    ⟨.polynomial 26,[115, 7, 15],⟨areaIndex (2,5,8),true,(482591/1000000)⟩⟩, ⟨.polynomial 27,[79, 24, 101],⟨areaIndex (3,4,1),true,(665267/1000000)⟩⟩,
    ⟨.polynomial 46,[110, 15, 10],⟨areaIndex (3,5,1),true,(382149/1000000)⟩⟩, ⟨.polynomial 47,[78, 77, 33],⟨areaIndex (4,5,8),false,(116313/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(116313/200000)⟩, ⟨areaIndex (3,5,1),true,(382149/1000000)⟩, ⟨areaIndex (3,4,1),true,(665267/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(482591/1000000)⟩, ⟨areaIndex (2,5,1),true,(324319/1000000)⟩, ⟨areaIndex (2,4,8),true,(402053/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(301067/1000000)⟩, ⟨areaIndex (4,5,9),true,(234577/1000000)⟩, ⟨areaIndex (2,8,9),true,(543/4000)⟩,
    ⟨areaIndex (1,8,9),true,(155897/1000000)⟩, ⟨areaIndex (3,5,8),true,(36391/125000)⟩, ⟨areaIndex (2,7,8),true,(278577/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 47,[79, 38, 78],⟨areaIndex (5,1,8),false,(524859/1000000)⟩⟩, ⟨.polynomial 29,[8, 102, 97],⟨areaIndex (4,5,8),true,(420577/1000000)⟩⟩,
    ⟨.polynomial 33,[14, 21, 18],⟨areaIndex (5,1,8),true,(392349/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[31, 8, 78, 77, 76, 75],⟨areaIndex (2,4,9),true,(87541/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[116, 24, 23, 79, 78, 77, 76],⟨areaIndex (5,7,9),true,(27891/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[32, 83, 80, 79, 78, 77],⟨areaIndex (1,8,9),false,(25057/100000)⟩⟩,
    ⟨.polynomial 48,[2, 14, 107],⟨areaIndex (2,4,8),true,(50479/125000)⟩⟩, ⟨.polynomial 6,[19, 2, 101],⟨areaIndex (5,1,9),true,(165289/500000)⟩⟩,
    ⟨.polynomial 7,[14, 123, 129, 10, 95],⟨areaIndex (3,1,8),true,(12557/40000)⟩⟩, ⟨.polynomial 37,[129, 7, 2, 118, 87],⟨areaIndex (2,4,5),true,(449209/1000000)⟩⟩,
    ⟨.polynomial 9,[12, 8, 125, 119, 88],⟨areaIndex (3,4,5),true,(416901/1000000)⟩⟩, ⟨.polynomial 10,[13, 112, 125, 115, 93],⟨areaIndex (4,1,9),true,(19023/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(19023/50000)⟩, ⟨areaIndex (3,4,5),true,(416901/1000000)⟩, ⟨areaIndex (2,4,5),true,(449209/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(12557/40000)⟩, ⟨areaIndex (5,1,9),true,(165289/500000)⟩, ⟨areaIndex (2,4,8),true,(50479/125000)⟩,
    ⟨areaIndex (1,8,9),false,(25057/100000)⟩, ⟨areaIndex (5,7,9),true,(27891/250000)⟩, ⟨areaIndex (2,4,9),true,(87541/500000)⟩,
    ⟨areaIndex (5,1,8),true,(392349/1000000)⟩, ⟨areaIndex (4,5,8),true,(420577/1000000)⟩, ⟨areaIndex (5,1,8),false,(524859/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 38,[2, 124, 131, 1, 98],⟨areaIndex (4,5,7),true,(39307/250000)⟩⟩, ⟨.polynomial 49,[17, 125, 132, 14, 99],⟨areaIndex (5,1,7),true,(16031/125000)⟩⟩,
    ⟨.polynomial 39,[133, 24, 17, 126, 100],⟨areaIndex (5,7,8),true,(17557/125000)⟩⟩, ⟨.polynomial 50,[16, 31, 6, 1, 14],⟨areaIndex (3,1,7),true,(37959/200000)⟩⟩,
    ⟨.polynomial 17,[135, 0, 133, 128, 84],⟨areaIndex (5,1,7),true,(133613/1000000)⟩⟩, ⟨.polynomial 51,[121, 113, 118, 14, 17],⟨areaIndex (1,8,9),true,(173721/1000000)⟩⟩,
    ⟨.polynomial 21,[6, 114, 119, 10, 12],⟨areaIndex (4,5,9),true,(8247/31250)⟩⟩, ⟨.polynomial 52,[98, 0, 11],⟨areaIndex (4,1,9),true,(409319/1000000)⟩⟩,
    ⟨.polynomial 31,[98, 121, 2],⟨areaIndex (4,1,9),false,(9333/20000)⟩⟩, ⟨.polynomial 31,[99, 1, 122],⟨areaIndex (1,8,9),false,(57763/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[134, 9, 7, 97, 96, 95, 94],⟨areaIndex (5,7,9),true,(123459/1000000)⟩⟩, ⟨.polynomial 6,[6, 0, 117],⟨areaIndex (5,1,9),true,(43759/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(43759/125000)⟩, ⟨areaIndex (5,7,9),true,(123459/1000000)⟩, ⟨areaIndex (1,8,9),false,(57763/250000)⟩,
    ⟨areaIndex (4,1,9),false,(9333/20000)⟩, ⟨areaIndex (4,1,9),true,(409319/1000000)⟩, ⟨areaIndex (4,5,9),true,(8247/31250)⟩,
    ⟨areaIndex (1,8,9),true,(173721/1000000)⟩, ⟨areaIndex (5,1,7),true,(133613/1000000)⟩, ⟨areaIndex (3,1,7),true,(37959/200000)⟩,
    ⟨areaIndex (5,7,8),true,(17557/125000)⟩, ⟨areaIndex (5,1,7),true,(16031/125000)⟩, ⟨areaIndex (4,5,7),true,(39307/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 21,[4, 120, 125, 0, 2],⟨areaIndex (4,5,9),true,(15283/50000)⟩⟩, ⟨.polynomial 52,[0, 4, 1],⟨areaIndex (4,5,1),true,(94541/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,1),true,(94541/500000)⟩, ⟨areaIndex (4,5,9),true,(15283/50000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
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
  exact false_of_endpoints (l := 0) (u := 105)
    (index := areaIndex (4,5,1)) (low := (94541/500000)) (high := (1996715486/10783609375)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpmpppm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
