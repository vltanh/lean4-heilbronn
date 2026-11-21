module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmppmpmm

/-! Scalar-area row `rppmppmppmpmm` of the six-contact BIRR proof. -/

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

namespace rppmppmppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩,
    ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC059 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,5,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,2,3,4,5⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨6,0,4,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨7,0,3,5,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.affine (0,2,5,6))

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.affine (0,2,5,9))

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.affine (0,3,4,8))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (0,3,8,9))

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.affine (0,4,5,9))

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.affine (0,4,6,9))

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.affine (0,4,8,9))

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.affine (0,5,6,9))

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.affine (3,5,7,8))

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.affine (3,5,7,9))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (4,5,8,9))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.fan (0,4,9) 6)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨0,2,4,6,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨0,3,4,6,9⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨2,0,5,6,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨3,0,2,1,6⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨5,0,2,3,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨5,0,2,3,9⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨5,0,2,6,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨5,0,2,6,9⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨5,0,3,6,9⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨6,0,2,3,5⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨6,0,2,4,9⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (_p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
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
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[12, 46, 28],⟨areaIndex (0,5,6),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[10, 34, 19],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[9, 36, 17],⟨areaIndex (0,5,7),false,(352543/1000000)⟩⟩, ⟨.polynomial 3,[6, 28, 21],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[4, 22, 18],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 5,[53, 42, 52, 47, 16],⟨areaIndex (0,2,8),true,(146897/1000000)⟩⟩,
    ⟨.polynomial 6,[51, 44, 0, 45, 19],⟨areaIndex (0,7,8),true,(153513/500000)⟩⟩, ⟨.polynomial 7,[54, 40, 1, 43, 15],⟨areaIndex (0,2,9),true,(7813/50000)⟩⟩,
    ⟨.polynomial 8,[49, 43, 48, 44, 7],⟨areaIndex (0,4,9),true,(81067/250000)⟩⟩, ⟨.polynomial 8,[50, 44, 49, 45, 7],⟨areaIndex (0,5,6),true,(83869/500000)⟩⟩,
    ⟨.polynomial 9,[42, 36, 41, 37, 11],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 10,[0, 31, 41, 37, 15],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (0,5,6),true,(83869/500000)⟩,
    ⟨areaIndex (0,4,9),true,(81067/250000)⟩, ⟨areaIndex (0,2,9),true,(7813/50000)⟩, ⟨areaIndex (0,7,8),true,(153513/500000)⟩,
    ⟨areaIndex (0,2,8),true,(146897/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(352543/1000000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩, ⟨areaIndex (0,5,6),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[56, 27, 48, 36, 14],⟨areaIndex (0,5,7),true,(19859/125000)⟩⟩, ⟨.polynomial 12,[0, 27, 49, 29, 21],⟨areaIndex (5,7,9),true,(96909/1000000)⟩⟩,
    ⟨.polynomial 13,[46, 36, 43, 2, 19],⟨areaIndex (3,5,1),true,(65171/500000)⟩⟩, ⟨.polynomial 14,[55, 32, 50, 36, 14],⟨areaIndex (4,6,9),true,(92981/500000)⟩⟩,
    ⟨.polynomial 15,[59, 2, 50, 40, 13],⟨areaIndex (3,7,9),true,(37573/250000)⟩⟩, ⟨.polynomial 16,[11, 43, 55, 48, 21],⟨areaIndex (0,3,8),true,(162289/1000000)⟩⟩,
    ⟨.polynomial 17,[0, 37, 11, 44, 27],⟨areaIndex (3,7,8),true,(180489/1000000)⟩⟩, ⟨.polynomial 18,[10, 33, 55, 37, 14],⟨areaIndex (0,8,9),true,(200573/1000000)⟩⟩,
    ⟨.polynomial 18,[11, 34, 56, 38, 26],⟨areaIndex (4,5,9),true,(303557/1000000)⟩⟩, ⟨.polynomial 19,[67, 11, 49],⟨areaIndex (0,2,5),true,(176869/500000)⟩⟩,
    ⟨.polynomial 20,[34, 14, 58],⟨areaIndex (2,5,9),true,(96301/250000)⟩⟩, ⟨.polynomial 21,[5, 61, 26],⟨areaIndex (0,3,4),true,(131007/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(131007/250000)⟩, ⟨areaIndex (2,5,9),true,(96301/250000)⟩, ⟨areaIndex (0,2,5),true,(176869/500000)⟩,
    ⟨areaIndex (4,5,9),true,(303557/1000000)⟩, ⟨areaIndex (0,8,9),true,(200573/1000000)⟩, ⟨areaIndex (3,7,8),true,(180489/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(162289/1000000)⟩, ⟨areaIndex (3,7,9),true,(37573/250000)⟩, ⟨areaIndex (4,6,9),true,(92981/500000)⟩,
    ⟨areaIndex (3,5,1),true,(65171/500000)⟩, ⟨areaIndex (5,7,9),true,(96909/1000000)⟩, ⟨areaIndex (0,5,7),true,(19859/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[6, 4, 20],⟨areaIndex (0,3,9),true,(216601/1000000)⟩⟩, ⟨.polynomial 23,[23, 61, 4],⟨areaIndex (0,4,5),true,(458091/1000000)⟩⟩,
    ⟨.polynomial 24,[66, 61, 10],⟨areaIndex (0,4,9),true,(185981/500000)⟩⟩, ⟨.polynomial 25,[36, 0, 45],⟨areaIndex (0,8,9),false,(32563/125000)⟩⟩,
    ⟨.polynomial 25,[37, 8, 46],⟨areaIndex (0,4,9),false,(431893/1000000)⟩⟩, ⟨.polynomial 26,[19, 36, 64],⟨areaIndex (5,6,9),false,(92761/200000)⟩⟩,
    ⟨.polynomial 27,[54, 11, 46],⟨areaIndex (3,5,8),true,(366489/1000000)⟩⟩, ⟨.polynomial 28,[55, 14, 17],⟨areaIndex (3,5,9),true,(340201/1000000)⟩⟩,
    ⟨.polynomial 29,[11, 50, 46],⟨areaIndex (4,5,8),true,(489557/1000000)⟩⟩, ⟨.polynomial 30,[4, 73, 68],⟨areaIndex (4,6,9),false,(245893/1000000)⟩⟩,
    ⟨.polynomial 5,[82, 71, 12, 16, 45],⟨areaIndex (0,2,8),true,(19797/100000)⟩⟩, ⟨.polynomial 31,[83, 71, 13, 10, 46],⟨areaIndex (0,2,9),true,(229159/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(229159/1000000)⟩, ⟨areaIndex (0,2,8),true,(19797/100000)⟩, ⟨areaIndex (4,6,9),false,(245893/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(489557/1000000)⟩, ⟨areaIndex (3,5,9),true,(340201/1000000)⟩, ⟨areaIndex (3,5,8),true,(366489/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(92761/200000)⟩, ⟨areaIndex (0,4,9),false,(431893/1000000)⟩, ⟨areaIndex (0,8,9),false,(32563/125000)⟩,
    ⟨areaIndex (0,4,9),true,(185981/500000)⟩, ⟨areaIndex (0,4,5),true,(458091/1000000)⟩, ⟨areaIndex (0,3,9),true,(216601/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[14, 74, 1, 10, 44],⟨areaIndex (0,2,4),true,(410747/1000000)⟩⟩, ⟨.polynomial 33,[0, 72, 1, 77, 8],⟨areaIndex (0,2,6),true,(137791/1000000)⟩⟩,
    ⟨.polynomial 7,[16, 18, 3, 74, 46],⟨areaIndex (0,2,9),true,(254551/1000000)⟩⟩, ⟨.polynomial 34,[15, 74, 14, 79, 10],⟨areaIndex (0,3,6),true,(3987/25000)⟩⟩,
    ⟨.polynomial 8,[14, 75, 80, 76, 11],⟨areaIndex (0,5,6),true,(248081/1000000)⟩⟩, ⟨.polynomial 8,[12, 40, 81, 77, 76],⟨areaIndex (0,4,5),false,(30097/50000)⟩⟩,
    ⟨.polynomial 35,[80, 78, 13, 50, 14],⟨areaIndex (0,4,5),true,(491917/1000000)⟩⟩, ⟨.polynomial 35,[81, 79, 1, 15, 14],⟨areaIndex (0,5,8),true,(752103/1000000)⟩⟩,
    ⟨.polynomial 36,[6, 21, 5, 72, 56],⟨areaIndex (2,6,9),true,(41259/250000)⟩⟩, ⟨.polynomial 37,[93, 68, 5, 77, 55],⟨areaIndex (2,3,6),true,(105407/1000000)⟩⟩,
    ⟨.polynomial 38,[78, 15, 77, 31, 47],⟨areaIndex (2,3,5),true,(46161/250000)⟩⟩, ⟨.polynomial 39,[25, 16, 3, 0, 58],⟨areaIndex (2,5,8),true,(54487/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(54487/125000)⟩, ⟨areaIndex (2,3,5),true,(46161/250000)⟩, ⟨areaIndex (2,3,6),true,(105407/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(41259/250000)⟩, ⟨areaIndex (0,5,8),true,(752103/1000000)⟩, ⟨areaIndex (0,4,5),true,(491917/1000000)⟩,
    ⟨areaIndex (0,4,5),false,(30097/50000)⟩, ⟨areaIndex (0,5,6),true,(248081/1000000)⟩, ⟨areaIndex (0,3,6),true,(3987/25000)⟩,
    ⟨areaIndex (0,2,9),true,(254551/1000000)⟩, ⟨areaIndex (0,2,6),true,(137791/1000000)⟩, ⟨areaIndex (0,2,4),true,(410747/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 40,[26, 16, 84, 1, 59],⟨areaIndex (2,5,9),true,(50423/125000)⟩⟩, ⟨.polynomial 41,[8, 1, 5, 77, 61],⟨areaIndex (5,6,8),true,(23933/62500)⟩⟩,
    ⟨.polynomial 42,[9, 1, 86, 78, 62],⟨areaIndex (5,6,9),true,(176983/500000)⟩⟩, ⟨.polynomial 43,[62, 21, 10, 19, 87],⟨areaIndex (3,5,6),false,(290067/1000000)⟩⟩,
    ⟨.polynomial 44,[9, 2, 11, 19, 60],⟨areaIndex (4,5,6),true,(75707/200000)⟩⟩, ⟨.polynomial 45,[13, 81, 12, 7, 1],⟨areaIndex (0,2,6),true,(141281/1000000)⟩⟩,
    ⟨.polynomial 46,[0, 1, 94, 82, 53],⟨areaIndex (2,4,6),true,(222639/1000000)⟩⟩, ⟨.polynomial 47,[95, 10, 90, 0, 21],⟨areaIndex (0,2,6),true,(146623/1000000)⟩⟩,
    ⟨.polynomial 14,[96, 5, 91, 3, 22],⟨areaIndex (0,5,6),true,(277041/1000000)⟩⟩, ⟨.polynomial 19,[1, 0, 85],⟨areaIndex (0,2,5),true,(64583/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(64583/125000)⟩, ⟨areaIndex (0,5,6),true,(277041/1000000)⟩, ⟨areaIndex (0,2,6),true,(146623/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(222639/1000000)⟩, ⟨areaIndex (0,2,6),true,(141281/1000000)⟩, ⟨areaIndex (4,5,6),true,(75707/200000)⟩,
    ⟨areaIndex (3,5,6),false,(290067/1000000)⟩, ⟨areaIndex (5,6,9),true,(176983/500000)⟩, ⟨areaIndex (5,6,8),true,(23933/62500)⟩,
    ⟨areaIndex (2,5,9),true,(50423/125000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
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
  exact false_of_endpoints (l := 0) (u := 70)
    (index := areaIndex (0,2,5)) (low := (64583/125000)) (high := (2063683/4437500)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmppmpmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
