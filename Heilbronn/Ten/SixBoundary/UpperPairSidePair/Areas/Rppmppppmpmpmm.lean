module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmppppmpmpmm

/-! Scalar-area row `rppmppppmpmpmm` of the six-contact IIRR proof. -/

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


namespace rppmppppmpmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (0,5,9) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,4,7,8,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨5,0,2,6,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨6,0,2,5,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨6,0,3,5,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨7,0,5,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨8,0,2,4,7⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.fan (0,3,5) 6)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.fan (0,5,7) 6)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.fan (0,5,8) 6)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.fan (0,6,8) 7)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.fan (0,6,9) 7)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.fan (2,4,8) 9)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.fan (2,6,8) 7)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (4,7,8) 9)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨0,2,5,6,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨0,3,4,8,9⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨0,3,5,6,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,0,5,6,7⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def terms38 : SignedPoly := [(3,[(0,8,3)]), (5,[(0,8,4)]), (-11,[(0,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).2
  change 11*sarea (W 0) (W 8) (W 9) ≤ max (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + max (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + max (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel39 : Relation := (.fan (0,5,8) 7)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,4,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,5,8) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨0,2,5,6,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨0,3,5,6,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨5,0,2,3,6⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨5,0,2,3,7⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨5,0,2,6,7⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    clause38_holds p hs,
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[14, 42, 32],⟨areaIndex (0,2,6),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[11, 37, 21],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[10, 44, 40],⟨areaIndex (5,6,9),false,(352543/1000000)⟩⟩, ⟨.polynomial 3,[11, 44, 40],⟨areaIndex (5,7,9),false,(352543/1000000)⟩⟩,
    ⟨.polynomial 4,[8, 24, 22],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 5,[52, 45, 51, 50, 17],⟨areaIndex (0,2,8),true,(146897/1000000)⟩⟩,
    ⟨.polynomial 6,[50, 42, 49, 43, 4],⟨areaIndex (0,7,8),true,(135673/1000000)⟩⟩, ⟨.polynomial 7,[49, 38, 47, 39, 21],⟨areaIndex (5,6,8),true,(12161/62500)⟩⟩,
    ⟨.polynomial 8,[17, 4, 49, 26, 47],⟨areaIndex (5,7,8),false,(378383/1000000)⟩⟩, ⟨.polynomial 9,[51, 38, 47, 41, 6],⟨areaIndex (0,2,6),true,(147199/1000000)⟩⟩,
    ⟨.polynomial 10,[52, 33, 48, 35, 7],⟨areaIndex (0,3,6),true,(147199/1000000)⟩⟩, ⟨.polynomial 11,[52, 28, 4, 30, 2],⟨areaIndex (0,6,7),true,(101919/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(101919/1000000)⟩, ⟨areaIndex (0,3,6),true,(147199/1000000)⟩, ⟨areaIndex (0,2,6),true,(147199/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(378383/1000000)⟩, ⟨areaIndex (5,6,8),true,(12161/62500)⟩, ⟨areaIndex (0,7,8),true,(135673/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(146897/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (5,7,9),false,(352543/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(352543/1000000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩, ⟨areaIndex (0,2,6),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[6, 39, 55, 47, 19],⟨areaIndex (0,3,8),true,(162289/1000000)⟩⟩, ⟨.polynomial 13,[7, 34, 6, 46, 23],⟨areaIndex (2,7,8),true,(10867/100000)⟩⟩,
    ⟨.polynomial 14,[57, 32, 54, 34, 18],⟨areaIndex (0,8,9),true,(98067/500000)⟩⟩, ⟨.polynomial 15,[49, 35, 43, 41, 20],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 16,[42, 31, 38, 36, 21],⟨areaIndex (4,7,9),true,(279/2500)⟩⟩, ⟨.polynomial 17,[23],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[0, 5, 21, 20, 19, 18],⟨areaIndex (0,3,9),true,(154169/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[1, 62, 22, 21, 20, 19],⟨areaIndex (0,4,9),true,(299181/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[7, 30, 23, 22, 21, 20],⟨areaIndex (0,8,9),false,(285497/1000000)⟩⟩, ⟨.polynomial 0,[11, 63, 53],⟨areaIndex (0,2,5),true,(333199/1000000)⟩⟩,
    ⟨.polynomial 18,[11, 64, 47],⟨areaIndex (0,3,5),true,(333199/1000000)⟩⟩, ⟨.polynomial 1,[33, 8, 43],⟨areaIndex (0,4,9),false,(109083/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(109083/250000)⟩, ⟨areaIndex (0,3,5),true,(333199/1000000)⟩, ⟨areaIndex (0,2,5),true,(333199/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(285497/1000000)⟩, ⟨areaIndex (0,4,9),true,(299181/1000000)⟩, ⟨areaIndex (0,3,9),true,(154169/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(403/1000)⟩, ⟨areaIndex (4,7,9),true,(279/2500)⟩, ⟨areaIndex (2,4,9),true,(279/2500)⟩,
    ⟨areaIndex (0,8,9),true,(98067/500000)⟩, ⟨areaIndex (2,7,8),true,(10867/100000)⟩, ⟨areaIndex (0,3,8),true,(162289/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 19,[66, 12, 43],⟨areaIndex (0,5,7),true,(287919/1000000)⟩⟩, ⟨.polynomial 20,[34, 67, 17],⟨areaIndex (0,6,8),false,(53089/100000)⟩⟩,
    ⟨.polynomial 3,[34, 1, 63],⟨areaIndex (5,7,9),false,(42953/125000)⟩⟩, ⟨.polynomial 21,[15, 20, 44],⟨areaIndex (0,6,8),true,(10331/31250)⟩⟩,
    ⟨.polynomial 22,[16, 65, 44],⟨areaIndex (0,6,9),true,(287919/1000000)⟩⟩, ⟨.polynomial 23,[13, 57, 49],⟨areaIndex (2,4,8),true,(186/625)⟩⟩,
    ⟨.polynomial 24,[60, 16, 47],⟨areaIndex (2,6,8),true,(29467/100000)⟩⟩, ⟨.polynomial 25,[14, 51, 46],⟨areaIndex (4,7,8),true,(186/625)⟩⟩,
    ⟨.polynomial 5,[79, 72, 10, 19, 44],⟨areaIndex (0,2,8),true,(192559/1000000)⟩⟩, ⟨.polynomial 26,[80, 72, 11, 14, 45],⟨areaIndex (0,2,9),true,(188167/1000000)⟩⟩,
    ⟨.polynomial 27,[12, 5, 0, 76, 42],⟨areaIndex (0,2,6),true,(156559/1000000)⟩⟩, ⟨.polynomial 28,[17, 20, 22, 15, 45],⟨areaIndex (0,3,9),true,(175881/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175881/1000000)⟩, ⟨areaIndex (0,2,6),true,(156559/1000000)⟩, ⟨areaIndex (0,2,9),true,(188167/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(192559/1000000)⟩, ⟨areaIndex (4,7,8),true,(186/625)⟩, ⟨areaIndex (2,6,8),true,(29467/100000)⟩,
    ⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (0,6,9),true,(287919/1000000)⟩, ⟨areaIndex (0,6,8),true,(10331/31250)⟩,
    ⟨areaIndex (5,7,9),false,(42953/125000)⟩, ⟨areaIndex (0,6,8),false,(53089/100000)⟩, ⟨areaIndex (0,5,7),true,(287919/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 29,[13, 7, 0, 78, 44],⟨areaIndex (0,3,6),true,(77491/500000)⟩⟩, ⟨.polynomial 30,[80, 76, 48, 16, 46],⟨areaIndex (0,4,9),true,(162203/500000)⟩⟩,
    ⟨.polynomial 6,[82, 23, 81, 75, 14],⟨areaIndex (0,7,8),true,(189723/1000000)⟩⟩, ⟨.polynomial 8,[48, 12, 14, 57, 78],⟨areaIndex (5,7,8),false,(366669/1000000)⟩⟩,
    ⟨.polynomial 31,[82, 9, 12, 72, 39],⟨areaIndex (5,6,8),true,(104189/500000)⟩⟩, ⟨.polynomial 11,[16, 58, 2, 60, 1],⟨areaIndex (0,6,7),true,(60573/500000)⟩⟩,
    ⟨.polynomial 12,[9, 69, 85, 77, 49],⟨areaIndex (0,3,8),true,(181881/1000000)⟩⟩, ⟨.polynomial 13,[10, 11, 4, 13, 53],⟨areaIndex (2,7,8),true,(156819/1000000)⟩⟩,
    ⟨.polynomial 32,[11, 64, 29, 14, 54],⟨areaIndex (2,8,9),true,(52571/500000)⟩⟩, ⟨.polynomial 33,[2, 13, 6, 72, 55],⟨areaIndex (3,7,8),true,(73787/500000)⟩⟩,
    ⟨.polynomial 34,[3, 66, 31, 73, 56],⟨areaIndex (3,8,9),true,(19749/200000)⟩⟩, ⟨.polynomial 35,[87, 64, 8, 6, 21],⟨areaIndex (5,7,8),true,(4901/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4901/25000)⟩, ⟨areaIndex (3,8,9),true,(19749/200000)⟩, ⟨areaIndex (3,7,8),true,(73787/500000)⟩,
    ⟨areaIndex (2,8,9),true,(52571/500000)⟩, ⟨areaIndex (2,7,8),true,(156819/1000000)⟩, ⟨areaIndex (0,3,8),true,(181881/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(60573/500000)⟩, ⟨areaIndex (5,6,8),true,(104189/500000)⟩, ⟨areaIndex (5,7,8),false,(366669/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(189723/1000000)⟩, ⟨areaIndex (0,4,9),true,(162203/500000)⟩, ⟨areaIndex (0,3,6),true,(77491/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 36,[10, 66, 87, 68, 43],⟨areaIndex (0,8,9),true,(200601/1000000)⟩⟩, ⟨.polynomial 37,[11, 64, 86, 69, 28],⟨areaIndex (4,7,9),true,(135969/1000000)⟩⟩,
    ⟨.polynomial 15,[84, 70, 5, 76, 55],⟨areaIndex (2,4,9),true,(23777/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 61, 54, 53, 52, 51],⟨areaIndex (0,8,9),false,(140077/500000)⟩⟩,
    ⟨.polynomial 38,[62, 3],⟨areaIndex (0,3,8),false,(473573/1000000)⟩⟩, ⟨.polynomial 0,[18, 95, 85],⟨areaIndex (0,2,5),true,(342559/1000000)⟩⟩,
    ⟨.polynomial 18,[17, 96, 79],⟨areaIndex (0,3,5),true,(170491/500000)⟩⟩, ⟨.polynomial 1,[65, 6, 75],⟨areaIndex (0,4,9),false,(86373/200000)⟩⟩,
    ⟨.polynomial 19,[98, 14, 75],⟨areaIndex (0,5,7),true,(153573/500000)⟩⟩, ⟨.polynomial 20,[66, 99, 16],⟨areaIndex (0,6,8),false,(16159/31250)⟩⟩,
    ⟨.polynomial 39,[67, 1, 19],⟨areaIndex (5,7,8),false,(321597/1000000)⟩⟩, ⟨.polynomial 21,[17, 20, 76],⟨areaIndex (0,6,8),true,(403869/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(403869/1000000)⟩, ⟨areaIndex (5,7,8),false,(321597/1000000)⟩, ⟨areaIndex (0,6,8),false,(16159/31250)⟩,
    ⟨areaIndex (0,5,7),true,(153573/500000)⟩, ⟨areaIndex (0,4,9),false,(86373/200000)⟩, ⟨areaIndex (0,3,5),true,(170491/500000)⟩,
    ⟨areaIndex (0,2,5),true,(342559/1000000)⟩, ⟨areaIndex (0,3,8),false,(473573/1000000)⟩, ⟨areaIndex (0,8,9),false,(140077/500000)⟩,
    ⟨areaIndex (2,4,9),true,(23777/200000)⟩, ⟨areaIndex (4,7,9),true,(135969/1000000)⟩, ⟨areaIndex (0,8,9),true,(200601/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 23,[9, 15, 80],⟨areaIndex (2,4,8),true,(317027/1000000)⟩⟩, ⟨.polynomial 24,[91, 17, 78],⟨areaIndex (2,6,8),true,(342819/1000000)⟩⟩,
    ⟨.polynomial 40,[88, 15, 82],⟨areaIndex (3,4,8),true,(56949/200000)⟩⟩, ⟨.polynomial 41,[87, 17, 15],⟨areaIndex (3,5,8),true,(218307/500000)⟩⟩,
    ⟨.polynomial 25,[14, 84, 79],⟨areaIndex (4,7,8),true,(321969/1000000)⟩⟩, ⟨.polynomial 5,[112, 105, 11, 22, 77],⟨areaIndex (0,2,8),true,(1287/6250)⟩⟩,
    ⟨.polynomial 42,[12, 6, 0, 108, 75],⟨areaIndex (0,2,6),true,(12027/62500)⟩⟩, ⟨.polynomial 43,[12, 7, 24, 109, 76],⟨areaIndex (0,3,6),true,(94461/500000)⟩⟩,
    ⟨.polynomial 30,[111, 107, 79, 16, 77],⟨areaIndex (0,4,9),true,(82337/250000)⟩⟩, ⟨.polynomial 6,[113, 20, 112, 106, 13],⟨areaIndex (0,7,8),true,(192647/1000000)⟩⟩,
    ⟨.polynomial 44,[117, 6, 15, 105, 17],⟨areaIndex (2,3,5),true,(152703/1000000)⟩⟩, ⟨.polynomial 45,[16, 103, 113, 0, 85],⟨areaIndex (3,5,6),true,(3949/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(3949/40000)⟩, ⟨areaIndex (2,3,5),true,(152703/1000000)⟩, ⟨areaIndex (0,7,8),true,(192647/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(82337/250000)⟩, ⟨areaIndex (0,3,6),true,(94461/500000)⟩, ⟨areaIndex (0,2,6),true,(12027/62500)⟩,
    ⟨areaIndex (0,2,8),true,(1287/6250)⟩, ⟨areaIndex (4,7,8),true,(321969/1000000)⟩, ⟨areaIndex (3,5,8),true,(218307/500000)⟩,
    ⟨areaIndex (3,4,8),true,(56949/200000)⟩, ⟨areaIndex (2,6,8),true,(342819/1000000)⟩, ⟨areaIndex (2,4,8),true,(317027/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 31,[114, 10, 12, 104, 71],⟨areaIndex (5,6,8),true,(124423/500000)⟩⟩, ⟨.polynomial 11,[16, 90, 3, 92, 14],⟨areaIndex (0,6,7),true,(144531/1000000)⟩⟩,
    ⟨.polynomial 12,[8, 11, 117, 109, 81],⟨areaIndex (0,3,8),true,(94717/500000)⟩⟩, ⟨.polynomial 13,[9, 10, 5, 14, 85],⟨areaIndex (2,7,8),true,(7023/40000)⟩⟩,
    ⟨.polynomial 33,[1, 11, 6, 13, 86],⟨areaIndex (3,7,8),true,(79843/500000)⟩⟩, ⟨.polynomial 35,[117, 94, 7, 4, 19],⟨areaIndex (5,7,8),true,(27191/125000)⟩⟩,
    ⟨.polynomial 36,[9, 96, 117, 98, 73],⟨areaIndex (0,8,9),true,(100787/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[92, 26, 82, 81, 80, 79],⟨areaIndex (0,3,9),false,(24427/50000)⟩⟩,
    ⟨.polynomial 0,[13, 122, 112],⟨areaIndex (0,2,5),true,(5913/15625)⟩⟩, ⟨.polynomial 18,[13, 123, 9],⟨areaIndex (0,3,5),true,(380647/1000000)⟩⟩,
    ⟨.polynomial 1,[92, 3, 102],⟨areaIndex (0,4,9),false,(107723/250000)⟩⟩, ⟨.polynomial 19,[125, 9, 102],⟨areaIndex (0,5,7),true,(330531/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(330531/1000000)⟩, ⟨areaIndex (0,4,9),false,(107723/250000)⟩, ⟨areaIndex (0,3,5),true,(380647/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(5913/15625)⟩, ⟨areaIndex (0,3,9),false,(24427/50000)⟩, ⟨areaIndex (0,8,9),true,(100787/500000)⟩,
    ⟨areaIndex (5,7,8),true,(27191/125000)⟩, ⟨areaIndex (3,7,8),true,(79843/500000)⟩, ⟨areaIndex (2,7,8),true,(7023/40000)⟩,
    ⟨areaIndex (0,3,8),true,(94717/500000)⟩, ⟨areaIndex (0,6,7),true,(144531/1000000)⟩, ⟨areaIndex (5,6,8),true,(124423/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 20,[93, 126, 11],⟨areaIndex (0,6,8),false,(23831/50000)⟩⟩, ⟨.polynomial 39,[94, 1, 15],⟨areaIndex (5,7,8),false,(36911/125000)⟩⟩,
    ⟨.polynomial 21,[12, 16, 103],⟨areaIndex (0,6,8),true,(215089/500000)⟩⟩, ⟨.polynomial 21,[2, 13, 104],⟨areaIndex (0,7,8),false,(239089/1000000)⟩⟩,
    ⟨.polynomial 24,[118, 12, 105],⟨areaIndex (2,6,8),true,(14463/40000)⟩⟩, ⟨.polynomial 41,[113, 12, 11],⟨areaIndex (3,5,8),true,(235107/500000)⟩⟩,
    ⟨.polynomial 46,[10, 99, 8, 11, 129],⟨areaIndex (0,3,8),false,(232799/500000)⟩⟩, ⟨.polynomial 6,[135, 12, 134, 128, 3],⟨areaIndex (0,4,9),true,(348357/1000000)⟩⟩,
    ⟨.polynomial 6,[136, 13, 135, 129, 9],⟨areaIndex (0,7,8),true,(48323/250000)⟩⟩, ⟨.polynomial 44,[140, 3, 11, 128, 2],⟨areaIndex (2,3,5),true,(169953/1000000)⟩⟩,
    ⟨.polynomial 47,[13, 118, 10, 0, 106],⟨areaIndex (2,5,7),true,(74163/500000)⟩⟩, ⟨.polynomial 48,[137, 0, 11, 127, 109],⟨areaIndex (5,6,7),true,(1197/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(1197/12500)⟩, ⟨areaIndex (2,5,7),true,(74163/500000)⟩, ⟨areaIndex (2,3,5),true,(169953/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(48323/250000)⟩, ⟨areaIndex (0,4,9),true,(348357/1000000)⟩, ⟨areaIndex (0,3,8),false,(232799/500000)⟩,
    ⟨areaIndex (3,5,8),true,(235107/500000)⟩, ⟨areaIndex (2,6,8),true,(14463/40000)⟩, ⟨areaIndex (0,7,8),false,(239089/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(215089/500000)⟩, ⟨areaIndex (5,7,8),false,(36911/125000)⟩, ⟨areaIndex (0,6,8),false,(23831/50000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 31,[138, 7, 9, 128, 95],⟨areaIndex (5,6,8),true,(32983/125000)⟩⟩, ⟨.polynomial 11,[13, 114, 4, 1, 11],⟨areaIndex (0,6,7),true,(166783/1000000)⟩⟩,
    ⟨.polynomial 36,[6, 116, 137, 118, 93],⟨areaIndex (0,8,9),true,(102659/500000)⟩⟩, ⟨.polynomial 1,[109, 0, 119],⟨areaIndex (0,4,9),false,(106787/250000)⟩⟩,
    ⟨.polynomial 19,[142, 2, 4],⟨areaIndex (0,5,7),true,(355543/1000000)⟩⟩, ⟨.polynomial 20,[110, 143, 4],⟨areaIndex (0,6,8),false,(230801/500000)⟩⟩,
    ⟨.polynomial 21,[0, 4, 119],⟨areaIndex (0,7,8),false,(201819/1000000)⟩⟩, ⟨.polynomial 49,[146, 2, 114, 0, 112],⟨areaIndex (0,4,7),true,(114813/1000000)⟩⟩,
    ⟨.polynomial 6,[0, 5, 147, 141, 1],⟨areaIndex (0,4,9),true,(109151/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(109151/250000)⟩, ⟨areaIndex (0,4,7),true,(114813/1000000)⟩, ⟨areaIndex (0,7,8),false,(201819/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(230801/500000)⟩, ⟨areaIndex (0,5,7),true,(355543/1000000)⟩, ⟨areaIndex (0,4,9),false,(106787/250000)⟩,
    ⟨areaIndex (0,8,9),true,(102659/500000)⟩, ⟨areaIndex (0,6,7),true,(166783/1000000)⟩, ⟨areaIndex (5,6,8),true,(32983/125000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (0,4,9)) (low := (109151/250000)) (high := (106787/250000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppppmpmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
