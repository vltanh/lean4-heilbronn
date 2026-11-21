module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmppppmpmm

/-! Scalar-area row `rppmppppmpmm` of the six-contact IIRR proof. -/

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


namespace rppmppppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,3,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (2,5,9) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨5,2,7,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨6,2,3,5,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.quad (3,8,9,6) [7] false)

def clause15 : Clause := [(rel15.index facts true).getD []]

def terms16 : SignedPoly := [(3,[(2,8,3)]), (5,[(2,8,4)]), (-11,[(2,8,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply signed_clause hs terms16 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 8)).2
  change 11*sarea (W 2) (W 8) (W 9) ≤ max (3*sarea (W 2) (W 8) (W 3)) (5*sarea (W 2) (W 8) (W 3)) + max (3*sarea (W 2) (W 8) (W 4)) (5*sarea (W 2) (W 8) (W 4)) + max (3*sarea (W 2) (W 8) (W 8)) (5*sarea (W 2) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 8) (W 3) ≤ 3*sarea (W 2) (W 8) (W 3) := by
    have hd : sarea (W 2) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 8) (W 4) ≤ 5*sarea (W 2) (W 8) (W 4) := by
    have hd : 0 < sarea (W 2) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (2,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel17 : Relation := (.fan (2,5,8) 6)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.fan (2,6,9) 7)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.fan (4,7,8) 9)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨2,4,5,7,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,2,5,6,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def terms27 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply signed_clause hs terms27 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 9)).2
  change 11*sarea (W 2) (W 9) (W 9) ≤ max (3*sarea (W 2) (W 9) (W 3)) (5*sarea (W 2) (W 9) (W 3)) + max (3*sarea (W 2) (W 9) (W 4)) (5*sarea (W 2) (W 9) (W 4)) + max (3*sarea (W 2) (W 9) (W 8)) (5*sarea (W 2) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 9) (W 3) ≤ 3*sarea (W 2) (W 9) (W 3) := by
    have hd : sarea (W 2) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 9) (W 4) ≤ 5*sarea (W 2) (W 9) (W 4) := by
    have hd : 0 < sarea (W 2) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (2,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 2) (W 9) (W 8) ≤ 3*sarea (W 2) (W 9) (W 8) := by
    have hd : sarea (W 2) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (2,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel28 : Relation := (.fan (2,4,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (2,5,7) 6)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (2,6,8) 7)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (3,5,8) 7)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.fan (3,6,8) 7)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨2,3,5,6,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨6,2,3,5,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (2,5,8) 7)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (3,4,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨5,2,4,7,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨8,2,3,6,7⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel),
    clause16_holds p hs,
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    clause27_holds p hs,
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[12, 37, 27],⟨areaIndex (2,3,6),false,(3263/10000)⟩⟩, ⟨.polynomial 1,[12, 39, 37],⟨areaIndex (4,5,7),false,(5243/10000)⟩⟩,
    ⟨.polynomial 2,[10, 39, 34],⟨areaIndex (5,6,9),false,(419573/1000000)⟩⟩, ⟨.polynomial 3,[11, 39, 34],⟨areaIndex (5,7,9),false,(419573/1000000)⟩⟩,
    ⟨.polynomial 4,[8, 23, 20],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 5,[47, 35, 45, 39, 14],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 6,[43, 31, 41, 33, 18],⟨areaIndex (5,6,8),true,(22079/125000)⟩⟩, ⟨.polynomial 7,[16, 3, 43, 23, 41],⟨areaIndex (5,7,8),false,(504491/1000000)⟩⟩,
    ⟨.polynomial 8,[45, 31, 40, 35, 5],⟨areaIndex (2,3,6),true,(61841/500000)⟩⟩, ⟨.polynomial 9,[47, 26, 45, 29, 7],⟨areaIndex (2,7,8),true,(82481/500000)⟩⟩,
    ⟨.polynomial 10,[50, 31, 45, 39, 16],⟨areaIndex (2,4,8),true,(145963/500000)⟩⟩, ⟨.polynomial 10,[51, 32, 46, 40, 21],⟨areaIndex (3,5,8),true,(168841/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(168841/500000)⟩, ⟨areaIndex (2,4,8),true,(145963/500000)⟩, ⟨areaIndex (2,7,8),true,(82481/500000)⟩,
    ⟨areaIndex (2,3,6),true,(61841/500000)⟩, ⟨areaIndex (5,7,8),false,(504491/1000000)⟩, ⟨areaIndex (5,6,8),true,(22079/125000)⟩,
    ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (5,7,9),false,(419573/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(419573/1000000)⟩, ⟨areaIndex (4,5,7),false,(5243/10000)⟩, ⟨areaIndex (2,3,6),false,(3263/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[1, 28, 47, 31, 16],⟨areaIndex (2,8,9),true,(69659/500000)⟩⟩, ⟨.polynomial 12,[7, 32, 0, 41, 18],⟨areaIndex (2,4,9),true,(28833/200000)⟩⟩,
    ⟨.polynomial 13,[0, 30, 48, 33, 9],⟨areaIndex (2,8,9),true,(165097/1000000)⟩⟩, ⟨.polynomial 14,[43, 28, 37, 34, 20],⟨areaIndex (4,7,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 15,[21],⟨areaIndex (3,6,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[58, 55, 7, 20, 19, 18, 17],⟨areaIndex (2,7,9),true,(56313/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[58, 28, 21, 20, 19, 18],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.polynomial 16,[59, 4],⟨areaIndex (2,4,8),true,(419013/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, true⟩,[46, 18, 12, 23, 22, 21, 20],⟨areaIndex (5,7,9),false,(350543/1000000)⟩⟩, ⟨.polynomial 0,[12, 58, 48],⟨areaIndex (2,3,5),true,(154841/500000)⟩⟩,
    ⟨.polynomial 17,[31, 59, 15],⟨areaIndex (2,6,8),false,(156667/250000)⟩⟩, ⟨.polynomial 18,[56, 5, 37],⟨areaIndex (2,6,9),true,(149313/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(149313/500000)⟩, ⟨areaIndex (2,6,8),false,(156667/250000)⟩, ⟨areaIndex (2,3,5),true,(154841/500000)⟩,
    ⟨areaIndex (5,7,9),false,(350543/1000000)⟩, ⟨areaIndex (2,4,8),true,(419013/1000000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩,
    ⟨areaIndex (2,7,9),true,(56313/500000)⟩, ⟨areaIndex (3,6,9),true,(147/500)⟩, ⟨areaIndex (4,7,9),true,(279/2500)⟩,
    ⟨areaIndex (2,8,9),true,(165097/1000000)⟩, ⟨areaIndex (2,4,9),true,(28833/200000)⟩, ⟨areaIndex (2,8,9),true,(69659/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 19,[8, 43, 37],⟨areaIndex (4,7,8),true,(186/625)⟩⟩, ⟨.polynomial 20,[3, 5, 65, 64, 34],⟨areaIndex (2,3,4),true,(216783/1000000)⟩⟩,
    ⟨.polynomial 5,[4, 11, 66, 60, 35],⟨areaIndex (2,3,9),true,(32263/250000)⟩⟩, ⟨.polynomial 21,[65, 62, 7, 63, 38],⟨areaIndex (2,7,8),true,(202439/1000000)⟩⟩,
    ⟨.polynomial 22,[2, 3, 66, 57, 38],⟨areaIndex (3,4,7),true,(139121/1000000)⟩⟩, ⟨.polynomial 23,[0, 48, 57, 4, 36],⟨areaIndex (4,7,9),true,(23821/200000)⟩⟩,
    ⟨.polynomial 6,[67, 18, 65, 57, 42],⟨areaIndex (5,6,8),true,(37457/200000)⟩⟩, ⟨.polynomial 7,[40, 10, 67, 47, 65],⟨areaIndex (5,7,8),false,(415339/1000000)⟩⟩,
    ⟨.polynomial 8,[69, 15, 8, 59, 29],⟨areaIndex (2,3,6),true,(131357/1000000)⟩⟩, ⟨.polynomial 24,[69, 48, 5, 51, 1],⟨areaIndex (2,6,7),true,(539/5000)⟩⟩,
    ⟨.polynomial 25,[74, 9, 6, 63, 44],⟨areaIndex (3,7,8),true,(5177/40000)⟩⟩, ⟨.polynomial 26,[70, 50, 7, 4, 12],⟨areaIndex (5,7,8),true,(40873/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(40873/250000)⟩, ⟨areaIndex (3,7,8),true,(5177/40000)⟩, ⟨areaIndex (2,6,7),true,(539/5000)⟩,
    ⟨areaIndex (2,3,6),true,(131357/1000000)⟩, ⟨areaIndex (5,7,8),false,(415339/1000000)⟩, ⟨areaIndex (5,6,8),true,(37457/200000)⟩,
    ⟨areaIndex (4,7,9),true,(23821/200000)⟩, ⟨areaIndex (3,4,7),true,(139121/1000000)⟩, ⟨areaIndex (2,7,8),true,(202439/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(32263/250000)⟩, ⟨areaIndex (2,3,4),true,(216783/1000000)⟩, ⟨areaIndex (4,7,8),true,(186/625)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 12,[9, 55, 21, 64, 41],⟨areaIndex (2,4,9),true,(176489/1000000)⟩⟩, ⟨.polynomial 13,[0, 53, 71, 56, 32],⟨areaIndex (2,8,9),true,(21433/125000)⟩⟩,
    ⟨.polynomial 27,[11, 0],⟨areaIndex (2,4,9),true,(180309/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, true⟩,[65, 37, 7, 42, 41, 40, 39],⟨areaIndex (5,7,9),false,(326229/1000000)⟩⟩,
    ⟨.polynomial 0,[7, 77, 67],⟨areaIndex (2,3,5),true,(317357/1000000)⟩⟩, ⟨.polynomial 28,[2, 3, 60],⟨areaIndex (2,4,8),true,(444773/1000000)⟩⟩,
    ⟨.polynomial 29,[79, 8, 60],⟨areaIndex (2,5,7),true,(1469/5000)⟩⟩, ⟨.polynomial 17,[52, 80, 12],⟨areaIndex (2,6,8),false,(123203/200000)⟩⟩,
    ⟨.polynomial 30,[10, 16, 59],⟨areaIndex (2,6,8),true,(403239/1000000)⟩⟩, ⟨.polynomial 31,[71, 10, 9],⟨areaIndex (3,5,8),true,(385917/1000000)⟩⟩,
    ⟨.polynomial 32,[70, 11, 61],⟨areaIndex (3,6,8),true,(12617/40000)⟩⟩, ⟨.polynomial 19,[17, 66, 60],⟨areaIndex (4,7,8),true,(61021/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(61021/200000)⟩, ⟨areaIndex (3,6,8),true,(12617/40000)⟩, ⟨areaIndex (3,5,8),true,(385917/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(403239/1000000)⟩, ⟨areaIndex (2,6,8),false,(123203/200000)⟩, ⟨areaIndex (2,5,7),true,(1469/5000)⟩,
    ⟨areaIndex (2,4,8),true,(444773/1000000)⟩, ⟨areaIndex (2,3,5),true,(317357/1000000)⟩, ⟨areaIndex (5,7,9),false,(326229/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(180309/1000000)⟩, ⟨areaIndex (2,8,9),true,(21433/125000)⟩, ⟨areaIndex (2,4,9),true,(176489/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 20,[7, 6, 88, 87, 57],⟨areaIndex (2,3,4),true,(57373/250000)⟩⟩, ⟨.polynomial 33,[8, 4, 89, 86, 58],⟨areaIndex (2,3,6),true,(76213/500000)⟩⟩,
    ⟨.polynomial 21,[88, 85, 8, 7, 61],⟨areaIndex (2,7,8),true,(108901/500000)⟩⟩, ⟨.polynomial 22,[2, 3, 89, 80, 61],⟨areaIndex (3,4,7),true,(73793/500000)⟩⟩,
    ⟨.polynomial 34,[3, 71, 10, 80, 59],⟨areaIndex (2,4,9),true,(18389/100000)⟩⟩, ⟨.polynomial 23,[1, 72, 81, 5, 60],⟨areaIndex (4,7,9),true,(123461/1000000)⟩⟩,
    ⟨.polynomial 7,[63, 14, 11, 70, 88],⟨areaIndex (5,7,8),false,(190977/500000)⟩⟩, ⟨.polynomial 35,[92, 8, 10, 82, 54],⟨areaIndex (5,6,8),true,(204829/1000000)⟩⟩,
    ⟨.polynomial 24,[13, 71, 5, 74, 1],⟨areaIndex (2,6,7),true,(124567/1000000)⟩⟩, ⟨.polynomial 25,[97, 9, 6, 86, 67],⟨areaIndex (3,7,8),true,(137091/1000000)⟩⟩,
    ⟨.polynomial 26,[93, 73, 7, 2, 14],⟨areaIndex (5,7,8),true,(88597/500000)⟩⟩, ⟨.polynomial 36,[88, 75, 13, 78, 63],⟨areaIndex (3,8,9),true,(93957/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(93957/1000000)⟩, ⟨areaIndex (5,7,8),true,(88597/500000)⟩, ⟨areaIndex (3,7,8),true,(137091/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(124567/1000000)⟩, ⟨areaIndex (5,6,8),true,(204829/1000000)⟩, ⟨areaIndex (5,7,8),false,(190977/500000)⟩,
    ⟨areaIndex (4,7,9),true,(123461/1000000)⟩, ⟨areaIndex (2,4,9),true,(18389/100000)⟩, ⟨areaIndex (3,4,7),true,(73793/500000)⟩,
    ⟨areaIndex (2,7,8),true,(108901/500000)⟩, ⟨areaIndex (2,3,6),true,(76213/500000)⟩, ⟨areaIndex (2,3,4),true,(57373/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 13,[7, 76, 94, 79, 55],⟨areaIndex (2,8,9),true,(86461/500000)⟩⟩, ⟨.polynomial 13,[8, 77, 95, 80, 42],⟨areaIndex (4,5,9),true,(151081/500000)⟩⟩,
    ⟨.polynomial 0,[12, 99, 89],⟨areaIndex (2,3,5),true,(169213/500000)⟩⟩, ⟨.polynomial 28,[10, 2, 82],⟨areaIndex (2,4,8),true,(112453/250000)⟩⟩,
    ⟨.polynomial 29,[101, 7, 82],⟨areaIndex (2,5,7),true,(310567/1000000)⟩⟩, ⟨.polynomial 17,[74, 102, 9],⟨areaIndex (2,6,8),false,(598471/1000000)⟩⟩,
    ⟨.polynomial 17,[75, 103, 21],⟨areaIndex (5,6,8),false,(400061/1000000)⟩⟩, ⟨.polynomial 37,[2, 16, 8],⟨areaIndex (2,5,8),true,(705563/1000000)⟩⟩,
    ⟨.polynomial 37,[77, 3, 17],⟨areaIndex (5,7,8),false,(367931/1000000)⟩⟩, ⟨.polynomial 30,[12, 18, 84],⟨areaIndex (2,6,8),true,(435369/1000000)⟩⟩,
    ⟨.polynomial 38,[98, 10, 89],⟨areaIndex (3,4,8),true,(279957/1000000)⟩⟩, ⟨.polynomial 31,[97, 13, 12],⟨areaIndex (3,5,8),true,(81457/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(81457/200000)⟩, ⟨areaIndex (3,4,8),true,(279957/1000000)⟩, ⟨areaIndex (2,6,8),true,(435369/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(367931/1000000)⟩, ⟨areaIndex (2,5,8),true,(705563/1000000)⟩, ⟨areaIndex (5,6,8),false,(400061/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(598471/1000000)⟩, ⟨areaIndex (2,5,7),true,(310567/1000000)⟩, ⟨areaIndex (2,4,8),true,(112453/250000)⟩,
    ⟨areaIndex (2,3,5),true,(169213/500000)⟩, ⟨areaIndex (4,5,9),true,(151081/500000)⟩, ⟨areaIndex (2,8,9),true,(86461/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 32,[96, 14, 87],⟨areaIndex (3,6,8),true,(323091/1000000)⟩⟩, ⟨.polynomial 4,[11, 92, 89],⟨areaIndex (4,5,8),true,(244081/500000)⟩⟩,
    ⟨.polynomial 19,[20, 93, 87],⟨areaIndex (4,7,8),true,(309461/1000000)⟩⟩, ⟨.polynomial 20,[12, 11, 115, 114, 84],⟨areaIndex (2,3,4),true,(241849/1000000)⟩⟩,
    ⟨.polynomial 21,[114, 8, 12, 11, 87],⟨areaIndex (2,7,8),true,(57267/250000)⟩⟩, ⟨.polynomial 22,[1, 2, 115, 6, 87],⟨areaIndex (3,4,7),true,(77571/500000)⟩⟩,
    ⟨.polynomial 34,[2, 97, 14, 106, 85],⟨areaIndex (2,4,9),true,(94317/500000)⟩⟩, ⟨.polynomial 23,[1, 98, 107, 4, 86],⟨areaIndex (4,7,9),true,(126709/1000000)⟩⟩,
    ⟨.polynomial 39,[119, 21, 15, 6, 89],⟨areaIndex (4,5,7),true,(306347/1000000)⟩⟩, ⟨.polynomial 35,[118, 8, 11, 108, 14],⟨areaIndex (2,3,6),true,(35263/200000)⟩⟩,
    ⟨.polynomial 35,[119, 9, 12, 109, 81],⟨areaIndex (5,6,8),true,(216171/1000000)⟩⟩, ⟨.polynomial 24,[18, 98, 6, 101, 14],⟨areaIndex (2,6,7),true,(341/2500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(341/2500)⟩, ⟨areaIndex (5,6,8),true,(216171/1000000)⟩, ⟨areaIndex (2,3,6),true,(35263/200000)⟩,
    ⟨areaIndex (4,5,7),true,(306347/1000000)⟩, ⟨areaIndex (4,7,9),true,(126709/1000000)⟩, ⟨areaIndex (2,4,9),true,(94317/500000)⟩,
    ⟨areaIndex (3,4,7),true,(77571/500000)⟩, ⟨areaIndex (2,7,8),true,(57267/250000)⟩, ⟨areaIndex (2,3,4),true,(241849/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(309461/1000000)⟩, ⟨areaIndex (4,5,8),true,(244081/500000)⟩, ⟨areaIndex (3,6,8),true,(323091/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 25,[124, 9, 7, 13, 94],⟨areaIndex (3,7,8),true,(28577/200000)⟩⟩, ⟨.polynomial 26,[17, 100, 8, 2, 19],⟨areaIndex (5,7,8),true,(96191/500000)⟩⟩,
    ⟨.polynomial 36,[15, 102, 14, 105, 90],⟨areaIndex (3,8,9),true,(12139/125000)⟩⟩, ⟨.polynomial 13,[8, 103, 121, 106, 82],⟨areaIndex (2,8,9),true,(173857/1000000)⟩⟩,
    ⟨.polynomial 0,[6, 125, 115],⟨areaIndex (2,3,5),true,(72463/200000)⟩⟩, ⟨.polynomial 1,[127, 24, 8],⟨areaIndex (2,4,5),true,(354957/500000)⟩⟩,
    ⟨.polynomial 28,[11, 2, 109],⟨areaIndex (2,4,8),true,(455491/1000000)⟩⟩, ⟨.polynomial 29,[128, 7, 109],⟨areaIndex (2,5,7),true,(403/1250)⟩⟩,
    ⟨.polynomial 17,[129, 22, 9],⟨areaIndex (2,5,8),true,(37227/50000)⟩⟩, ⟨.polynomial 17,[102, 130, 10],⟨areaIndex (2,6,8),false,(587129/1000000)⟩⟩,
    ⟨.polynomial 17,[103, 131, 24],⟨areaIndex (5,6,8),false,(367931/1000000)⟩⟩, ⟨.polynomial 37,[104, 3, 18],⟨areaIndex (5,7,8),false,(5388/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(5388/15625)⟩, ⟨areaIndex (5,6,8),false,(367931/1000000)⟩, ⟨areaIndex (2,6,8),false,(587129/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(37227/50000)⟩, ⟨areaIndex (2,5,7),true,(403/1250)⟩, ⟨areaIndex (2,4,8),true,(455491/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(354957/500000)⟩, ⟨areaIndex (2,3,5),true,(72463/200000)⟩, ⟨areaIndex (2,8,9),true,(173857/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(12139/125000)⟩, ⟨areaIndex (5,7,8),true,(96191/500000)⟩, ⟨areaIndex (3,7,8),true,(28577/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 30,[12, 19, 111],⟨areaIndex (2,6,8),true,(114617/250000)⟩⟩, ⟨.polynomial 30,[3, 13, 112],⟨areaIndex (2,7,8),false,(357729/1000000)⟩⟩,
    ⟨.polynomial 38,[126, 11, 117],⟨areaIndex (3,4,8),true,(35389/125000)⟩⟩, ⟨.polynomial 31,[125, 14, 13],⟨areaIndex (3,5,8),true,(428267/1000000)⟩⟩,
    ⟨.polynomial 32,[124, 15, 115],⟨areaIndex (3,6,8),true,(65777/200000)⟩⟩, ⟨.polynomial 19,[21, 120, 114],⟨areaIndex (4,7,8),true,(312709/1000000)⟩⟩,
    ⟨.polynomial 20,[13, 11, 142, 12, 111],⟨areaIndex (2,3,4),true,(51557/200000)⟩⟩, ⟨.polynomial 21,[141, 10, 12, 11, 114],⟨areaIndex (2,7,8),true,(241093/1000000)⟩⟩,
    ⟨.polynomial 22,[1, 2, 142, 5, 114],⟨areaIndex (3,4,7),true,(32893/200000)⟩⟩, ⟨.polynomial 34,[2, 124, 14, 133, 112],⟨areaIndex (2,4,9),true,(194529/1000000)⟩⟩,
    ⟨.polynomial 23,[1, 125, 134, 4, 113],⟨areaIndex (4,7,9),true,(65069/500000)⟩⟩, ⟨.polynomial 35,[144, 6, 10, 134, 12],⟨areaIndex (2,3,6),true,(39803/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(39803/200000)⟩, ⟨areaIndex (4,7,9),true,(65069/500000)⟩, ⟨areaIndex (2,4,9),true,(194529/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(32893/200000)⟩, ⟨areaIndex (2,7,8),true,(241093/1000000)⟩, ⟨areaIndex (2,3,4),true,(51557/200000)⟩,
    ⟨areaIndex (4,7,8),true,(312709/1000000)⟩, ⟨areaIndex (3,6,8),true,(65777/200000)⟩, ⟨areaIndex (3,5,8),true,(428267/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(35389/125000)⟩, ⟨areaIndex (2,7,8),false,(357729/1000000)⟩, ⟨areaIndex (2,6,8),true,(114617/250000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 35,[145, 7, 11, 135, 107],⟨areaIndex (5,6,8),true,(112203/500000)⟩⟩, ⟨.polynomial 9,[147, 23, 17, 7, 11],⟨areaIndex (4,5,7),true,(1037/3125)⟩⟩,
    ⟨.polynomial 24,[18, 125, 6, 128, 14],⟨areaIndex (2,6,7),true,(37993/250000)⟩⟩, ⟨.polynomial 40,[151, 126, 7, 10, 17],⟨areaIndex (3,7,8),true,(149781/1000000)⟩⟩,
    ⟨.polynomial 26,[19, 127, 8, 3, 18],⟨areaIndex (5,7,8),true,(210081/1000000)⟩⟩, ⟨.polynomial 36,[14, 129, 13, 132, 117],⟨areaIndex (3,8,9),true,(100523/1000000)⟩⟩,
    ⟨.polynomial 13,[8, 130, 148, 133, 109],⟨areaIndex (2,8,9),true,(87509/500000)⟩⟩, ⟨.polynomial 0,[7, 152, 142],⟨areaIndex (2,3,5),true,(77003/200000)⟩⟩,
    ⟨.polynomial 1,[154, 24, 6],⟨areaIndex (2,4,5),true,(18681/25000)⟩⟩, ⟨.polynomial 1,[128, 155, 25],⟨areaIndex (4,5,7),false,(4809/10000)⟩⟩,
    ⟨.polynomial 28,[12, 3, 137],⟨areaIndex (2,4,8),true,(462547/1000000)⟩⟩, ⟨.polynomial 29,[156, 8, 137],⟨areaIndex (2,5,7),true,(84493/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(84493/250000)⟩, ⟨areaIndex (2,4,8),true,(462547/1000000)⟩, ⟨areaIndex (4,5,7),false,(4809/10000)⟩,
    ⟨areaIndex (2,4,5),true,(18681/25000)⟩, ⟨areaIndex (2,3,5),true,(77003/200000)⟩, ⟨areaIndex (2,8,9),true,(87509/500000)⟩,
    ⟨areaIndex (3,8,9),true,(100523/1000000)⟩, ⟨areaIndex (5,7,8),true,(210081/1000000)⟩, ⟨areaIndex (3,7,8),true,(149781/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(37993/250000)⟩, ⟨areaIndex (4,5,7),true,(1037/3125)⟩, ⟨areaIndex (5,6,8),true,(112203/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 17,[129, 157, 11],⟨areaIndex (2,6,8),false,(289447/500000)⟩⟩, ⟨.polynomial 37,[1, 17, 8],⟨areaIndex (2,5,8),true,(394573/500000)⟩⟩,
    ⟨.polynomial 37,[131, 2, 18],⟨areaIndex (5,7,8),false,(63447/200000)⟩⟩, ⟨.polynomial 30,[12, 19, 138],⟨areaIndex (2,6,8),true,(97213/200000)⟩⟩,
    ⟨.polynomial 38,[152, 10, 143],⟨areaIndex (3,4,8),true,(286523/1000000)⟩⟩, ⟨.polynomial 32,[149, 13, 140],⟨areaIndex (3,6,8),true,(335781/1000000)⟩⟩,
    ⟨.polynomial 19,[19, 145, 139],⟨areaIndex (4,7,8),true,(158069/500000)⟩⟩, ⟨.polynomial 20,[11, 8, 167, 10, 136],⟨areaIndex (2,3,4),true,(11049/40000)⟩⟩,
    ⟨.polynomial 22,[0, 1, 166, 3, 138],⟨areaIndex (3,4,7),true,(175277/1000000)⟩⟩, ⟨.polynomial 23,[0, 148, 157, 2, 136],⟨areaIndex (4,7,9),true,(67011/500000)⟩⟩,
    ⟨.polynomial 35,[167, 4, 6, 157, 129],⟨areaIndex (5,6,8),true,(234237/1000000)⟩⟩, ⟨.polynomial 9,[169, 18, 11, 4, 13],⟨areaIndex (2,7,8),true,(52561/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52561/200000)⟩, ⟨areaIndex (5,6,8),true,(234237/1000000)⟩, ⟨areaIndex (4,7,9),true,(67011/500000)⟩,
    ⟨areaIndex (3,4,7),true,(175277/1000000)⟩, ⟨areaIndex (2,3,4),true,(11049/40000)⟩, ⟨areaIndex (4,7,8),true,(158069/500000)⟩,
    ⟨areaIndex (3,6,8),true,(335781/1000000)⟩, ⟨areaIndex (3,4,8),true,(286523/1000000)⟩, ⟨areaIndex (2,6,8),true,(97213/200000)⟩,
    ⟨areaIndex (5,7,8),false,(63447/200000)⟩, ⟨areaIndex (2,5,8),true,(394573/500000)⟩, ⟨areaIndex (2,6,8),false,(289447/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 24,[12, 147, 0, 150, 9],⟨areaIndex (2,6,7),true,(88061/500000)⟩⟩, ⟨.polynomial 26,[11, 148, 1, 2, 12],⟨areaIndex (5,7,8),true,(46623/200000)⟩⟩,
    ⟨.polynomial 1,[145, 172, 14],⟨areaIndex (4,5,7),false,(29083/62500)⟩⟩, ⟨.polynomial 29,[172, 2, 153],⟨areaIndex (2,5,7),true,(181061/500000)⟩⟩,
    ⟨.polynomial 17,[145, 173, 5],⟨areaIndex (2,6,8),false,(569063/1000000)⟩⟩, ⟨.polynomial 30,[0, 5, 152],⟨areaIndex (2,6,7),false,(106629/500000)⟩⟩,
    ⟨.polynomial 30,[1, 5, 153],⟨areaIndex (2,7,8),false,(299941/1000000)⟩⟩, ⟨.polynomial 19,[9, 158, 152],⟨areaIndex (4,7,8),true,(160011/500000)⟩⟩,
    ⟨.polynomial 41,[2, 5, 178, 158, 4],⟨areaIndex (4,6,7),false,(125077/500000)⟩⟩, ⟨.polynomial 9,[179, 7, 5, 1, 6],⟨areaIndex (2,7,8),true,(295633/1000000)⟩⟩,
    ⟨.polynomial 9,[3, 7, 6, 2, 180],⟨areaIndex (5,7,8),false,(254667/1000000)⟩⟩, ⟨.polynomial 42,[4, 2, 181, 158, 3],⟨areaIndex (2,6,7),false,(207431/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,7),false,(207431/1000000)⟩, ⟨areaIndex (5,7,8),false,(254667/1000000)⟩, ⟨areaIndex (2,7,8),true,(295633/1000000)⟩,
    ⟨areaIndex (4,6,7),false,(125077/500000)⟩, ⟨areaIndex (4,7,8),true,(160011/500000)⟩, ⟨areaIndex (2,7,8),false,(299941/1000000)⟩,
    ⟨areaIndex (2,6,7),false,(106629/500000)⟩, ⟨areaIndex (2,6,8),false,(569063/1000000)⟩, ⟨areaIndex (2,5,7),true,(181061/500000)⟩,
    ⟨areaIndex (4,5,7),false,(29083/62500)⟩, ⟨areaIndex (5,7,8),true,(46623/200000)⟩, ⟨areaIndex (2,6,7),true,(88061/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 24,[8, 159, 2, 162, 1],⟨areaIndex (2,6,7),true,(1201/5000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(1201/5000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,6,7)) (low := (1201/5000)) (high := (207431/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppppmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
