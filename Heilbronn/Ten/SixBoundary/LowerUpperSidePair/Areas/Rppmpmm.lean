module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmm

/-! Scalar-area row `rppmpmm` of the six-contact BIRR proof. -/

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

namespace rppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,6,8),false,(5910719032513459/8473528594069000)⟩, ⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(347/500)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (5,6,8) true ((5910719032513459/8473528594069000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC054 p),
    cap_seed hs (5,1,8) true ((3391848256/6163609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (5,6,8) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (5,6,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,4,1,6,7⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨6,5,7,8,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨7,4,5,6,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨8,0,3,5,6⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨8,5,6,7,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.affine (0,4,1,6))

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.affine (0,4,1,7))

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.affine (3,6,8,9))

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.affine (4,5,6,7))

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.affine (4,7,8,9))

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.affine (5,1,6,8))

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.affine (5,6,7,8))

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.affine (5,6,8,9))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (5,7,8,9))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.quad (0,3,5,1) [6, 7] false)

def clause23 : Clause := [(rel23.index facts true).getD []]

def terms24 : SignedPoly := [(1,[(4,5,8)]), (1,[(3,4,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause24.Holds (areaVars W) := by
  apply signed_clause hs terms24 _ (by decide +kernel)
  simpa [terms24,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.1

def terms25 : SignedPoly := [(-5,[(5,8,3)]), (-3,[(5,8,4)]), (11,[(5,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply signed_clause hs terms25 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).1
  change min (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + min (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + min (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) ≤ 11*sarea (W 5) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms26 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply signed_clause hs terms26 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 9)).2
  change 11*sarea (W 6) (W 9) (W 9) ≤ max (3*sarea (W 6) (W 9) (W 3)) (5*sarea (W 6) (W 9) (W 3)) + max (3*sarea (W 6) (W 9) (W 4)) (5*sarea (W 6) (W 9) (W 4)) + max (3*sarea (W 6) (W 9) (W 8)) (5*sarea (W 6) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 9) (W 3) ≤ 3*sarea (W 6) (W 9) (W 3) := by
    have hd : sarea (W 6) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 9) (W 4) ≤ 5*sarea (W 6) (W 9) (W 4) := by
    have hd : 0 < sarea (W 6) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (6,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 6) (W 9) (W 8) ≤ 3*sarea (W 6) (W 9) (W 8) := by
    have hd : sarea (W 6) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel27 : Relation := (.fan (4,6,8) 9)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (5,6,9) 7)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.fan (5,7,8) 9)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨3,2,5,6,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨5,4,6,8,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨5,6,7,8,9⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨6,0,4,1,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨6,3,5,8,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,3,5,6,7⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨8,4,5,7,9⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,3,5,6,7⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨9,4,5,6,7⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨9,4,5,7,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.affine (3,4,8,9))

def clause43 : Clause := [(rel43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,5,1) [6, 7] false (by decide +kernel),
    clause24_holds p hs,
    clause25_holds p hs,
    clause26_holds p hs,
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 39, 37],⟨areaIndex (4,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[11, 39, 24],⟨areaIndex (0,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[8, 33, 22],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 2,[9, 34, 28],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 3,[8, 22, 18],⟨areaIndex (5,7,8),false,(7993/15625)⟩⟩, ⟨.polynomial 3,[9, 23, 21],⟨areaIndex (6,7,8),false,(20347/62500)⟩⟩,
    ⟨.polynomial 4,[10, 21, 18],⟨areaIndex (5,6,9),false,(7993/15625)⟩⟩, ⟨.polynomial 5,[47, 43, 45, 44, 5],⟨areaIndex (0,4,6),true,(115723/1000000)⟩⟩,
    ⟨.polynomial 6,[48, 30, 0, 31, 7],⟨areaIndex (0,4,7),true,(14883/125000)⟩⟩, ⟨.polynomial 7,[27, 21, 26, 22, 2],⟨areaIndex (6,7,8),true,(35769/250000)⟩⟩,
    ⟨.polynomial 8,[32, 26, 31, 28, 4],⟨areaIndex (4,5,7),true,(159403/1000000)⟩⟩, ⟨.polynomial 9,[52, 28, 46, 39, 19],⟨areaIndex (3,6,8),true,(110559/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(110559/1000000)⟩, ⟨areaIndex (4,5,7),true,(159403/1000000)⟩, ⟨areaIndex (6,7,8),true,(35769/250000)⟩,
    ⟨areaIndex (0,4,7),true,(14883/125000)⟩, ⟨areaIndex (0,4,6),true,(115723/1000000)⟩, ⟨areaIndex (5,6,9),false,(7993/15625)⟩,
    ⟨areaIndex (6,7,8),false,(20347/62500)⟩, ⟨areaIndex (5,7,8),false,(7993/15625)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (0,1,7),false,(316233/500000)⟩, ⟨areaIndex (4,1,6),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[29, 23, 27, 2, 7],⟨areaIndex (6,8,9),true,(7609/50000)⟩⟩, ⟨.polynomial 11,[44, 28, 38, 37, 9],⟨areaIndex (3,5,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 12,[45, 25, 40, 34, 11],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 13,[1, 26, 41, 30, 12],⟨areaIndex (5,7,9),true,(67167/500000)⟩⟩,
    ⟨.polynomial 14,[26, 8, 53],⟨areaIndex (4,1,6),false,(609743/1000000)⟩⟩, ⟨.polynomial 15,[27, 8, 40],⟨areaIndex (0,1,7),false,(303201/500000)⟩⟩,
    ⟨.polynomial 16,[6, 15, 5],⟨areaIndex (3,6,9),true,(58239/500000)⟩⟩, ⟨.polynomial 17,[8, 41, 37],⟨areaIndex (4,5,6),true,(345403/1000000)⟩⟩,
    ⟨.polynomial 18,[5, 40, 31],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 19,[40, 26, 38],⟨areaIndex (1,6,8),true,(236697/1000000)⟩⟩,
    ⟨.polynomial 20,[40, 26, 12],⟨areaIndex (5,7,8),false,(115369/250000)⟩⟩, ⟨.polynomial 21,[27, 38, 10],⟨areaIndex (5,6,9),false,(113093/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(113093/250000)⟩, ⟨areaIndex (5,7,8),false,(115369/250000)⟩, ⟨areaIndex (1,6,8),true,(236697/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,5,6),true,(345403/1000000)⟩, ⟨areaIndex (3,6,9),true,(58239/500000)⟩,
    ⟨areaIndex (0,1,7),false,(303201/500000)⟩, ⟨areaIndex (4,1,6),false,(609743/1000000)⟩, ⟨areaIndex (5,7,9),true,(67167/500000)⟩,
    ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (3,5,9),true,(29567/250000)⟩, ⟨areaIndex (6,8,9),true,(7609/50000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[8, 39, 35],⟨areaIndex (5,7,8),true,(160167/500000)⟩⟩, ⟨.polynomial 23,[34],⟨areaIndex (0,3,5),true,(9593/40000)⟩⟩,
    ⟨.polynomial 24,[58],⟨areaIndex (4,5,8),true,(279/1000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[57, 7, 44, 30, 29, 28, 27],⟨areaIndex (5,6,9),true,(410291/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[57, 17, 3, 31, 30, 29, 28],⟨areaIndex (5,7,9),true,(17311/100000)⟩⟩, ⟨.polynomial 25,[2, 44],⟨areaIndex (3,5,8),true,(93/250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[57, 52, 20, 33, 32, 31, 30],⟨areaIndex (6,7,9),true,(106657/1000000)⟩⟩, ⟨.polynomial 26,[12, 18],⟨areaIndex (4,6,9),true,(80597/500000)⟩⟩,
    ⟨.polynomial 27,[0, 52, 19],⟨areaIndex (4,6,8),true,(203187/500000)⟩⟩, ⟨.polynomial 4,[37, 5, 20],⟨areaIndex (5,8,9),false,(135081/1000000)⟩⟩,
    ⟨.polynomial 28,[10, 5, 3],⟨areaIndex (5,6,7),false,(34521/200000)⟩⟩, ⟨.polynomial 28,[11, 53, 4],⟨areaIndex (5,7,9),false,(50543/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(50543/200000)⟩, ⟨areaIndex (5,6,7),false,(34521/200000)⟩, ⟨areaIndex (5,8,9),false,(135081/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(203187/500000)⟩, ⟨areaIndex (4,6,9),true,(80597/500000)⟩, ⟨areaIndex (6,7,9),true,(106657/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(93/250)⟩, ⟨areaIndex (5,7,9),true,(17311/100000)⟩, ⟨areaIndex (5,6,9),true,(410291/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(9593/40000)⟩, ⟨areaIndex (5,7,8),true,(160167/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 29,[7, 51, 47],⟨areaIndex (5,7,8),true,(35911/100000)⟩⟩, ⟨.polynomial 5,[77, 73, 28, 74, 19],⟨areaIndex (0,4,6),true,(62347/500000)⟩⟩,
    ⟨.polynomial 30,[80, 8, 12, 71, 45],⟨areaIndex (0,3,8),true,(111067/1000000)⟩⟩, ⟨.polynomial 31,[73, 9, 72, 69, 46],⟨areaIndex (3,6,8),true,(59089/500000)⟩⟩,
    ⟨.polynomial 32,[20, 55, 13, 12, 44],⟨areaIndex (4,5,9),true,(105077/500000)⟩⟩, ⟨.polynomial 33,[13, 4, 6, 7, 45],⟨areaIndex (5,7,9),true,(177799/1000000)⟩⟩,
    ⟨.polynomial 34,[4, 20, 79, 9, 25],⟨areaIndex (0,6,8),true,(55193/500000)⟩⟩, ⟨.polynomial 35,[73, 30, 3, 15, 47],⟨areaIndex (3,6,9),true,(65189/500000)⟩⟩,
    ⟨.polynomial 7,[62, 31, 61, 13, 20],⟨areaIndex (6,7,8),true,(194911/1000000)⟩⟩, ⟨.polynomial 9,[6, 62, 2, 15, 53],⟨areaIndex (3,6,8),true,(36087/250000)⟩⟩,
    ⟨.polynomial 36,[16, 1, 0, 9, 50],⟨areaIndex (3,7,8),true,(178257/1000000)⟩⟩, ⟨.polynomial 37,[17, 58, 0, 62, 24],⟨areaIndex (3,8,9),true,(110891/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(110891/1000000)⟩, ⟨areaIndex (3,7,8),true,(178257/1000000)⟩, ⟨areaIndex (3,6,8),true,(36087/250000)⟩,
    ⟨areaIndex (6,7,8),true,(194911/1000000)⟩, ⟨areaIndex (3,6,9),true,(65189/500000)⟩, ⟨areaIndex (0,6,8),true,(55193/500000)⟩,
    ⟨areaIndex (5,7,9),true,(177799/1000000)⟩, ⟨areaIndex (4,5,9),true,(105077/500000)⟩, ⟨areaIndex (3,6,8),true,(59089/500000)⟩,
    ⟨areaIndex (0,3,8),true,(111067/1000000)⟩, ⟨areaIndex (0,4,6),true,(62347/500000)⟩, ⟨areaIndex (5,7,8),true,(35911/100000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 38,[21, 59, 27, 63, 25],⟨areaIndex (4,8,9),true,(14693/125000)⟩⟩, ⟨.polynomial 10,[66, 60, 64, 4, 26],⟨areaIndex (6,8,9),true,(179139/1000000)⟩⟩,
    ⟨.polynomial 11,[81, 65, 2, 9, 46],⟨areaIndex (3,5,9),true,(109233/500000)⟩⟩, ⟨.polynomial 39,[82, 1, 7, 2, 48],⟨areaIndex (4,6,9),true,(54671/250000)⟩⟩,
    ⟨.polynomial 40,[1, 21, 8, 10, 28],⟨areaIndex (3,7,9),true,(102751/1000000)⟩⟩, ⟨.polynomial 13,[2, 64, 0, 68, 17],⟨areaIndex (3,8,9),true,(1847/15625)⟩⟩,
    ⟨.polynomial 13,[3, 65, 1, 69, 51],⟨areaIndex (5,7,9),true,(40849/200000)⟩⟩, ⟨.polynomial 41,[14, 24, 3, 0, 31],⟨areaIndex (4,7,9),true,(148283/1000000)⟩⟩,
    ⟨.polynomial 42,[15, 67, 0, 71, 20],⟨areaIndex (4,8,9),true,(65953/500000)⟩⟩, ⟨.polynomial 43,[88, 3, 0],⟨areaIndex (3,4,8),true,(171557/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(171557/500000)⟩, ⟨areaIndex (4,8,9),true,(65953/500000)⟩, ⟨areaIndex (4,7,9),true,(148283/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(40849/200000)⟩, ⟨areaIndex (3,8,9),true,(1847/15625)⟩, ⟨areaIndex (3,7,9),true,(102751/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54671/250000)⟩, ⟨areaIndex (3,5,9),true,(109233/500000)⟩, ⟨areaIndex (6,8,9),true,(179139/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(14693/125000)⟩] ++ state3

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
  exact false_of_endpoints (l := 0) (u := 64)
    (index := areaIndex (3,4,8)) (low := (171557/500000)) (high := (425542517939/1280750000000)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
