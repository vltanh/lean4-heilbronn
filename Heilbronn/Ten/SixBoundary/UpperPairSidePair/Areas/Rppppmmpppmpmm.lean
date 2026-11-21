module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmpppmpmm

/-! Scalar-area row `rppppmmpppmpmm` of the six-contact IIRR proof. -/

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


namespace rppppmmpppmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,5,8) 6)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (2,5,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (2,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (4,5,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨2,4,5,6,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,4,5,6,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨4,0,3,6,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨6,2,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,2,3,4,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause17 : Clause := [(rel17.index facts true).getD []]

def terms18 : SignedPoly := [(3,[(2,8,3)]), (5,[(2,8,4)]), (-11,[(2,8,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply signed_clause hs terms18 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 8)).2
  change 11*sarea (W 2) (W 8) (W 9) ≤ max (3*sarea (W 2) (W 8) (W 3)) (5*sarea (W 2) (W 8) (W 3)) + max (3*sarea (W 2) (W 8) (W 4)) (5*sarea (W 2) (W 8) (W 4)) + max (3*sarea (W 2) (W 8) (W 8)) (5*sarea (W 2) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 8) (W 3) ≤ 3*sarea (W 2) (W 8) (W 3) := by
    have hd : sarea (W 2) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 8) (W 4) ≤ 5*sarea (W 2) (W 8) (W 4) := by
    have hd : 0 < sarea (W 2) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (2,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel19 : Relation := (.fan (2,4,5) 6)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.fan (4,6,8) 9)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨3,0,2,4,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨5,2,4,6,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def terms25 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply signed_clause hs terms25 _ (by decide +kernel)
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
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel26 : Relation := (.fan (2,4,8) 9)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (2,5,6) 7)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (4,5,7) 6)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨6,0,2,7,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨6,0,4,7,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (0,4,5) 6)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.fan (2,4,5) 7)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨4,0,2,5,7⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨4,0,2,6,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨4,0,2,7,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨4,2,5,6,7⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨5,2,4,6,7⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨6,0,2,4,7⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    clause18_holds p hs,
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    clause25_holds p hs,
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 38, 18],⟨areaIndex (0,6,8),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[10, 31, 19],⟨areaIndex (2,6,8),false,(5243/10000)⟩⟩,
    ⟨.polynomial 2,[10, 32, 19],⟨areaIndex (2,6,9),false,(419573/1000000)⟩⟩, ⟨.polynomial 3,[7, 22, 19],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 4,[40, 29, 39, 31, 13],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩, ⟨.polynomial 5,[38, 33, 37, 35, 16],⟨areaIndex (2,6,8),true,(19857/125000)⟩⟩,
    ⟨.polynomial 6,[17, 3, 37, 36, 33],⟨areaIndex (2,4,6),false,(504491/1000000)⟩⟩, ⟨.polynomial 7,[49, 27, 47, 31, 21],⟨areaIndex (3,4,6),true,(143063/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 27, 31, 28, 15],⟨areaIndex (4,6,9),true,(28777/250000)⟩⟩, ⟨.polynomial 9,[52, 29, 49, 3, 2],⟨areaIndex (0,6,8),true,(9179/50000)⟩⟩,
    ⟨.polynomial 9,[53, 30, 50, 4, 9],⟨areaIndex (2,4,6),true,(73217/500000)⟩⟩, ⟨.polynomial 10,[54, 29, 1, 41, 9],⟨areaIndex (0,5,6),true,(73589/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(73589/500000)⟩, ⟨areaIndex (2,4,6),true,(73217/500000)⟩, ⟨areaIndex (0,6,8),true,(9179/50000)⟩,
    ⟨areaIndex (4,6,9),true,(28777/250000)⟩, ⟨areaIndex (3,4,6),true,(143063/1000000)⟩, ⟨areaIndex (2,4,6),false,(504491/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(19857/125000)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (2,6,9),false,(419573/1000000)⟩, ⟨areaIndex (2,6,8),false,(5243/10000)⟩, ⟨areaIndex (0,6,8),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[1, 30, 42, 32, 10],⟨areaIndex (4,5,6),true,(4361/25000)⟩⟩, ⟨.polynomial 12,[48, 35, 41, 37, 19],⟨areaIndex (2,4,8),true,(145963/500000)⟩⟩,
    ⟨.polynomial 13,[24, 19, 49, 33, 38],⟨areaIndex (2,8,9),false,(165121/500000)⟩⟩, ⟨.polynomial 14,[1, 31, 43, 34, 19],⟨areaIndex (2,8,9),true,(69659/500000)⟩⟩,
    ⟨.polynomial 15,[11, 35, 0, 39, 21],⟨areaIndex (2,4,9),true,(28833/200000)⟩⟩, ⟨.polynomial 16,[0, 33, 44, 36, 13],⟨areaIndex (2,8,9),true,(165097/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 34, 45, 37, 3],⟨areaIndex (4,5,9),true,(236037/1000000)⟩⟩, ⟨.polynomial 17,[26],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[55, 30, 23, 22, 21, 20],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.polynomial 18,[56, 3],⟨areaIndex (2,4,8),true,(419013/1000000)⟩⟩,
    ⟨.polynomial 0,[35, 10, 40],⟨areaIndex (0,6,8),false,(36143/62500)⟩⟩, ⟨.polynomial 19,[34, 53, 10],⟨areaIndex (2,4,6),false,(22143/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(22143/50000)⟩, ⟨areaIndex (0,6,8),false,(36143/62500)⟩, ⟨areaIndex (2,4,8),true,(419013/1000000)⟩,
    ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩, ⟨areaIndex (4,5,9),true,(236037/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(165097/1000000)⟩, ⟨areaIndex (2,4,9),true,(28833/200000)⟩, ⟨areaIndex (2,8,9),true,(69659/500000)⟩,
    ⟨areaIndex (2,8,9),false,(165121/500000)⟩, ⟨areaIndex (2,4,8),true,(145963/500000)⟩, ⟨areaIndex (4,5,6),true,(4361/25000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 3,[5, 43, 40],⟨areaIndex (4,5,8),true,(422037/1000000)⟩⟩, ⟨.polynomial 20,[16, 44, 40],⟨areaIndex (4,6,8),true,(75277/250000)⟩⟩,
    ⟨.polynomial 4,[62, 8, 61, 53, 35],⟨areaIndex (2,3,9),true,(617/5000)⟩⟩, ⟨.polynomial 5,[16, 55, 5, 57, 38],⟨areaIndex (2,6,8),true,(243813/1000000)⟩⟩,
    ⟨.polynomial 21,[72, 52, 8, 63, 40],⟨areaIndex (0,3,8),true,(273/2000)⟩⟩, ⟨.polynomial 7,[9, 3, 69, 53, 43],⟨areaIndex (3,4,6),true,(203033/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 49, 53, 4, 37],⟨areaIndex (4,6,9),true,(137493/1000000)⟩⟩, ⟨.polynomial 22,[65, 49, 61, 6, 40],⟨areaIndex (4,5,6),true,(10169/50000)⟩⟩,
    ⟨.polynomial 23,[75, 0, 72, 62, 8],⟨areaIndex (0,5,6),true,(93359/500000)⟩⟩, ⟨.polynomial 9,[76, 7, 73, 5, 10],⟨areaIndex (2,4,6),true,(92241/500000)⟩⟩,
    ⟨.polynomial 24,[64, 55, 60, 2, 10],⟨areaIndex (5,6,7),true,(101299/1000000)⟩⟩, ⟨.polynomial 15,[8, 54, 17, 58, 40],⟨areaIndex (2,4,9),true,(86549/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(86549/500000)⟩, ⟨areaIndex (5,6,7),true,(101299/1000000)⟩, ⟨areaIndex (2,4,6),true,(92241/500000)⟩,
    ⟨areaIndex (0,5,6),true,(93359/500000)⟩, ⟨areaIndex (4,5,6),true,(10169/50000)⟩, ⟨areaIndex (4,6,9),true,(137493/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(203033/1000000)⟩, ⟨areaIndex (0,3,8),true,(273/2000)⟩, ⟨areaIndex (2,6,8),true,(243813/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(617/5000)⟩, ⟨areaIndex (4,6,8),true,(75277/250000)⟩, ⟨areaIndex (4,5,8),true,(422037/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 16,[0, 52, 63, 55, 32],⟨areaIndex (2,8,9),true,(170797/1000000)⟩⟩, ⟨.polynomial 16,[1, 53, 64, 56, 16],⟨areaIndex (4,5,9),true,(18653/62500)⟩⟩,
    ⟨.polynomial 25,[11, 1],⟨areaIndex (2,4,9),true,(88259/500000)⟩⟩, ⟨.polynomial 0,[52, 6, 57],⟨areaIndex (0,6,8),false,(134687/250000)⟩⟩,
    ⟨.polynomial 19,[51, 70, 8],⟨areaIndex (2,4,6),false,(2587/6250)⟩⟩, ⟨.polynomial 26,[2, 4, 60],⟨areaIndex (2,4,8),true,(88063/200000)⟩⟩,
    ⟨.polynomial 27,[71, 68, 7],⟨areaIndex (2,5,6),true,(287299/1000000)⟩⟩, ⟨.polynomial 3,[5, 62, 59],⟨areaIndex (4,5,8),true,(15139/31250)⟩⟩,
    ⟨.polynomial 20,[13, 63, 59],⟨areaIndex (4,6,8),true,(323493/1000000)⟩⟩, ⟨.polynomial 4,[81, 8, 80, 72, 54],⟨areaIndex (2,3,9),true,(5007/40000)⟩⟩,
    ⟨.polynomial 5,[12, 74, 4, 3, 57],⟨areaIndex (2,6,8),true,(283981/1000000)⟩⟩, ⟨.polynomial 7,[27, 2, 87, 71, 61],⟨areaIndex (3,4,6),true,(53867/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(53867/250000)⟩, ⟨areaIndex (2,6,8),true,(283981/1000000)⟩, ⟨areaIndex (2,3,9),true,(5007/40000)⟩,
    ⟨areaIndex (4,6,8),true,(323493/1000000)⟩, ⟨areaIndex (4,5,8),true,(15139/31250)⟩, ⟨areaIndex (2,5,6),true,(287299/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(88063/200000)⟩, ⟨areaIndex (2,4,6),false,(2587/6250)⟩, ⟨areaIndex (0,6,8),false,(134687/250000)⟩,
    ⟨areaIndex (2,4,9),true,(88259/500000)⟩, ⟨areaIndex (4,5,9),true,(18653/62500)⟩, ⟨areaIndex (2,8,9),true,(170797/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 8,[0, 67, 71, 3, 55],⟨areaIndex (4,6,9),true,(146989/1000000)⟩⟩, ⟨.polynomial 22,[83, 67, 6, 5, 58],⟨areaIndex (4,5,6),true,(227293/1000000)⟩⟩,
    ⟨.polynomial 23,[93, 0, 90, 7, 9],⟨areaIndex (0,5,6),true,(43551/200000)⟩⟩, ⟨.polynomial 9,[94, 6, 91, 4, 11],⟨areaIndex (2,4,6),true,(216547/1000000)⟩⟩,
    ⟨.polynomial 24,[9, 73, 78, 2, 11],⟨areaIndex (5,6,7),true,(115619/1000000)⟩⟩, ⟨.polynomial 15,[7, 72, 16, 76, 58],⟨areaIndex (2,4,9),true,(177583/1000000)⟩⟩,
    ⟨.polynomial 16,[0, 70, 81, 73, 50],⟨areaIndex (2,8,9),true,(1073/6250)⟩⟩, ⟨.polynomial 16,[1, 71, 82, 74, 34],⟨areaIndex (4,5,9),true,(299991/1000000)⟩⟩,
    ⟨.polynomial 25,[10, 1],⟨areaIndex (2,4,9),true,(178113/1000000)⟩⟩, ⟨.polynomial 0,[70, 6, 75],⟨areaIndex (0,6,8),false,(507711/1000000)⟩⟩,
    ⟨.polynomial 19,[6, 15, 8],⟨areaIndex (2,4,5),true,(731139/1000000)⟩⟩, ⟨.polynomial 19,[70, 16, 9],⟨areaIndex (2,4,6),false,(95427/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(95427/250000)⟩, ⟨areaIndex (2,4,5),true,(731139/1000000)⟩, ⟨areaIndex (0,6,8),false,(507711/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(178113/1000000)⟩, ⟨areaIndex (4,5,9),true,(299991/1000000)⟩, ⟨areaIndex (2,8,9),true,(1073/6250)⟩,
    ⟨areaIndex (2,4,9),true,(177583/1000000)⟩, ⟨areaIndex (5,6,7),true,(115619/1000000)⟩, ⟨areaIndex (2,4,6),true,(216547/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(43551/200000)⟩, ⟨areaIndex (4,5,6),true,(227293/1000000)⟩, ⟨areaIndex (4,6,9),true,(146989/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 26,[3, 5, 79],⟨areaIndex (2,4,8),true,(442793/1000000)⟩⟩, ⟨.polynomial 27,[90, 87, 8],⟨areaIndex (2,5,6),true,(301619/1000000)⟩⟩,
    ⟨.polynomial 1,[71, 0, 80],⟨areaIndex (2,6,8),false,(501681/1000000)⟩⟩, ⟨.polynomial 3,[7, 82, 79],⟨areaIndex (4,5,8),true,(485991/1000000)⟩⟩,
    ⟨.polynomial 20,[15, 83, 79],⟨areaIndex (4,6,8),true,(332989/1000000)⟩⟩, ⟨.polynomial 28,[101, 4, 100, 6, 74],⟨areaIndex (2,3,4),true,(42739/200000)⟩⟩,
    ⟨.polynomial 5,[14, 94, 5, 4, 77],⟨areaIndex (2,6,8),true,(316677/1000000)⟩⟩, ⟨.polynomial 7,[47, 2, 107, 91, 81],⟨areaIndex (3,4,6),true,(220743/1000000)⟩⟩,
    ⟨.polynomial 29,[2, 87, 7, 91, 75],⟨areaIndex (2,4,9),true,(89521/500000)⟩⟩, ⟨.polynomial 8,[1, 88, 92, 4, 76],⟨areaIndex (4,6,9),true,(151017/1000000)⟩⟩,
    ⟨.polynomial 22,[11, 88, 8, 6, 79],⟨areaIndex (4,5,6),true,(119703/500000)⟩⟩, ⟨.polynomial 23,[114, 0, 111, 9, 11],⟨areaIndex (0,5,6),true,(124237/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(124237/500000)⟩, ⟨areaIndex (4,5,6),true,(119703/500000)⟩, ⟨areaIndex (4,6,9),true,(151017/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(89521/500000)⟩, ⟨areaIndex (3,4,6),true,(220743/1000000)⟩, ⟨areaIndex (2,6,8),true,(316677/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(42739/200000)⟩, ⟨areaIndex (4,6,8),true,(332989/1000000)⟩, ⟨areaIndex (4,5,8),true,(485991/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(501681/1000000)⟩, ⟨areaIndex (2,5,6),true,(301619/1000000)⟩, ⟨areaIndex (2,4,8),true,(442793/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 9,[115, 7, 112, 5, 12],⟨areaIndex (0,6,8),true,(64109/200000)⟩⟩, ⟨.polynomial 9,[116, 8, 113, 6, 15],⟨areaIndex (2,4,6),true,(240993/1000000)⟩⟩,
    ⟨.polynomial 24,[12, 95, 100, 3, 14],⟨areaIndex (5,6,7),true,(16477/125000)⟩⟩, ⟨.polynomial 11,[1, 93, 13, 10, 12],⟨areaIndex (4,5,6),true,(244873/1000000)⟩⟩,
    ⟨.polynomial 30,[47, 11, 3, 100, 90],⟨areaIndex (3,6,8),true,(23241/125000)⟩⟩, ⟨.polynomial 16,[8, 93, 104, 96, 73],⟨areaIndex (2,8,9),true,(171967/1000000)⟩⟩,
    ⟨.polynomial 16,[9, 94, 105, 97, 57],⟨areaIndex (4,5,9),true,(150247/500000)⟩⟩, ⟨.polynomial 0,[92, 7, 97],⟨areaIndex (0,6,8),false,(7453/15625)⟩⟩,
    ⟨.polynomial 19,[6, 18, 4],⟨areaIndex (2,4,5),true,(157497/200000)⟩⟩, ⟨.polynomial 19,[92, 19, 5],⟨areaIndex (2,4,6),false,(21863/62500)⟩⟩,
    ⟨.polynomial 19,[93, 8, 6],⟨areaIndex (2,5,6),false,(205217/500000)⟩⟩, ⟨.polynomial 26,[14, 5, 102],⟨areaIndex (2,4,8),true,(444009/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(444009/1000000)⟩, ⟨areaIndex (2,5,6),false,(205217/500000)⟩, ⟨areaIndex (2,4,6),false,(21863/62500)⟩,
    ⟨areaIndex (2,4,5),true,(157497/200000)⟩, ⟨areaIndex (0,6,8),false,(7453/15625)⟩, ⟨areaIndex (4,5,9),true,(150247/500000)⟩,
    ⟨areaIndex (2,8,9),true,(171967/1000000)⟩, ⟨areaIndex (3,6,8),true,(23241/125000)⟩, ⟨areaIndex (4,5,6),true,(244873/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(16477/125000)⟩, ⟨areaIndex (2,4,6),true,(240993/1000000)⟩, ⟨areaIndex (0,6,8),true,(64109/200000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 27,[113, 110, 9],⟨areaIndex (2,5,6),true,(39727/125000)⟩⟩, ⟨.polynomial 27,[2, 114, 111],⟨areaIndex (5,6,7),false,(112217/500000)⟩⟩,
    ⟨.polynomial 1,[1, 19, 104],⟨areaIndex (2,5,8),true,(727493/1000000)⟩⟩, ⟨.polynomial 1,[96, 2, 105],⟨areaIndex (2,6,8),false,(121371/250000)⟩⟩,
    ⟨.polynomial 31,[12, 109, 13],⟨areaIndex (4,5,7),true,(469689/1000000)⟩⟩, ⟨.polynomial 3,[10, 108, 105],⟨areaIndex (4,5,8),true,(243247/500000)⟩⟩,
    ⟨.polynomial 20,[20, 109, 105],⟨areaIndex (4,6,8),true,(337017/1000000)⟩⟩, ⟨.polynomial 28,[127, 7, 126, 10, 100],⟨areaIndex (2,3,4),true,(2749/12500)⟩⟩,
    ⟨.polynomial 5,[18, 5, 8, 7, 103],⟨areaIndex (2,6,8),true,(88261/250000)⟩⟩, ⟨.polynomial 29,[1, 112, 9, 116, 100],⟨areaIndex (2,4,9),true,(181071/1000000)⟩⟩,
    ⟨.polynomial 22,[13, 112, 9, 4, 103],⟨areaIndex (4,5,6),true,(254213/1000000)⟩⟩, ⟨.polynomial 9,[138, 4, 135, 2, 13],⟨areaIndex (0,6,8),true,(181329/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(181329/500000)⟩, ⟨areaIndex (4,5,6),true,(254213/1000000)⟩, ⟨areaIndex (2,4,9),true,(181071/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(88261/250000)⟩, ⟨areaIndex (2,3,4),true,(2749/12500)⟩, ⟨areaIndex (4,6,8),true,(337017/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(243247/500000)⟩, ⟨areaIndex (4,5,7),true,(469689/1000000)⟩, ⟨areaIndex (2,6,8),false,(121371/250000)⟩,
    ⟨areaIndex (2,5,8),true,(727493/1000000)⟩, ⟨areaIndex (5,6,7),false,(112217/500000)⟩, ⟨areaIndex (2,5,6),true,(39727/125000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 9,[139, 5, 136, 3, 16],⟨areaIndex (2,4,6),true,(6649/25000)⟩⟩, ⟨.polynomial 9,[17, 15, 137, 4, 6],⟨areaIndex (0,2,6),false,(397673/1000000)⟩⟩,
    ⟨.polynomial 10,[141, 116, 2, 13, 10],⟨areaIndex (0,5,6),true,(58171/200000)⟩⟩, ⟨.polynomial 32,[136, 6, 3, 125, 1],⟨areaIndex (6,7,8),true,(83687/500000)⟩⟩,
    ⟨.polynomial 33,[141, 9, 140, 23, 20],⟨areaIndex (3,4,6),true,(233377/1000000)⟩⟩, ⟨.polynomial 34,[141, 1, 138, 10, 21],⟨areaIndex (4,6,7),true,(49171/500000)⟩⟩,
    ⟨.polynomial 24,[17, 0, 128, 7, 20],⟨areaIndex (5,6,7),true,(156933/1000000)⟩⟩, ⟨.polynomial 11,[6, 121, 18, 12, 15],⟨areaIndex (4,5,6),true,(271571/1000000)⟩⟩,
    ⟨.polynomial 35,[133, 2, 130, 15, 18],⟨areaIndex (2,4,7),true,(117689/500000)⟩⟩, ⟨.polynomial 16,[11, 121, 132, 124, 101],⟨areaIndex (2,8,9),true,(172367/1000000)⟩⟩,
    ⟨.polynomial 16,[12, 122, 133, 125, 85],⟨areaIndex (4,5,9),true,(37649/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[6, 16, 110, 109, 108, 107],⟨areaIndex (4,6,9),true,(77781/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(77781/500000)⟩, ⟨areaIndex (4,5,9),true,(37649/125000)⟩, ⟨areaIndex (2,8,9),true,(172367/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(117689/500000)⟩, ⟨areaIndex (4,5,6),true,(271571/1000000)⟩, ⟨areaIndex (5,6,7),true,(156933/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(49171/500000)⟩, ⟨areaIndex (3,4,6),true,(233377/1000000)⟩, ⟨areaIndex (6,7,8),true,(83687/500000)⟩,
    ⟨areaIndex (0,5,6),true,(58171/200000)⟩, ⟨areaIndex (0,2,6),false,(397673/1000000)⟩, ⟨areaIndex (2,4,6),true,(6649/25000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 36,[148, 9, 4],⟨areaIndex (0,4,5),true,(327713/500000)⟩⟩, ⟨.polynomial 0,[122, 13, 127],⟨areaIndex (0,5,6),false,(45351/125000)⟩⟩,
    ⟨.polynomial 19,[13, 25, 6],⟨areaIndex (2,4,5),true,(855347/1000000)⟩⟩, ⟨.polynomial 19,[122, 26, 7],⟨areaIndex (2,4,6),false,(306913/1000000)⟩⟩,
    ⟨.polynomial 19,[123, 15, 8],⟨areaIndex (2,5,6),false,(358769/1000000)⟩⟩, ⟨.polynomial 37,[124, 8, 142],⟨areaIndex (4,5,7),false,(283961/500000)⟩⟩,
    ⟨.polynomial 26,[20, 8, 133],⟨areaIndex (2,4,8),true,(223219/500000)⟩⟩, ⟨.polynomial 27,[144, 141, 12],⟨areaIndex (2,5,6),true,(342933/1000000)⟩⟩,
    ⟨.polynomial 27,[3, 142, 13],⟨areaIndex (2,5,7),false,(27209/250000)⟩⟩, ⟨.polynomial 27,[4, 146, 143],⟨areaIndex (5,6,7),false,(172769/1000000)⟩⟩,
    ⟨.polynomial 3,[11, 137, 134],⟨areaIndex (4,5,8),true,(60899/125000)⟩⟩, ⟨.polynomial 20,[11, 138, 134],⟨areaIndex (4,6,8),true,(170781/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(170781/500000)⟩, ⟨areaIndex (4,5,8),true,(60899/125000)⟩, ⟨areaIndex (5,6,7),false,(172769/1000000)⟩,
    ⟨areaIndex (2,5,7),false,(27209/250000)⟩, ⟨areaIndex (2,5,6),true,(342933/1000000)⟩, ⟨areaIndex (2,4,8),true,(223219/500000)⟩,
    ⟨areaIndex (4,5,7),false,(283961/500000)⟩, ⟨areaIndex (2,5,6),false,(358769/1000000)⟩, ⟨areaIndex (2,4,6),false,(306913/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(855347/1000000)⟩, ⟨areaIndex (0,5,6),false,(45351/125000)⟩, ⟨areaIndex (0,4,5),true,(327713/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 38,[9, 146, 23, 149, 7],⟨areaIndex (2,4,7),true,(36333/125000)⟩⟩, ⟨.polynomial 39,[12, 0, 160, 10, 7],⟨areaIndex (0,2,4),true,(118879/250000)⟩⟩,
    ⟨.polynomial 40,[0, 2, 162, 7, 10],⟨areaIndex (0,4,8),true,(664477/1000000)⟩⟩, ⟨.polynomial 40,[137, 11, 163, 8, 3],⟨areaIndex (0,2,4),false,(530317/1000000)⟩⟩,
    ⟨.polynomial 41,[163, 9, 1, 3, 0],⟨areaIndex (4,7,8),true,(221243/500000)⟩⟩, ⟨.polynomial 42,[165, 0, 164, 5, 139],⟨areaIndex (4,6,7),true,(100509/1000000)⟩⟩,
    ⟨.polynomial 43,[15, 0, 5, 22, 14],⟨areaIndex (4,5,7),true,(107461/200000)⟩⟩, ⟨.polynomial 43,[15, 13, 6, 23, 16],⟨areaIndex (4,6,7),false,(22299/200000)⟩⟩,
    ⟨.polynomial 43,[16, 14, 17, 2, 7],⟨areaIndex (4,5,6),false,(3039/10000)⟩⟩, ⟨.polynomial 44,[13, 2, 12, 0, 11],⟨areaIndex (2,4,5),true,(437533/500000)⟩⟩,
    ⟨.polynomial 22,[0, 148, 14, 11, 139],⟨areaIndex (4,5,6),true,(277201/1000000)⟩⟩, ⟨.polynomial 23,[174, 0, 171, 15, 21],⟨areaIndex (2,4,6),true,(301073/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(301073/1000000)⟩, ⟨areaIndex (4,5,6),true,(277201/1000000)⟩, ⟨areaIndex (2,4,5),true,(437533/500000)⟩,
    ⟨areaIndex (4,5,6),false,(3039/10000)⟩, ⟨areaIndex (4,6,7),false,(22299/200000)⟩, ⟨areaIndex (4,5,7),true,(107461/200000)⟩,
    ⟨areaIndex (4,6,7),true,(100509/1000000)⟩, ⟨areaIndex (4,7,8),true,(221243/500000)⟩, ⟨areaIndex (0,2,4),false,(530317/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(664477/1000000)⟩, ⟨areaIndex (0,2,4),true,(118879/250000)⟩, ⟨areaIndex (2,4,7),true,(36333/125000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 23,[22, 20, 172, 16, 1],⟨areaIndex (0,2,6),false,(286643/1000000)⟩⟩, ⟨.polynomial 45,[173, 159, 170, 1, 5],⟨areaIndex (0,2,6),true,(328703/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(328703/1000000)⟩, ⟨areaIndex (0,2,6),false,(286643/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,2,6)) (low := (328703/1000000)) (high := (286643/1000000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmpppmpmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
