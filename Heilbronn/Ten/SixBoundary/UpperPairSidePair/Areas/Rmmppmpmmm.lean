module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmpmmm

/-! Scalar-area row `rmmppmpmmm` of the six-contact IIRR proof. -/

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


namespace rmmppmpmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,5⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨5,0,3,4,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.quad (2,8,4,5) [6, 7, 9] true)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.quad (3,8,4,5) [6, 7, 9] true)

def clause24 : Clause := [(rel24.index facts true).getD []]

def terms25 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply signed_clause hs terms25 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel26 : Relation := (.fan (0,2,8) 9)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.fan (2,4,8) 9)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.fan (2,5,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (4,5,7) 6)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.fan (3,4,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (3,4,5) 7)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨4,0,3,6,7⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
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
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 7, 9] true (by decide +kernel),
    clause25_holds p hs,
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[13, 36, 25],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[13, 43, 24],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[14, 40, 24],⟨areaIndex (0,4,7),false,(384997/1000000)⟩⟩, ⟨.polynomial 2,[15, 44, 41],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 3,[10, 29, 21],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 4,[55, 49, 54, 51, 21],⟨areaIndex (0,3,5),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 5,[56, 49, 54, 52, 20],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 6,[0, 46, 55, 51, 18],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 7,[0, 48, 55, 52, 18],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩, ⟨.polynomial 7,[1, 49, 56, 53, 25],⟨areaIndex (0,5,8),true,(11997/40000)⟩⟩,
    ⟨.polynomial 8,[54, 47, 52, 48, 8],⟨areaIndex (0,4,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 9,[61, 43, 3, 46, 27],⟨areaIndex (2,3,5),true,(108731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(108731/1000000)⟩, ⟨areaIndex (0,4,7),true,(128181/1000000)⟩, ⟨areaIndex (0,5,8),true,(11997/40000)⟩,
    ⟨areaIndex (0,2,4),true,(123703/500000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(108407/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(384997/1000000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[6, 40, 57, 41, 18],⟨areaIndex (0,3,4),true,(297641/1000000)⟩⟩, ⟨.polynomial 10,[7, 41, 58, 42, 28],⟨areaIndex (3,5,8),true,(283151/1000000)⟩⟩,
    ⟨.polynomial 11,[2, 41, 47, 43, 9],⟨areaIndex (2,3,4),true,(65931/500000)⟩⟩, ⟨.polynomial 12,[44, 40, 42, 1, 22],⟨areaIndex (3,5,9),true,(53299/200000)⟩⟩,
    ⟨.polynomial 13,[3, 37, 60, 44, 24],⟨areaIndex (0,4,8),true,(253981/1000000)⟩⟩, ⟨.polynomial 14,[61, 36, 6, 40, 13],⟨areaIndex (0,4,6),true,(133911/1000000)⟩⟩,
    ⟨.polynomial 15,[3, 36, 49, 45, 25],⟨areaIndex (2,4,9),true,(112053/1000000)⟩⟩, ⟨.polynomial 16,[48, 37, 46, 40, 26],⟨areaIndex (4,5,9),true,(53659/250000)⟩⟩,
    ⟨.polynomial 17,[12, 49, 64, 8, 29],⟨areaIndex (0,3,5),true,(7901/50000)⟩⟩, ⟨.polynomial 18,[0, 43, 65, 47, 29],⟨areaIndex (0,5,7),true,(31167/250000)⟩⟩,
    ⟨.polynomial 19,[1, 2, 66, 6, 30],⟨areaIndex (0,5,9),true,(125589/500000)⟩⟩, ⟨.polynomial 20,[1, 42, 60, 45, 20],⟨areaIndex (5,6,7),true,(9751/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(9751/100000)⟩, ⟨areaIndex (0,5,9),true,(125589/500000)⟩, ⟨areaIndex (0,5,7),true,(31167/250000)⟩,
    ⟨areaIndex (0,3,5),true,(7901/50000)⟩, ⟨areaIndex (4,5,9),true,(53659/250000)⟩, ⟨areaIndex (2,4,9),true,(112053/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(133911/1000000)⟩, ⟨areaIndex (0,4,8),true,(253981/1000000)⟩, ⟨areaIndex (3,5,9),true,(53299/200000)⟩,
    ⟨areaIndex (2,3,4),true,(65931/500000)⟩, ⟨areaIndex (3,5,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(297641/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[7, 54, 60, 55, 28],⟨areaIndex (0,2,8),true,(79947/250000)⟩⟩, ⟨.polynomial 22,[2, 50, 61, 9, 24],⟨areaIndex (5,8,9),true,(131741/1000000)⟩⟩,
    ⟨.polynomial 23,[31],⟨areaIndex (2,5,8),true,(181919/500000)⟩⟩, ⟨.polynomial 24,[32],⟨areaIndex (3,5,8),true,(181919/500000)⟩⟩,
    ⟨.polynomial 24,[34],⟨areaIndex (4,5,8),true,(134913/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[79, 20, 4, 32, 31, 30, 29],⟨areaIndex (0,2,9),true,(98481/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[9, 74, 20, 33, 32, 31, 30],⟨areaIndex (0,5,9),true,(342897/1000000)⟩⟩, ⟨.polynomial 25,[14, 67],⟨areaIndex (0,3,8),true,(89247/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[20, 64, 5, 35, 34, 33, 32],⟨areaIndex (2,5,9),true,(84481/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[62, 5, 36, 35, 34, 33],⟨areaIndex (3,5,9),true,(288501/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[40, 5, 37, 36, 35, 34],⟨areaIndex (5,8,9),false,(134149/500000)⟩⟩, ⟨.polynomial 26,[5, 71, 65],⟨areaIndex (0,2,8),true,(191481/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(191481/500000)⟩, ⟨areaIndex (5,8,9),false,(134149/500000)⟩, ⟨areaIndex (3,5,9),true,(288501/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84481/250000)⟩, ⟨areaIndex (0,3,8),true,(89247/250000)⟩, ⟨areaIndex (0,5,9),true,(342897/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(98481/500000)⟩, ⟨areaIndex (4,5,8),true,(134913/500000)⟩, ⟨areaIndex (3,5,8),true,(181919/500000)⟩,
    ⟨areaIndex (2,5,8),true,(181919/500000)⟩, ⟨areaIndex (5,8,9),true,(131741/1000000)⟩, ⟨areaIndex (0,2,8),true,(79947/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 1,[48, 18, 59],⟨areaIndex (0,5,6),false,(265043/500000)⟩⟩, ⟨.polynomial 2,[49, 15, 59],⟨areaIndex (0,4,7),false,(353329/1000000)⟩⟩,
    ⟨.polynomial 2,[50, 27, 16],⟨areaIndex (4,5,7),false,(126037/250000)⟩⟩, ⟨.polynomial 27,[20, 69, 57],⟨areaIndex (2,4,8),true,(298053/1000000)⟩⟩,
    ⟨.polynomial 28,[7, 70, 14],⟨areaIndex (2,5,8),true,(112533/200000)⟩⟩, ⟨.polynomial 3,[7, 66, 15],⟨areaIndex (3,5,8),true,(256621/500000)⟩⟩,
    ⟨.polynomial 3,[48, 67, 16],⟨areaIndex (3,5,9),false,(527411/1000000)⟩⟩, ⟨.polynomial 29,[66, 62, 19],⟨areaIndex (4,5,7),true,(28351/100000)⟩⟩,
    ⟨.polynomial 6,[35, 83, 92, 88, 55],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩, ⟨.polynomial 7,[0, 28, 9, 89, 55],⟨areaIndex (0,2,4),true,(178959/500000)⟩⟩,
    ⟨.polynomial 8,[90, 83, 28, 24, 9],⟨areaIndex (0,4,7),true,(153251/1000000)⟩⟩, ⟨.polynomial 9,[97, 79, 2, 32, 63],⟨areaIndex (2,3,5),true,(116489/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(116489/1000000)⟩, ⟨areaIndex (0,4,7),true,(153251/1000000)⟩, ⟨areaIndex (0,2,4),true,(178959/500000)⟩,
    ⟨areaIndex (0,2,5),true,(106969/1000000)⟩, ⟨areaIndex (4,5,7),true,(28351/100000)⟩, ⟨areaIndex (3,5,9),false,(527411/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(256621/500000)⟩, ⟨areaIndex (2,5,8),true,(112533/200000)⟩, ⟨areaIndex (2,4,8),true,(298053/1000000)⟩,
    ⟨areaIndex (4,5,7),false,(126037/250000)⟩, ⟨areaIndex (0,4,7),false,(353329/1000000)⟩, ⟨areaIndex (0,5,6),false,(265043/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 10,[27, 76, 16, 77, 54],⟨areaIndex (0,3,4),true,(388003/1000000)⟩⟩, ⟨.polynomial 11,[1, 76, 82, 78, 6],⟨areaIndex (2,3,4),true,(35729/250000)⟩⟩,
    ⟨.polynomial 12,[79, 75, 77, 8, 57],⟨areaIndex (3,5,9),true,(329247/1000000)⟩⟩, ⟨.polynomial 13,[2, 22, 95, 79, 59],⟨areaIndex (0,4,8),true,(68473/200000)⟩⟩,
    ⟨.polynomial 30,[96, 72, 34, 76, 63],⟨areaIndex (4,5,6),true,(94073/1000000)⟩⟩, ⟨.polynomial 14,[97, 72, 6, 0, 14],⟨areaIndex (0,4,6),true,(78309/500000)⟩⟩,
    ⟨.polynomial 15,[4, 72, 14, 81, 61],⟨areaIndex (2,4,9),true,(15033/125000)⟩⟩, ⟨.polynomial 17,[10, 84, 99, 7, 64],⟨areaIndex (0,3,5),true,(86511/500000)⟩⟩,
    ⟨.polynomial 31,[11, 27, 100, 15, 65],⟨areaIndex (0,5,8),true,(46787/100000)⟩⟩, ⟨.polynomial 18,[1, 13, 101, 83, 65],⟨areaIndex (0,5,7),true,(130367/1000000)⟩⟩,
    ⟨.polynomial 20,[0, 77, 95, 14, 20],⟨areaIndex (5,6,7),true,(13617/125000)⟩⟩, ⟨.polynomial 21,[7, 89, 95, 19, 63],⟨areaIndex (0,2,8),true,(1537/4000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(1537/4000)⟩, ⟨areaIndex (5,6,7),true,(13617/125000)⟩, ⟨areaIndex (0,5,7),true,(130367/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(46787/100000)⟩, ⟨areaIndex (0,3,5),true,(86511/500000)⟩, ⟨areaIndex (2,4,9),true,(15033/125000)⟩,
    ⟨areaIndex (0,4,6),true,(78309/500000)⟩, ⟨areaIndex (4,5,6),true,(94073/1000000)⟩, ⟨areaIndex (0,4,8),true,(68473/200000)⟩,
    ⟨areaIndex (3,5,9),true,(329247/1000000)⟩, ⟨areaIndex (2,3,4),true,(35729/250000)⟩, ⟨areaIndex (0,3,4),true,(388003/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 32,[8, 85, 96, 88, 73],⟨areaIndex (4,8,9),true,(13099/125000)⟩⟩, ⟨.polynomial 22,[30, 86, 97, 10, 26],⟨areaIndex (0,3,9),true,(29123/125000)⟩⟩,
    ⟨.polynomial 22,[31, 87, 98, 11, 61],⟨areaIndex (5,8,9),true,(42763/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[113, 17, 3, 66, 65, 64, 63],⟨areaIndex (0,2,9),true,(122341/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[8, 108, 7, 67, 66, 65, 64],⟨areaIndex (0,5,9),true,(1236/3125)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[17, 97, 24, 68, 67, 66, 65],⟨areaIndex (2,5,9),true,(98919/250000)⟩⟩,
    ⟨.polynomial 26,[2, 102, 96],⟨areaIndex (0,2,8),true,(215341/500000)⟩⟩, ⟨.polynomial 0,[5, 103, 92],⟨areaIndex (0,3,8),true,(52373/125000)⟩⟩,
    ⟨.polynomial 1,[80, 14, 15],⟨areaIndex (0,5,6),false,(253153/500000)⟩⟩, ⟨.polynomial 2,[81, 11, 25],⟨areaIndex (0,4,7),false,(4289/12500)⟩⟩,
    ⟨.polynomial 2,[82, 23, 12],⟨areaIndex (4,5,7),false,(473379/1000000)⟩⟩, ⟨.polynomial 27,[16, 101, 10],⟨areaIndex (2,4,8),true,(39757/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39757/125000)⟩, ⟨areaIndex (4,5,7),false,(473379/1000000)⟩, ⟨areaIndex (0,4,7),false,(4289/12500)⟩,
    ⟨areaIndex (0,5,6),false,(253153/500000)⟩, ⟨areaIndex (0,3,8),true,(52373/125000)⟩, ⟨areaIndex (0,2,8),true,(215341/500000)⟩,
    ⟨areaIndex (2,5,9),true,(98919/250000)⟩, ⟨areaIndex (0,5,9),true,(1236/3125)⟩, ⟨areaIndex (0,2,9),true,(122341/500000)⟩,
    ⟨areaIndex (5,8,9),true,(42763/250000)⟩, ⟨areaIndex (0,3,9),true,(29123/125000)⟩, ⟨areaIndex (4,8,9),true,(13099/125000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 28,[6, 102, 9],⟨areaIndex (2,5,8),true,(41233/62500)⟩⟩, ⟨.polynomial 33,[100, 98, 12],⟨areaIndex (3,4,8),true,(36349/125000)⟩⟩,
    ⟨.polynomial 3,[23, 99, 11],⟨areaIndex (3,5,8),true,(593299/1000000)⟩⟩, ⟨.polynomial 3,[81, 100, 12],⟨areaIndex (3,5,9),false,(4881/10000)⟩⟩,
    ⟨.polynomial 29,[23, 95, 17],⟨areaIndex (4,5,7),true,(296009/1000000)⟩⟩, ⟨.polynomial 6,[31, 116, 125, 121, 88],⟨areaIndex (0,2,5),true,(59763/500000)⟩⟩,
    ⟨.polynomial 7,[0, 26, 11, 122, 88],⟨areaIndex (0,2,4),true,(83037/200000)⟩⟩, ⟨.polynomial 8,[123, 116, 25, 21, 10],⟨areaIndex (0,4,7),true,(167803/1000000)⟩⟩,
    ⟨.polynomial 34,[130, 5, 24, 114, 93],⟨areaIndex (2,3,5),true,(129239/1000000)⟩⟩, ⟨.polynomial 10,[25, 7, 13, 110, 87],⟨areaIndex (0,3,4),true,(453483/1000000)⟩⟩,
    ⟨.polynomial 11,[1, 109, 115, 111, 6],⟨areaIndex (2,3,4),true,(31371/200000)⟩⟩, ⟨.polynomial 12,[112, 108, 110, 8, 90],⟨areaIndex (3,5,9),true,(351081/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(351081/1000000)⟩, ⟨areaIndex (2,3,4),true,(31371/200000)⟩, ⟨areaIndex (0,3,4),true,(453483/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(129239/1000000)⟩, ⟨areaIndex (0,4,7),true,(167803/1000000)⟩, ⟨areaIndex (0,2,4),true,(83037/200000)⟩,
    ⟨areaIndex (0,2,5),true,(59763/500000)⟩, ⟨areaIndex (4,5,7),true,(296009/1000000)⟩, ⟨areaIndex (3,5,9),false,(4881/10000)⟩,
    ⟨areaIndex (3,5,8),true,(593299/1000000)⟩, ⟨areaIndex (3,4,8),true,(36349/125000)⟩, ⟨areaIndex (2,5,8),true,(41233/62500)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 35,[2, 7, 4, 113, 96],⟨areaIndex (3,4,7),true,(82791/250000)⟩⟩, ⟨.polynomial 13,[3, 56, 129, 11, 93],⟨areaIndex (0,4,8),true,(186017/500000)⟩⟩,
    ⟨.polynomial 30,[130, 106, 32, 110, 97],⟨areaIndex (4,5,6),true,(96653/1000000)⟩⟩, ⟨.polynomial 14,[131, 106, 7, 0, 16],⟨areaIndex (0,4,6),true,(42651/250000)⟩⟩,
    ⟨.polynomial 15,[5, 27, 16, 115, 95],⟨areaIndex (2,4,9),true,(26989/200000)⟩⟩, ⟨.polynomial 17,[11, 118, 133, 8, 98],⟨areaIndex (0,3,5),true,(192617/1000000)⟩⟩,
    ⟨.polynomial 31,[12, 61, 134, 17, 99],⟨areaIndex (0,5,8),true,(273403/500000)⟩⟩, ⟨.polynomial 18,[1, 14, 135, 117, 99],⟨areaIndex (0,5,7),true,(69753/500000)⟩⟩,
    ⟨.polynomial 20,[0, 111, 129, 15, 22],⟨areaIndex (5,6,7),true,(59021/500000)⟩⟩, ⟨.polynomial 32,[7, 118, 129, 19, 106],⟨areaIndex (4,8,9),true,(22357/200000)⟩⟩,
    ⟨.polynomial 36,[3, 119, 130, 19, 107],⟨areaIndex (5,8,9),true,(96139/500000)⟩⟩, ⟨.polynomial 37,[30, 125, 131, 29, 60],⟨areaIndex (0,2,9),true,(274251/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(274251/1000000)⟩, ⟨areaIndex (5,8,9),true,(96139/500000)⟩, ⟨areaIndex (4,8,9),true,(22357/200000)⟩,
    ⟨areaIndex (5,6,7),true,(59021/500000)⟩, ⟨areaIndex (0,5,7),true,(69753/500000)⟩, ⟨areaIndex (0,5,8),true,(273403/500000)⟩,
    ⟨areaIndex (0,3,5),true,(192617/1000000)⟩, ⟨areaIndex (2,4,9),true,(26989/200000)⟩, ⟨areaIndex (0,4,6),true,(42651/250000)⟩,
    ⟨areaIndex (4,5,6),true,(96653/1000000)⟩, ⟨areaIndex (0,4,8),true,(186017/500000)⟩, ⟨areaIndex (3,4,7),true,(82791/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 22,[31, 121, 132, 12, 61],⟨areaIndex (0,3,9),true,(258793/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[7, 141, 6, 100, 99, 98, 97],⟨areaIndex (0,5,9),true,(212977/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[17, 130, 25, 101, 100, 99, 98],⟨areaIndex (2,5,9),true,(427943/1000000)⟩⟩, ⟨.polynomial 26,[3, 135, 129],⟨areaIndex (0,2,8),true,(460251/1000000)⟩⟩,
    ⟨.polynomial 0,[3, 136, 125],⟨areaIndex (0,3,8),true,(444793/1000000)⟩⟩, ⟨.polynomial 1,[113, 13, 14],⟨areaIndex (0,5,6),false,(24487/50000)⟩⟩,
    ⟨.polynomial 27,[13, 132, 8],⟨areaIndex (2,4,8),true,(33973/100000)⟩⟩, ⟨.polynomial 28,[4, 133, 8],⟨areaIndex (2,5,8),true,(713221/1000000)⟩⟩,
    ⟨.polynomial 38,[19, 130, 27],⟨areaIndex (3,4,5),true,(720173/1000000)⟩⟩, ⟨.polynomial 38,[113, 131, 28],⟨areaIndex (3,4,7),false,(24117/50000)⟩⟩,
    ⟨.polynomial 38,[114, 21, 132],⟨areaIndex (4,5,7),false,(89437/200000)⟩⟩, ⟨.polynomial 33,[134, 132, 13],⟨areaIndex (3,4,8),true,(59557/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(59557/200000)⟩, ⟨areaIndex (4,5,7),false,(89437/200000)⟩, ⟨areaIndex (3,4,7),false,(24117/50000)⟩,
    ⟨areaIndex (3,4,5),true,(720173/1000000)⟩, ⟨areaIndex (2,5,8),true,(713221/1000000)⟩, ⟨areaIndex (2,4,8),true,(33973/100000)⟩,
    ⟨areaIndex (0,5,6),false,(24487/50000)⟩, ⟨areaIndex (0,3,8),true,(444793/1000000)⟩, ⟨areaIndex (0,2,8),true,(460251/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(427943/1000000)⟩, ⟨areaIndex (0,5,9),true,(212977/500000)⟩, ⟨areaIndex (0,3,9),true,(258793/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 3,[24, 133, 13],⟨areaIndex (3,5,8),true,(636359/1000000)⟩⟩, ⟨.polynomial 29,[22, 128, 16],⟨areaIndex (4,5,7),true,(61539/200000)⟩⟩,
    ⟨.polynomial 6,[31, 149, 158, 154, 121],⟨areaIndex (0,2,5),true,(126033/1000000)⟩⟩, ⟨.polynomial 7,[0, 25, 11, 155, 121],⟨areaIndex (0,2,4),true,(111887/250000)⟩⟩,
    ⟨.polynomial 8,[156, 149, 24, 20, 10],⟨areaIndex (0,4,7),true,(90193/500000)⟩⟩, ⟨.polynomial 34,[163, 4, 23, 147, 126],⟨areaIndex (2,3,5),true,(69903/500000)⟩⟩,
    ⟨.polynomial 10,[24, 6, 13, 9, 120],⟨areaIndex (0,3,4),true,(502141/1000000)⟩⟩, ⟨.polynomial 12,[10, 140, 142, 6, 122],⟨areaIndex (3,5,9),true,(369963/1000000)⟩⟩,
    ⟨.polynomial 39,[4, 87, 160, 13, 125],⟨areaIndex (0,4,8),true,(198891/500000)⟩⟩, ⟨.polynomial 40,[2, 30, 29, 12, 129],⟨areaIndex (3,4,6),true,(113209/500000)⟩⟩,
    ⟨.polynomial 35,[3, 8, 5, 13, 130],⟨areaIndex (3,4,7),true,(75143/200000)⟩⟩, ⟨.polynomial 35,[131, 13, 4, 9, 14],⟨areaIndex (0,4,7),false,(292463/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(292463/1000000)⟩, ⟨areaIndex (3,4,7),true,(75143/200000)⟩, ⟨areaIndex (3,4,6),true,(113209/500000)⟩,
    ⟨areaIndex (0,4,8),true,(198891/500000)⟩, ⟨areaIndex (3,5,9),true,(369963/1000000)⟩, ⟨areaIndex (0,3,4),true,(502141/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(69903/500000)⟩, ⟨areaIndex (0,4,7),true,(90193/500000)⟩, ⟨areaIndex (0,2,4),true,(111887/250000)⟩,
    ⟨areaIndex (0,2,5),true,(126033/1000000)⟩, ⟨areaIndex (4,5,7),true,(61539/200000)⟩, ⟨areaIndex (3,5,8),true,(636359/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 41,[5, 139, 7, 2, 14],⟨areaIndex (0,4,6),true,(181493/1000000)⟩⟩, ⟨.polynomial 30,[165, 141, 0, 145, 132],⟨areaIndex (4,5,6),true,(99479/1000000)⟩⟩,
    ⟨.polynomial 14,[166, 141, 9, 0, 15],⟨areaIndex (0,4,6),true,(184457/1000000)⟩⟩, ⟨.polynomial 17,[12, 18, 167, 9, 132],⟨areaIndex (0,3,5),true,(209517/1000000)⟩⟩,
    ⟨.polynomial 31,[13, 95, 168, 20, 133],⟨areaIndex (0,5,8),true,(73773/125000)⟩⟩, ⟨.polynomial 18,[1, 15, 169, 151, 133],⟨areaIndex (0,5,7),true,(148057/1000000)⟩⟩,
    ⟨.polynomial 20,[0, 145, 163, 16, 6],⟨areaIndex (5,6,7),true,(36231/250000)⟩⟩, ⟨.polynomial 32,[10, 152, 163, 19, 140],⟨areaIndex (4,8,9),true,(117307/1000000)⟩⟩,
    ⟨.polynomial 36,[3, 153, 164, 19, 141],⟨areaIndex (5,8,9),true,(41371/200000)⟩⟩, ⟨.polynomial 22,[31, 154, 165, 13, 94],⟨areaIndex (0,3,9),true,(17243/62500)⟩⟩,
    ⟨.polynomial 0,[0, 166, 155],⟨areaIndex (0,3,8),true,(7217/15625)⟩⟩, ⟨.polynomial 1,[143, 8, 9],⟨areaIndex (0,5,6),false,(473061/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(473061/1000000)⟩, ⟨areaIndex (0,3,8),true,(7217/15625)⟩, ⟨areaIndex (0,3,9),true,(17243/62500)⟩,
    ⟨areaIndex (5,8,9),true,(41371/200000)⟩, ⟨areaIndex (4,8,9),true,(117307/1000000)⟩, ⟨areaIndex (5,6,7),true,(36231/250000)⟩,
    ⟨areaIndex (0,5,7),true,(148057/1000000)⟩, ⟨areaIndex (0,5,8),true,(73773/125000)⟩, ⟨areaIndex (0,3,5),true,(209517/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(184457/1000000)⟩, ⟨areaIndex (4,5,6),true,(99479/1000000)⟩, ⟨areaIndex (0,4,6),true,(181493/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 38,[13, 158, 22],⟨areaIndex (3,4,5),true,(77641/100000)⟩⟩, ⟨.polynomial 38,[141, 159, 23],⟨areaIndex (3,4,7),false,(235327/500000)⟩⟩,
    ⟨.polynomial 38,[142, 15, 160],⟨areaIndex (4,5,7),false,(201317/500000)⟩⟩, ⟨.polynomial 33,[162, 160, 7],⟨areaIndex (3,4,8),true,(303307/1000000)⟩⟩,
    ⟨.polynomial 3,[20, 161, 7],⟨areaIndex (3,5,8),true,(334909/500000)⟩⟩, ⟨.polynomial 29,[15, 156, 10],⟨areaIndex (4,5,7),true,(337403/1000000)⟩⟩,
    ⟨.polynomial 29,[3, 16, 157],⟨areaIndex (5,6,7),false,(42031/200000)⟩⟩, ⟨.polynomial 6,[27, 178, 187, 183, 150],⟨areaIndex (0,2,5),true,(12971/100000)⟩⟩,
    ⟨.polynomial 8,[184, 177, 17, 14, 8],⟨areaIndex (0,4,7),true,(38833/200000)⟩⟩, ⟨.polynomial 34,[191, 4, 17, 175, 154],⟨areaIndex (2,3,5),true,(148299/1000000)⟩⟩,
    ⟨.polynomial 10,[18, 6, 11, 9, 148],⟨areaIndex (0,3,4),true,(561273/1000000)⟩⟩, ⟨.polynomial 35,[0, 5, 2, 10, 9],⟨areaIndex (0,4,5),true,(180667/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(180667/250000)⟩, ⟨areaIndex (0,3,4),true,(561273/1000000)⟩, ⟨areaIndex (2,3,5),true,(148299/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(38833/200000)⟩, ⟨areaIndex (0,2,5),true,(12971/100000)⟩, ⟨areaIndex (5,6,7),false,(42031/200000)⟩,
    ⟨areaIndex (4,5,7),true,(337403/1000000)⟩, ⟨areaIndex (3,5,8),true,(334909/500000)⟩, ⟨areaIndex (3,4,8),true,(303307/1000000)⟩,
    ⟨areaIndex (4,5,7),false,(201317/500000)⟩, ⟨areaIndex (3,4,7),false,(235327/500000)⟩, ⟨areaIndex (3,4,5),true,(77641/100000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 35,[156, 10, 1, 6, 11],⟨areaIndex (0,4,7),false,(8599/40000)⟩⟩, ⟨.polynomial 35,[157, 11, 2, 7, 4],⟨areaIndex (3,4,5),false,(859621/1000000)⟩⟩,
    ⟨.polynomial 17,[6, 13, 2, 4, 155],⟨areaIndex (0,3,5),true,(23193/100000)⟩⟩, ⟨.polynomial 18,[0, 9, 3, 173, 1],⟨areaIndex (0,5,7),true,(2644/15625)⟩⟩,
    ⟨.polynomial 20,[0, 167, 185, 10, 9],⟨areaIndex (0,4,7),true,(112097/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(112097/500000)⟩, ⟨areaIndex (0,5,7),true,(2644/15625)⟩, ⟨areaIndex (0,3,5),true,(23193/100000)⟩,
    ⟨areaIndex (3,4,5),false,(859621/1000000)⟩, ⟨areaIndex (0,4,7),false,(8599/40000)⟩] ++ state11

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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,4,7)) (low := (112097/500000)) (high := (8599/40000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmpmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
