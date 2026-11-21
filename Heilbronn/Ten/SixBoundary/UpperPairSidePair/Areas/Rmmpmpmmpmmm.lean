module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpmmm

/-! Scalar-area row `rmmpmpmmpmmm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,3,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨2,3,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨4,2,3,5,1⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨5,0,2,4,1⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,2,3,4,5⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨8,2,4,7,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.quad (4,7,9,8) [6] false)

def clause16 : Clause := [(rel16.index facts true).getD []]

def terms17 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply signed_clause hs terms17 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 9)).1
  change min (3*sarea (W 7) (W 9) (W 3)) (5*sarea (W 7) (W 9) (W 3)) + min (3*sarea (W 7) (W 9) (W 4)) (5*sarea (W 7) (W 9) (W 4)) + min (3*sarea (W 7) (W 9) (W 8)) (5*sarea (W 7) (W 9) (W 8)) ≤ 11*sarea (W 7) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 9) (W 3) ≤ 3*sarea (W 7) (W 9) (W 3) := by
    have hd : sarea (W 7) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 9) (W 4) ≤ 5*sarea (W 7) (W 9) (W 4) := by
    have hd : 0 < sarea (W 7) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (7,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 7) (W 9) (W 8) ≤ 5*sarea (W 7) (W 9) (W 8) := by
    have hd : 0 < sarea (W 7) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (7,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel18 : Relation := (.fan (0,5,9) 7)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.fan (2,4,7) 6)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.fan (2,5,8) 7)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.fan (2,5,8) 9)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.fan (2,7,8) 9)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.fan (3,7,8) 9)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨2,0,5,7,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨7,0,2,6,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause17_holds p hs,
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
    equation_clause hs rel28 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[14, 38, 28],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[12, 31, 25],⟨areaIndex (2,3,7),false,(3263/10000)⟩⟩,
    ⟨.polynomial 2,[12, 35, 32],⟨areaIndex (4,5,7),false,(5243/10000)⟩⟩, ⟨.polynomial 3,[50, 32, 49, 34, 10],⟨areaIndex (0,2,5),true,(23957/250000)⟩⟩,
    ⟨.polynomial 4,[41, 36, 40, 39, 12],⟨areaIndex (2,3,4),true,(19857/125000)⟩⟩, ⟨.polynomial 5,[40, 32, 17, 10, 14],⟨areaIndex (3,4,5),true,(380429/1000000)⟩⟩,
    ⟨.polynomial 6,[1, 23, 38, 31, 12],⟨areaIndex (2,4,9),true,(23883/200000)⟩⟩, ⟨.polynomial 7,[3, 28, 50, 42, 20],⟨areaIndex (2,5,1),true,(97033/1000000)⟩⟩,
    ⟨.polynomial 8,[43, 32, 38, 2, 19],⟨areaIndex (4,5,7),true,(39009/200000)⟩⟩, ⟨.polynomial 9,[39, 32, 38, 33, 20],⟨areaIndex (5,7,8),true,(22079/125000)⟩⟩,
    ⟨.polynomial 10,[43, 34, 40, 36, 7],⟨areaIndex (2,3,7),true,(98977/1000000)⟩⟩, ⟨.polynomial 11,[52, 39, 49, 40, 25],⟨areaIndex (5,8,9),true,(153543/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(153543/1000000)⟩, ⟨areaIndex (2,3,7),true,(98977/1000000)⟩, ⟨areaIndex (5,7,8),true,(22079/125000)⟩,
    ⟨areaIndex (4,5,7),true,(39009/200000)⟩, ⟨areaIndex (2,5,1),true,(97033/1000000)⟩, ⟨areaIndex (2,4,9),true,(23883/200000)⟩,
    ⟨areaIndex (3,4,5),true,(380429/1000000)⟩, ⟨areaIndex (2,3,4),true,(19857/125000)⟩, ⟨areaIndex (0,2,5),true,(23957/250000)⟩,
    ⟨areaIndex (4,5,7),false,(5243/10000)⟩, ⟨areaIndex (2,3,7),false,(3263/10000)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[44, 27, 40, 31, 16],⟨areaIndex (2,7,8),true,(837/2500)⟩⟩, ⟨.polynomial 13,[57, 41, 51, 6, 17],⟨areaIndex (0,2,9),true,(239049/1000000)⟩⟩,
    ⟨.polynomial 14,[7, 29, 42, 32, 18],⟨areaIndex (2,7,9),true,(239049/1000000)⟩⟩, ⟨.polynomial 15,[21],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩,
    ⟨.polynomial 16,[20],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[54, 52, 46, 20, 19, 18, 17],⟨areaIndex (2,5,9),true,(505363/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[42, 9, 8, 21, 20, 19, 18],⟨areaIndex (5,7,9),true,(143639/1000000)⟩⟩, ⟨.polynomial 17,[2, 34],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩,
    ⟨.polynomial 0,[6, 58, 48],⟨areaIndex (0,2,8),true,(425049/1000000)⟩⟩, ⟨.polynomial 18,[63, 60, 2],⟨areaIndex (0,5,9),true,(329639/1000000)⟩⟩,
    ⟨.polynomial 1,[11, 52, 46],⟨areaIndex (2,3,5),true,(284977/1000000)⟩⟩, ⟨.polynomial 2,[33, 53, 14],⟨areaIndex (2,4,7),false,(121651/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(121651/200000)⟩, ⟨areaIndex (2,3,5),true,(284977/1000000)⟩, ⟨areaIndex (0,5,9),true,(329639/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(425049/1000000)⟩, ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (5,7,9),true,(143639/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(505363/1000000)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩,
    ⟨areaIndex (2,7,9),true,(239049/1000000)⟩, ⟨areaIndex (0,2,9),true,(239049/1000000)⟩, ⟨areaIndex (2,7,8),true,(837/2500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 19,[0, 58, 44],⟨areaIndex (2,6,7),false,(84451/200000)⟩⟩, ⟨.polynomial 20,[33, 55, 12],⟨areaIndex (5,7,8),false,(937/2000)⟩⟩,
    ⟨.polynomial 21,[8, 54, 14],⟨areaIndex (2,5,8),true,(375953/500000)⟩⟩, ⟨.polynomial 22,[12, 55, 42],⟨areaIndex (2,7,8),true,(425049/1000000)⟩⟩,
    ⟨.polynomial 23,[8, 50, 43],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩, ⟨.polynomial 3,[76, 2, 8, 21, 36],⟨areaIndex (0,2,5),true,(11773/100000)⟩⟩,
    ⟨.polynomial 24,[0, 2, 9, 60, 38],⟨areaIndex (0,2,7),true,(99933/1000000)⟩⟩, ⟨.polynomial 8,[66, 55, 61, 15, 42],⟨areaIndex (4,5,7),true,(199143/1000000)⟩⟩,
    ⟨.polynomial 25,[1, 48, 72, 4, 7],⟨areaIndex (0,7,8),true,(37/320)⟩⟩, ⟨.polynomial 26,[75, 4, 0, 57, 7],⟨areaIndex (0,3,7),true,(105967/1000000)⟩⟩,
    ⟨.polynomial 27,[64, 5, 6, 58, 8],⟨areaIndex (2,3,7),true,(167389/1000000)⟩⟩, ⟨.polynomial 27,[65, 6, 7, 59, 33],⟨areaIndex (5,7,8),true,(240337/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(240337/1000000)⟩, ⟨areaIndex (2,3,7),true,(167389/1000000)⟩, ⟨areaIndex (0,3,7),true,(105967/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(37/320)⟩, ⟨areaIndex (4,5,7),true,(199143/1000000)⟩, ⟨areaIndex (0,2,7),true,(99933/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(11773/100000)⟩, ⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (2,7,8),true,(425049/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(375953/500000)⟩, ⟨areaIndex (5,7,8),false,(937/2000)⟩, ⟨areaIndex (2,6,7),false,(84451/200000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 28,[14, 64, 74, 18, 35],⟨areaIndex (5,8,9),true,(192531/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[3, 82, 4, 40, 39, 38, 37],⟨areaIndex (0,7,9),true,(51353/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[15, 73, 11, 41, 40, 39, 38],⟨areaIndex (2,5,9),true,(523873/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[4, 72, 11, 42, 41, 40, 39],⟨areaIndex (2,7,9),true,(268099/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[64, 8, 4, 43, 42, 41, 40],⟨areaIndex (5,7,9),true,(16213/100000)⟩⟩, ⟨.polynomial 18,[83, 3, 0],⟨areaIndex (0,5,9),true,(89459/250000)⟩⟩,
    ⟨.polynomial 1,[7, 72, 66],⟨areaIndex (2,3,5),true,(353389/1000000)⟩⟩, ⟨.polynomial 20,[51, 73, 15],⟨areaIndex (5,7,8),false,(378251/1000000)⟩⟩,
    ⟨.polynomial 21,[5, 72, 7],⟨areaIndex (2,5,8),true,(202351/250000)⟩⟩, ⟨.polynomial 22,[5, 73, 60],⟨areaIndex (2,7,8),true,(454099/1000000)⟩⟩,
    ⟨.polynomial 27,[76, 17, 0, 70, 2],⟨areaIndex (2,3,7),true,(21447/100000)⟩⟩, ⟨.polynomial 28,[5, 75, 85, 8, 46],⟨areaIndex (5,8,9),true,(2033/10000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(2033/10000)⟩, ⟨areaIndex (2,3,7),true,(21447/100000)⟩, ⟨areaIndex (2,7,8),true,(454099/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(202351/250000)⟩, ⟨areaIndex (5,7,8),false,(378251/1000000)⟩, ⟨areaIndex (2,3,5),true,(353389/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(89459/250000)⟩, ⟨areaIndex (5,7,9),true,(16213/100000)⟩, ⟨areaIndex (2,7,9),true,(268099/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(523873/1000000)⟩, ⟨areaIndex (0,7,9),true,(51353/500000)⟩, ⟨areaIndex (5,8,9),true,(192531/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[5, 83, 3, 51, 50, 49, 48],⟨areaIndex (2,5,9),true,(11413/20000)⟩⟩, ⟨.polynomial 1,[2, 79, 73],⟨areaIndex (2,3,5),true,(40047/100000)⟩⟩,
    ⟨.polynomial 21,[1, 78, 2],⟨areaIndex (2,5,8),true,(17339/20000)⟩⟩, ⟨.polynomial 21,[59, 79, 3],⟨areaIndex (2,5,9),false,(3/5)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[2, 87, 1, 55, 54, 53, 52],⟨areaIndex (2,5,9),true,(121549/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(121549/200000)⟩, ⟨areaIndex (2,5,9),false,(3/5)⟩, ⟨areaIndex (2,5,8),true,(17339/20000)⟩,
    ⟨areaIndex (2,3,5),true,(40047/100000)⟩, ⟨areaIndex (2,5,9),true,(11413/20000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,5,9)) (low := (121549/200000)) (high := (3/5)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
