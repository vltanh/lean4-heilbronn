module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpmmppmm

/-! Scalar-area row `rmmppmmpmmppmm` of the six-contact IIRR proof. -/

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


namespace rmmppmmpmmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,4,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,5,8) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause10 : Clause := [(rel10.index facts true).getD []]

def terms11 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply signed_clause hs terms11 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel12 : Relation := (.fan (0,4,8) 7)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.fan (0,4,9) 7)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.fan (0,5,9) 7)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.fan (2,3,5) 7)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.fan (2,5,8) 9)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.fan (2,7,8) 9)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.fan (3,5,8) 9)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨2,3,5,7,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨9,2,5,7,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,2,7,8,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (2,5,9) 7)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨2,5,7,8,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,2,5,8,9⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨8,0,2,5,7⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    clause11_holds p hs,
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[10, 30, 21],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[10, 31, 16],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[9, 28, 16],⟨areaIndex (2,5,6),false,(7103/10000)⟩⟩, ⟨.polynomial 3,[9, 28, 25],⟨areaIndex (5,7,8),false,(5243/10000)⟩⟩,
    ⟨.polynomial 4,[31, 27, 30, 29, 1],⟨areaIndex (2,4,7),true,(51521/500000)⟩⟩, ⟨.polynomial 5,[30, 22, 29, 23, 13],⟨areaIndex (5,7,8),true,(22079/125000)⟩⟩,
    ⟨.polynomial 6,[31, 22, 28, 24, 2],⟨areaIndex (2,3,7),true,(98977/1000000)⟩⟩, ⟨.polynomial 7,[40, 28, 37, 31, 17],⟨areaIndex (5,8,9),true,(153543/1000000)⟩⟩,
    ⟨.polynomial 8,[28, 0, 23, 20, 12],⟨areaIndex (3,5,8),true,(332177/1000000)⟩⟩, ⟨.polynomial 9,[7, 13, 39, 28, 24],⟨areaIndex (0,4,9),false,(516067/1000000)⟩⟩,
    ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 11,[20, 41],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(578067/1000000)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (0,4,9),false,(516067/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(332177/1000000)⟩, ⟨areaIndex (5,8,9),true,(153543/1000000)⟩, ⟨areaIndex (2,3,7),true,(98977/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(22079/125000)⟩, ⟨areaIndex (2,4,7),true,(51521/500000)⟩, ⟨areaIndex (5,7,8),false,(5243/10000)⟩,
    ⟨areaIndex (2,5,6),false,(7103/10000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[41, 39, 36, 15, 14, 13, 12],⟨areaIndex (2,5,9),true,(505363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[6, 8, 35, 16, 15, 14, 13],⟨areaIndex (2,7,9),true,(74591/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[3, 5, 17, 16, 15, 14],⟨areaIndex (3,5,9),true,(100251/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[33, 28, 9, 18, 17, 16, 15],⟨areaIndex (5,7,9),true,(20817/125000)⟩⟩,
    ⟨.polynomial 12,[4, 51, 48],⟨areaIndex (4,7,8),false,(392067/1000000)⟩⟩, ⟨.polynomial 13,[7, 52, 48],⟨areaIndex (4,7,9),false,(330067/1000000)⟩⟩,
    ⟨.polynomial 14,[52, 49, 2],⟨areaIndex (0,5,9),true,(44067/125000)⟩⟩, ⟨.polynomial 15,[12, 44, 37],⟨areaIndex (2,3,5),true,(284977/1000000)⟩⟩,
    ⟨.polynomial 16,[7, 41, 12],⟨areaIndex (2,5,8),true,(375953/500000)⟩⟩, ⟨.polynomial 16,[27, 8, 42],⟨areaIndex (5,8,9),false,(297937/1000000)⟩⟩,
    ⟨.polynomial 17,[8, 43, 33],⟨areaIndex (2,7,8),true,(167591/500000)⟩⟩, ⟨.polynomial 18,[8, 38, 15],⟨areaIndex (3,5,8),true,(89409/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(89409/200000)⟩, ⟨areaIndex (2,7,8),true,(167591/500000)⟩, ⟨areaIndex (5,8,9),false,(297937/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(375953/500000)⟩, ⟨areaIndex (2,3,5),true,(284977/1000000)⟩, ⟨areaIndex (0,5,9),true,(44067/125000)⟩,
    ⟨areaIndex (4,7,9),false,(330067/1000000)⟩, ⟨areaIndex (4,7,8),false,(392067/1000000)⟩, ⟨areaIndex (5,7,9),true,(20817/125000)⟩,
    ⟨areaIndex (3,5,9),true,(100251/500000)⟩, ⟨areaIndex (2,7,9),true,(74591/500000)⟩, ⟨areaIndex (2,5,9),true,(505363/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 19,[4, 1, 52, 49, 30],⟨areaIndex (2,3,7),true,(5811/50000)⟩⟩, ⟨.polynomial 5,[50, 1, 4, 43, 33],⟨areaIndex (5,7,8),true,(4353/20000)⟩⟩,
    ⟨.polynomial 20,[61, 10, 57, 39, 8],⟨areaIndex (0,5,7),true,(62767/500000)⟩⟩, ⟨.polynomial 21,[8, 48, 57, 14, 26],⟨areaIndex (5,8,9),true,(19781/100000)⟩⟩,
    ⟨.polynomial 22,[15, 39, 49, 12, 6],⟨areaIndex (2,7,9),true,(20973/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[9, 56, 8, 32, 31, 30, 29],⟨areaIndex (2,5,9),true,(523873/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[48, 43, 4, 33, 32, 31, 30],⟨areaIndex (5,7,9),true,(88861/500000)⟩⟩, ⟨.polynomial 14,[4, 62, 0],⟨areaIndex (0,5,9),true,(12383/31250)⟩⟩,
    ⟨.polynomial 15,[7, 57, 50],⟨areaIndex (2,3,5),true,(15111/50000)⟩⟩, ⟨.polynomial 16,[3, 54, 5],⟨areaIndex (2,5,8),true,(814683/1000000)⟩⟩,
    ⟨.polynomial 16,[40, 55, 6],⟨areaIndex (2,5,9),false,(60549/100000)⟩⟩, ⟨.polynomial 17,[6, 56, 46],⟨areaIndex (2,7,8),true,(39573/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(39573/100000)⟩, ⟨areaIndex (2,5,9),false,(60549/100000)⟩, ⟨areaIndex (2,5,8),true,(814683/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(15111/50000)⟩, ⟨areaIndex (0,5,9),true,(12383/31250)⟩, ⟨areaIndex (5,7,9),true,(88861/500000)⟩,
    ⟨areaIndex (2,5,9),true,(523873/1000000)⟩, ⟨areaIndex (2,7,9),true,(20973/100000)⟩, ⟨areaIndex (5,8,9),true,(19781/100000)⟩,
    ⟨areaIndex (0,5,7),true,(62767/500000)⟩, ⟨areaIndex (5,7,8),true,(4353/20000)⟩, ⟨areaIndex (2,3,7),true,(5811/50000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 19,[3, 0, 64, 61, 42],⟨areaIndex (2,3,7),true,(35771/250000)⟩⟩, ⟨.polynomial 23,[62, 9, 3, 6, 2],⟨areaIndex (5,7,8),true,(134753/500000)⟩⟩,
    ⟨.polynomial 24,[73, 0, 70, 51, 21],⟨areaIndex (0,5,7),true,(32527/250000)⟩⟩, ⟨.polynomial 21,[7, 60, 69, 9, 38],⟨areaIndex (5,8,9),true,(212159/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[7, 67, 6, 43, 42, 41, 40],⟨areaIndex (2,5,9),true,(548831/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[59, 54, 3, 44, 43, 42, 41],⟨areaIndex (5,7,9),true,(38373/200000)⟩⟩,
    ⟨.polynomial 14,[3, 73, 0],⟨areaIndex (0,5,9),true,(414973/1000000)⟩⟩, ⟨.polynomial 15,[6, 68, 61],⟨areaIndex (2,3,5),true,(82271/250000)⟩⟩,
    ⟨.polynomial 16,[3, 65, 4],⟨areaIndex (2,5,8),true,(85399/100000)⟩⟩, ⟨.polynomial 16,[51, 66, 5],⟨areaIndex (2,5,9),false,(591141/1000000)⟩⟩,
    ⟨.polynomial 16,[52, 5, 67],⟨areaIndex (5,8,9),false,(254469/1000000)⟩⟩, ⟨.polynomial 25,[1, 72, 5],⟨areaIndex (2,7,9),false,(76569/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(76569/250000)⟩, ⟨areaIndex (5,8,9),false,(254469/1000000)⟩, ⟨areaIndex (2,5,9),false,(591141/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(85399/100000)⟩, ⟨areaIndex (2,3,5),true,(82271/250000)⟩, ⟨areaIndex (0,5,9),true,(414973/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(38373/200000)⟩, ⟨areaIndex (2,5,9),true,(548831/1000000)⟩, ⟨areaIndex (5,8,9),true,(212159/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(32527/250000)⟩, ⟨areaIndex (5,7,8),true,(134753/500000)⟩, ⟨areaIndex (2,3,7),true,(35771/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 23,[73, 8, 3, 6, 2],⟨areaIndex (5,7,8),true,(155277/500000)⟩⟩, ⟨.polynomial 21,[6, 70, 79, 8, 2],⟨areaIndex (0,2,9),true,(176119/500000)⟩⟩,
    ⟨.polynomial 22,[9, 61, 71, 8, 3],⟨areaIndex (2,7,9),true,(270699/1000000)⟩⟩, ⟨.polynomial 22,[10, 62, 72, 9, 3],⟨areaIndex (5,8,9),true,(22491/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[8, 79, 7, 55, 54, 53, 52],⟨areaIndex (2,5,9),true,(285881/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[71, 66, 4, 56, 55, 54, 53],⟨areaIndex (5,7,9),true,(10153/50000)⟩⟩,
    ⟨.polynomial 0,[4, 84, 75],⟨areaIndex (0,2,8),true,(269119/500000)⟩⟩, ⟨.polynomial 16,[2, 76, 3],⟨areaIndex (2,5,8),true,(111209/125000)⟩⟩,
    ⟨.polynomial 16,[62, 77, 4],⟨areaIndex (2,5,9),false,(57839/100000)⟩⟩, ⟨.polynomial 16,[63, 4, 5],⟨areaIndex (2,8,9),false,(24907/250000)⟩⟩,
    ⟨.polynomial 16,[64, 5, 79],⟨areaIndex (5,8,9),false,(115769/500000)⟩⟩, ⟨.polynomial 25,[2, 8, 5],⟨areaIndex (2,5,7),false,(104631/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(104631/1000000)⟩, ⟨areaIndex (5,8,9),false,(115769/500000)⟩, ⟨areaIndex (2,8,9),false,(24907/250000)⟩,
    ⟨areaIndex (2,5,9),false,(57839/100000)⟩, ⟨areaIndex (2,5,8),true,(111209/125000)⟩, ⟨areaIndex (0,2,8),true,(269119/500000)⟩,
    ⟨areaIndex (5,7,9),true,(10153/50000)⟩, ⟨areaIndex (2,5,9),true,(285881/500000)⟩, ⟨areaIndex (5,8,9),true,(22491/100000)⟩,
    ⟨areaIndex (2,7,9),true,(270699/1000000)⟩, ⟨areaIndex (0,2,9),true,(176119/500000)⟩, ⟨areaIndex (5,7,8),true,(155277/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 25,[3, 85, 6],⟨areaIndex (2,7,9),false,(28233/100000)⟩⟩, ⟨.polynomial 17,[10, 82, 72],⟨areaIndex (2,7,8),true,(456699/1000000)⟩⟩,
    ⟨.polynomial 26,[2, 4, 68, 1, 9],⟨areaIndex (2,7,8),false,(28801/62500)⟩⟩, ⟨.polynomial 27,[88, 74, 1, 9, 2],⟨areaIndex (5,7,8),true,(71821/200000)⟩⟩,
    ⟨.polynomial 28,[9, 0, 96, 8, 1],⟨areaIndex (0,5,8),true,(149747/250000)⟩⟩, ⟨.polynomial 7,[0, 86, 95, 9, 6],⟨areaIndex (0,2,8),true,(298969/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(298969/500000)⟩, ⟨areaIndex (0,5,8),true,(149747/250000)⟩, ⟨areaIndex (5,7,8),true,(71821/200000)⟩,
    ⟨areaIndex (2,7,8),false,(28801/62500)⟩, ⟨areaIndex (2,7,8),true,(456699/1000000)⟩, ⟨areaIndex (2,7,9),false,(28233/100000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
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
  exact false_of_endpoints (l := 0) (u := 76)
    (index := areaIndex (0,2,8)) (low := (298969/500000)) (high := (8211687447/13933750000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpmmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
