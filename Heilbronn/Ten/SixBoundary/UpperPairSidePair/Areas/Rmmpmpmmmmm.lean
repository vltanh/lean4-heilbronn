module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmmmm

/-! Scalar-area row `rmmpmpmmmmm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.quad (4,7,9,8) [6] false)

def clause7 : Clause := [(rel7.index facts true).getD []]

def terms8 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply signed_clause hs terms8 _ (by decide +kernel)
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
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel9 : Relation := (.fan (3,1,8) 9)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.fan (3,1,9) 7)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.fan (3,7,8) 9)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.fan (3,5,8) 7)

def clause15 : Clause := [(rel15.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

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
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause8_holds p hs,
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[7, 22, 12],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[29, 20, 28, 21, 5],⟨areaIndex (0,2,5),true,(23957/250000)⟩⟩,
    ⟨.polynomial 2,[31, 16, 28, 23, 9],⟨areaIndex (2,3,5),true,(132727/1000000)⟩⟩, ⟨.polynomial 3,[20, 15, 19, 16, 6],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩,
    ⟨.polynomial 4,[2, 22, 29, 1, 9],⟨areaIndex (0,3,5),true,(57757/500000)⟩⟩, ⟨.polynomial 5,[0, 16, 29, 23, 11],⟨areaIndex (3,5,1),true,(99451/1000000)⟩⟩,
    ⟨.polynomial 6,[29, 18, 28, 2, 5],⟨areaIndex (1,8,9),true,(167337/1000000)⟩⟩, ⟨.polynomial 7,[7],⟨areaIndex (4,7,9),true,(147/500)⟩⟩,
    ⟨.polynomial 8,[0, 16],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 9,[10, 21, 2],⟨areaIndex (3,1,9),false,(2699/5000)⟩⟩,
    ⟨.polynomial 10,[0, 1, 19],⟨areaIndex (3,1,7),false,(1073/5000)⟩⟩, ⟨.polynomial 11,[2, 23, 19],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (3,1,7),false,(1073/5000)⟩, ⟨areaIndex (3,1,9),false,(2699/5000)⟩,
    ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (1,8,9),true,(167337/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(99451/1000000)⟩, ⟨areaIndex (0,3,5),true,(57757/500000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩,
    ⟨areaIndex (2,3,5),true,(132727/1000000)⟩, ⟨areaIndex (0,2,5),true,(23957/250000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[6, 0, 27, 25, 14],⟨areaIndex (3,1,7),true,(28221/200000)⟩⟩, ⟨.polynomial 13,[0, 6, 26, 22, 3],⟨areaIndex (1,7,8),true,(40827/250000)⟩⟩,
    ⟨.polynomial 14,[29, 0, 2, 24, 3],⟨areaIndex (5,7,8),true,(63001/250000)⟩⟩, ⟨.polynomial 15,[30, 3, 0],⟨areaIndex (3,5,8),true,(190801/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(190801/250000)⟩, ⟨areaIndex (5,7,8),true,(63001/250000)⟩, ⟨areaIndex (1,7,8),true,(40827/250000)⟩,
    ⟨areaIndex (3,1,7),true,(28221/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  exact false_of_endpoints (l := 0) (u := 18)
    (index := areaIndex (3,5,8)) (low := (190801/250000)) (high := (1180877267/1570000000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
