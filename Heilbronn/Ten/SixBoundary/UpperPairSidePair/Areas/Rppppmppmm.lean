module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmppmm

/-! Scalar-area row `rppppmppmm` of the six-contact IIRR proof. -/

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


namespace rppppmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨6,0,4,5,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.quad (3,8,9,5) [6] false)

def clause10 : Clause := [(rel10.index facts true).getD []]

def terms11 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply signed_clause hs terms11 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).2
  change 11*sarea (W 5) (W 9) (W 9) ≤ max (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + max (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + max (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 5) (W 9) (W 8) ≤ 3*sarea (W 5) (W 9) (W 8) := by
    have hd : sarea (W 5) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel12 : Relation := (.fan (0,5,6) 7)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.fan (4,5,7) 6)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.fan (4,5,8) 9)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.fan (4,6,8) 9)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.fan (0,4,5) 6)

def clause16 : Clause := [(rel16.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [6] false (by decide +kernel),
    clause11_holds p hs,
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[3, 21, 18],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[3, 20, 8],⟨areaIndex (0,6,8),false,(223233/500000)⟩⟩,
    ⟨.polynomial 2,[3, 17, 8],⟨areaIndex (0,5,6),false,(538543/1000000)⟩⟩, ⟨.polynomial 2,[4, 22, 9],⟨areaIndex (0,6,9),false,(352543/1000000)⟩⟩,
    ⟨.polynomial 3,[27, 20, 26, 22, 1],⟨areaIndex (0,4,7),true,(27181/200000)⟩⟩, ⟨.polynomial 4,[8, 1, 25, 24, 22],⟨areaIndex (0,4,6),false,(347157/1000000)⟩⟩,
    ⟨.polynomial 5,[29, 16, 1, 18, 5],⟨areaIndex (0,4,6),true,(135169/1000000)⟩⟩, ⟨.polynomial 6,[30, 14, 26, 18, 9],⟨areaIndex (4,5,6),true,(173963/1000000)⟩⟩,
    ⟨.polynomial 7,[27, 18, 24, 0, 2],⟨areaIndex (5,6,7),true,(1896/15625)⟩⟩, ⟨.polynomial 8,[2, 16, 28, 18, 7],⟨areaIndex (4,5,6),true,(40501/200000)⟩⟩,
    ⟨.polynomial 9,[24, 14, 23, 18, 10],⟨areaIndex (4,6,9),true,(279/2500)⟩⟩, ⟨.polynomial 10,[11],⟨areaIndex (3,5,9),true,(147/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(147/500)⟩, ⟨areaIndex (4,6,9),true,(279/2500)⟩, ⟨areaIndex (4,5,6),true,(40501/200000)⟩,
    ⟨areaIndex (5,6,7),true,(1896/15625)⟩, ⟨areaIndex (4,5,6),true,(173963/1000000)⟩, ⟨areaIndex (0,4,6),true,(135169/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(347157/1000000)⟩, ⟨areaIndex (0,4,7),true,(27181/200000)⟩, ⟨areaIndex (0,6,9),false,(352543/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(538543/1000000)⟩, ⟨areaIndex (0,6,8),false,(223233/500000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[0, 17],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩, ⟨.polynomial 0,[16, 8, 31],⟨areaIndex (4,5,7),false,(132023/250000)⟩⟩,
    ⟨.polynomial 12,[32, 30, 5],⟨areaIndex (0,5,6),true,(19209/62500)⟩⟩, ⟨.polynomial 1,[17, 0, 22],⟨areaIndex (0,6,8),false,(209061/500000)⟩⟩,
    ⟨.polynomial 13,[2, 6, 26],⟨areaIndex (5,6,7),false,(232587/1000000)⟩⟩, ⟨.polynomial 14,[4, 25, 22],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 15,[7, 26, 22],⟨areaIndex (4,6,8),true,(186/625)⟩⟩, ⟨.polynomial 6,[42, 26, 4, 1, 21],⟨areaIndex (4,5,6),true,(29487/125000)⟩⟩,
    ⟨.polynomial 7,[5, 30, 36, 0, 3],⟨areaIndex (0,4,6),true,(108607/500000)⟩⟩, ⟨.polynomial 8,[0, 28, 6, 2, 5],⟨areaIndex (4,5,6),true,(133533/500000)⟩⟩,
    ⟨.polynomial 16,[1, 7, 0],⟨areaIndex (0,4,5),true,(98953/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(98953/125000)⟩, ⟨areaIndex (4,5,6),true,(133533/500000)⟩, ⟨areaIndex (0,4,6),true,(108607/500000)⟩,
    ⟨areaIndex (4,5,6),true,(29487/125000)⟩, ⟨areaIndex (4,6,8),true,(186/625)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩,
    ⟨areaIndex (5,6,7),false,(232587/1000000)⟩, ⟨areaIndex (0,6,8),false,(209061/500000)⟩, ⟨areaIndex (0,5,6),true,(19209/62500)⟩,
    ⟨areaIndex (4,5,7),false,(132023/250000)⟩, ⟨areaIndex (4,5,9),true,(1161/5000)⟩] ++ state0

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
  exact false_of_endpoints (l := 0) (u := 26)
    (index := areaIndex (0,4,5)) (low := (98953/125000)) (high := (34759349289/45917449000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
