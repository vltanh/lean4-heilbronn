module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmpppmp

/-! Scalar-area row `rppmmpppmp` of the six-contact BIRR proof. -/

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

namespace rppmmpppmp

def seeds : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,1,9),true,(347/500)⟩,
    ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true ((3391848256/6163609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (3,4,8) 9)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (5,1,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨8,2,3,5,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨8,3,5,1,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.affine (2,3,8,9))

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.affine (3,4,8,9))

def clause11 : Clause := [(rel11.index facts false).getD []]

def terms12 : SignedPoly := [(1,[(4,5,8)]), (1,[(3,4,8)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause12.Holds (areaVars W) := by
  apply signed_clause hs terms12 _ (by decide +kernel)
  simpa [terms12,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.1

def terms13 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply signed_clause hs terms13 _ (by decide +kernel)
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
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel14 : Relation := (.fan (2,4,8) 9)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    clause12_holds p hs,
    clause13_holds p hs,
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[2, 14, 9],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 0,[3, 15, 13],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 1,[2, 9, 8],⟨areaIndex (5,1,9),false,(364303/1000000)⟩⟩, ⟨.polynomial 2,[23, 19, 22, 20, 6],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩,
    ⟨.polynomial 3,[23, 14, 22, 19, 9],⟨areaIndex (3,1,8),true,(168841/500000)⟩⟩, ⟨.polynomial 4,[24, 13, 23, 18, 6],⟨areaIndex (2,5,8),true,(177241/500000)⟩⟩,
    ⟨.polynomial 5,[0, 12, 24, 13, 6],⟨areaIndex (2,8,9),true,(177191/1000000)⟩⟩, ⟨.polynomial 6,[20, 13, 2, 14, 7],⟨areaIndex (3,8,9),true,(52109/500000)⟩⟩,
    ⟨.polynomial 7,[4, 17, 1, 22, 7],⟨areaIndex (2,4,9),true,(87361/500000)⟩⟩, ⟨.polynomial 8,[0, 16, 2, 20, 7],⟨areaIndex (2,5,9),true,(223763/1000000)⟩⟩,
    ⟨.polynomial 9,[0, 16, 27, 17, 7],⟨areaIndex (2,8,9),true,(14643/62500)⟩⟩, ⟨.polynomial 10,[30, 0, 10],⟨areaIndex (2,3,9),true,(181027/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(181027/1000000)⟩, ⟨areaIndex (2,8,9),true,(14643/62500)⟩, ⟨areaIndex (2,5,9),true,(223763/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(87361/500000)⟩, ⟨areaIndex (3,8,9),true,(52109/500000)⟩, ⟨areaIndex (2,8,9),true,(177191/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(177241/500000)⟩, ⟨areaIndex (3,1,8),true,(168841/500000)⟩, ⟨areaIndex (2,3,9),true,(19519/200000)⟩,
    ⟨areaIndex (5,1,9),false,(364303/1000000)⟩, ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[26, 4, 21],⟨areaIndex (3,4,8),true,(145109/500000)⟩⟩, ⟨.polynomial 11,[15, 27, 5],⟨areaIndex (4,8,9),false,(135043/1000000)⟩⟩,
    ⟨.polynomial 12,[1],⟨areaIndex (4,5,8),true,(145109/500000)⟩⟩, ⟨.polynomial 13,[3, 4],⟨areaIndex (2,4,9),true,(249189/1000000)⟩⟩,
    ⟨.polynomial 14,[0, 5, 25],⟨areaIndex (2,4,8),true,(576477/1000000)⟩⟩, ⟨.polynomial 15,[0, 24, 6, 2, 3],⟨areaIndex (2,5,8),true,(180101/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(180101/200000)⟩, ⟨areaIndex (2,4,8),true,(576477/1000000)⟩, ⟨areaIndex (2,4,9),true,(249189/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(145109/500000)⟩, ⟨areaIndex (4,8,9),false,(135043/1000000)⟩, ⟨areaIndex (3,4,8),true,(145109/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  have hb1 := replay_sound hs hx hrel hb0 areaSteps1_checked
  exact false_of_endpoints (l := 0) (u := 22)
    (index := areaIndex (2,5,8)) (low := (180101/200000)) (high := (8963/10000)) hb1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmmpppmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
