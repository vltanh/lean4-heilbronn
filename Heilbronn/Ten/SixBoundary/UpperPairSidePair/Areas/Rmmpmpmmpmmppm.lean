module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpmmppm

/-! Scalar-area row `rmmpmpmmpmmppm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpmmppm

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(30693425739761/88474210000000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false ((30693425739761/88474210000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC033 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.domain hs (5,8,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (3,5,8) 9)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (5,8,9) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.plucker ⟨6,4,5,8,9⟩)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def terms6 : SignedPoly := [(-5,[(5,6,3)]), (-3,[(5,6,4)]), (-3,[(5,6,8)]), (11,[(5,6,9)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply signed_clause hs terms6 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 6)).1
  change min (3*sarea (W 5) (W 6) (W 3)) (5*sarea (W 5) (W 6) (W 3)) + min (3*sarea (W 5) (W 6) (W 4)) (5*sarea (W 5) (W 6) (W 4)) + min (3*sarea (W 5) (W 6) (W 8)) (5*sarea (W 5) (W 6) (W 8)) ≤ 11*sarea (W 5) (W 6) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 6) (W 3) ≤ 3*sarea (W 5) (W 6) (W 3) := by
    have hd : sarea (W 5) (W 6) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,6,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 6) (W 4) ≤ 5*sarea (W 5) (W 6) (W 4) := by
    have hd : 0 < sarea (W 5) (W 6) (W 4) := (show OrientHolds true (Bracket.eval W (5,6,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 5) (W 6) (W 8) ≤ 5*sarea (W 5) (W 6) (W 8) := by
    have hd : 0 < sarea (W 5) (W 6) (W 8) := (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms7 : SignedPoly := [(-5,[(6,9,3)]), (-3,[(6,9,4)]), (-3,[(6,9,8)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply signed_clause hs terms7 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 9)).1
  change min (3*sarea (W 6) (W 9) (W 3)) (5*sarea (W 6) (W 9) (W 3)) + min (3*sarea (W 6) (W 9) (W 4)) (5*sarea (W 6) (W 9) (W 4)) + min (3*sarea (W 6) (W 9) (W 8)) (5*sarea (W 6) (W 9) (W 8)) ≤ 11*sarea (W 6) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 6) (W 9) (W 3) ≤ 3*sarea (W 6) (W 9) (W 3) := by
    have hd : sarea (W 6) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 9) (W 4) ≤ 5*sarea (W 6) (W 9) (W 4) := by
    have hd : 0 < sarea (W 6) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (6,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 6) (W 9) (W 8) ≤ 5*sarea (W 6) (W 9) (W 8) := by
    have hd : 0 < sarea (W 6) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel8 : Relation := (.fan (3,5,8) 6)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.fan (3,6,8) 9)

def clause9 : Clause := [(rel9.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    clause6_holds p hs,
    clause7_holds p hs,
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[2, 10, 4],⟨areaIndex (3,5,9),false,(47519/125000)⟩⟩, ⟨.polynomial 1,[1, 7, 6],⟨areaIndex (6,8,9),false,(4023/25000)⟩⟩,
    ⟨.polynomial 2,[10, 7, 9, 8, 0],⟨areaIndex (4,5,6),true,(53747/500000)⟩⟩, ⟨.polynomial 3,[17, 7, 16, 14, 6],⟨areaIndex (3,8,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 4,[16, 8, 0, 13, 3],⟨areaIndex (4,8,9),true,(142349/1000000)⟩⟩, ⟨.polynomial 4,[4, 6, 17, 9, 1],⟨areaIndex (4,5,9),false,(326637/1000000)⟩⟩,
    ⟨.polynomial 5,[13, 10, 1, 11, 0],⟨areaIndex (6,8,9),true,(59983/500000)⟩⟩, ⟨.polynomial 6,[4, 13, 12],⟨areaIndex (3,5,6),true,(10153/31250)⟩⟩,
    ⟨.polynomial 7,[15, 1],⟨areaIndex (3,6,9),true,(127779/1000000)⟩⟩, ⟨.polynomial 8,[11, 1, 15],⟨areaIndex (3,6,8),false,(20891/62500)⟩⟩,
    ⟨.polynomial 9,[1, 6, 3],⟨areaIndex (3,6,8),true,(348703/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(348703/1000000)⟩, ⟨areaIndex (3,6,8),false,(20891/62500)⟩, ⟨areaIndex (3,6,9),true,(127779/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(10153/31250)⟩, ⟨areaIndex (6,8,9),true,(59983/500000)⟩, ⟨areaIndex (4,5,9),false,(326637/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(142349/1000000)⟩, ⟨areaIndex (3,8,9),true,(50479/500000)⟩, ⟨areaIndex (4,5,6),true,(53747/500000)⟩,
    ⟨areaIndex (6,8,9),false,(4023/25000)⟩, ⟨areaIndex (3,5,9),false,(47519/125000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,6,8)) (low := (348703/1000000)) (high := (20891/62500)) hb0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpmmppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
