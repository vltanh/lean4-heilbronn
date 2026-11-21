module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmpppppmmp

/-! Scalar-area row `rppmpppppmmp` of the six-contact IIRR proof. -/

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


namespace rppmpppppmmp

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,3,9),false,(2382046433/8635000000)⟩,
    ⟨areaIndex (0,8,9),false,(1578991433/4423710500)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,3,9) true ((2382046433/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC054 p),
    cap_seed hs (0,8,9) true ((1578991433/4423710500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC059 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,8) 9)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (0,8,9) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨2,0,3,8,9⟩)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.plucker ⟨7,0,3,8,9⟩)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def terms8 : SignedPoly := [(3,[(0,7,3)]), (5,[(0,7,4)]), (3,[(0,7,8)]), (-11,[(0,7,9)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply signed_clause hs terms8 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 7)).2
  change 11*sarea (W 0) (W 7) (W 9) ≤ max (3*sarea (W 0) (W 7) (W 3)) (5*sarea (W 0) (W 7) (W 3)) + max (3*sarea (W 0) (W 7) (W 4)) (5*sarea (W 0) (W 7) (W 4)) + max (3*sarea (W 0) (W 7) (W 8)) (5*sarea (W 0) (W 7) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 7) (W 3) ≤ 3*sarea (W 0) (W 7) (W 3) := by
    have hd : sarea (W 0) (W 7) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,7,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 7) (W 4) ≤ 5*sarea (W 0) (W 7) (W 4) := by
    have hd : 0 < sarea (W 0) (W 7) (W 4) := (show OrientHolds true (Bracket.eval W (0,7,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 0) (W 7) (W 8) ≤ 3*sarea (W 0) (W 7) (W 8) := by
    have hd : sarea (W 0) (W 7) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (0,7,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms9 : SignedPoly := [(3,[(7,8,3)]), (5,[(7,8,4)]), (-11,[(7,8,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply signed_clause hs terms9 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).2
  change 11*sarea (W 7) (W 8) (W 9) ≤ max (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + max (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + max (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel10 : Relation := (.fan (0,4,8) 7)

def clause10 : Clause := [(rel10.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    clause8_holds p hs,
    clause9_holds p hs,
    equation_clause hs rel10 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[4, 13, 5],⟨areaIndex (0,4,9),false,(176733/500000)⟩⟩, ⟨.polynomial 1,[4, 16, 15],⟨areaIndex (7,8,9),false,(170939/1000000)⟩⟩,
    ⟨.polynomial 2,[21, 13, 20, 14, 4],⟨areaIndex (0,2,8),true,(125411/1000000)⟩⟩, ⟨.polynomial 3,[18, 10, 17, 11, 1],⟨areaIndex (0,3,7),true,(101193/1000000)⟩⟩,
    ⟨.polynomial 4,[1, 14, 20, 16, 5],⟨areaIndex (0,3,8),true,(15307/100000)⟩⟩, ⟨.polynomial 5,[0, 11, 20, 15, 9],⟨areaIndex (3,7,8),true,(94633/1000000)⟩⟩,
    ⟨.polynomial 6,[23, 11, 19, 15, 5],⟨areaIndex (3,8,9),true,(73407/500000)⟩⟩, ⟨.polynomial 6,[6, 7, 20, 16, 12],⟨areaIndex (0,3,9),false,(31011/100000)⟩⟩,
    ⟨.polynomial 7,[22, 1, 21, 15, 0],⟨areaIndex (7,8,9),true,(63849/500000)⟩⟩, ⟨.polynomial 8,[5, 24, 23],⟨areaIndex (0,4,7),true,(64223/200000)⟩⟩,
    ⟨.polynomial 9,[4, 1],⟨areaIndex (4,7,8),true,(67543/200000)⟩⟩, ⟨.polynomial 10,[1, 26, 0],⟨areaIndex (0,4,8),true,(75183/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(75183/100000)⟩, ⟨areaIndex (4,7,8),true,(67543/200000)⟩, ⟨areaIndex (0,4,7),true,(64223/200000)⟩,
    ⟨areaIndex (7,8,9),true,(63849/500000)⟩, ⟨areaIndex (0,3,9),false,(31011/100000)⟩, ⟨areaIndex (3,8,9),true,(73407/500000)⟩,
    ⟨areaIndex (3,7,8),true,(94633/1000000)⟩, ⟨areaIndex (0,3,8),true,(15307/100000)⟩, ⟨areaIndex (0,3,7),true,(101193/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(125411/1000000)⟩, ⟨areaIndex (7,8,9),false,(170939/1000000)⟩, ⟨areaIndex (0,4,9),false,(176733/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
  have hseeds := seeds_hold p hs
  have hrel := clauses_hold p hs
  have hb0 := replay_sound hs hx hrel hseeds areaSteps0_checked
  exact false_of_endpoints (l := 0) (u := 16)
    (index := areaIndex (0,4,8)) (low := (75183/100000)) (high := (3716561/5123000)) hb0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
