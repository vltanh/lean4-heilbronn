module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmpppmpp

/-! Scalar-area row `rppppmmpppmpp` of the six-contact IIRR proof. -/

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


namespace rppppmmpppmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,5,9),false,(5765977193/8635000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(279/1000)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,5,9) false ((5765977193/8635000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC057 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC058 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,9) 6)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (0,5,9) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨0,5,6,7,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨5,0,3,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨5,0,4,6,7⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨5,0,4,6,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,6,7,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨5,0,6,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.quad (3,8,9,5) [6] false)

def clause26 : Clause := [(rel26.index facts true).getD []]

def terms27 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply signed_clause hs terms27 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).2
  change 11*sarea (W 0) (W 9) (W 9) ≤ max (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + max (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + max (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 0) (W 9) (W 8) ≤ 3*sarea (W 0) (W 9) (W 8) := by
    have hd : sarea (W 0) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms28 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply signed_clause hs terms28 _ (by decide +kernel)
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
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel29 : Relation := (.fan (0,3,5) 7)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.fan (0,4,6) 7)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.fan (0,4,8) 9)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.fan (3,5,8) 6)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨0,3,4,6,7⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [6] false (by decide +kernel),
    clause27_holds p hs,
    clause28_holds p hs,
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[14, 40, 24],⟨areaIndex (0,4,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[15, 44, 40],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[12, 37, 19],⟨areaIndex (0,5,6),false,(352543/1000000)⟩⟩, ⟨.polynomial 2,[13, 43, 20],⟨areaIndex (0,6,9),false,(538543/1000000)⟩⟩,
    ⟨.polynomial 3,[14, 43, 38],⟨areaIndex (5,7,9),false,(538543/1000000)⟩⟩, ⟨.polynomial 4,[9, 25, 21],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 5,[58, 44, 57, 53, 21],⟨areaIndex (0,2,8),true,(3713/31250)⟩⟩, ⟨.polynomial 6,[59, 44, 58, 53, 22],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩,
    ⟨.polynomial 7,[53, 44, 51, 48, 7],⟨areaIndex (0,5,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 8,[53, 47, 51, 49, 23],⟨areaIndex (0,6,8),true,(145029/500000)⟩⟩,
    ⟨.polynomial 9,[53, 48, 52, 1, 24],⟨areaIndex (0,7,8),true,(132503/1000000)⟩⟩, ⟨.polynomial 10,[54, 48, 52, 2, 25],⟨areaIndex (0,7,9),true,(6313/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6313/62500)⟩, ⟨areaIndex (0,7,8),true,(132503/1000000)⟩, ⟨areaIndex (0,6,8),true,(145029/500000)⟩,
    ⟨areaIndex (0,5,7),true,(128181/1000000)⟩, ⟨areaIndex (0,2,9),true,(3713/31250)⟩, ⟨areaIndex (0,2,8),true,(3713/31250)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (5,7,9),false,(538543/1000000)⟩, ⟨areaIndex (0,6,9),false,(538543/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(352543/1000000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩, ⟨areaIndex (0,4,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[52, 0, 49, 48, 8],⟨areaIndex (0,5,7),true,(17161/125000)⟩⟩, ⟨.polynomial 12,[58, 35, 57, 38, 26],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 13,[25, 20, 64, 30, 51],⟨areaIndex (3,5,8),false,(150023/200000)⟩⟩, ⟨.polynomial 14,[60, 34, 2, 1, 13],⟨areaIndex (0,5,6),true,(4363/31250)⟩⟩,
    ⟨.polynomial 15,[61, 34, 0, 39, 27],⟨areaIndex (4,5,6),true,(126449/1000000)⟩⟩, ⟨.polynomial 16,[4, 34, 54, 36, 12],⟨areaIndex (0,5,6),true,(143553/1000000)⟩⟩,
    ⟨.polynomial 17,[0, 34, 55, 36, 29],⟨areaIndex (5,6,9),true,(1487/15625)⟩⟩, ⟨.polynomial 18,[63, 38, 55, 2, 16],⟨areaIndex (4,6,7),true,(26739/250000)⟩⟩,
    ⟨.polynomial 19,[13, 47, 58, 53, 28],⟨areaIndex (0,3,8),true,(54497/500000)⟩⟩, ⟨.polynomial 20,[0, 44, 59, 52, 6],⟨areaIndex (0,4,8),true,(298667/1000000)⟩⟩,
    ⟨.polynomial 21,[1, 43, 12, 53, 34],⟨areaIndex (3,6,8),true,(153467/1000000)⟩⟩, ⟨.polynomial 22,[1, 39, 61, 43, 27],⟨areaIndex (0,8,9),true,(140271/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(140271/1000000)⟩, ⟨areaIndex (3,6,8),true,(153467/1000000)⟩, ⟨areaIndex (0,4,8),true,(298667/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(54497/500000)⟩, ⟨areaIndex (4,6,7),true,(26739/250000)⟩, ⟨areaIndex (5,6,9),true,(1487/15625)⟩,
    ⟨areaIndex (0,5,6),true,(143553/1000000)⟩, ⟨areaIndex (4,5,6),true,(126449/1000000)⟩, ⟨areaIndex (0,5,6),true,(4363/31250)⟩,
    ⟨areaIndex (3,5,8),false,(150023/200000)⟩, ⟨areaIndex (4,5,6),true,(110559/1000000)⟩, ⟨areaIndex (0,5,7),true,(17161/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[16, 50, 61, 56, 31],⟨areaIndex (0,3,9),true,(61707/500000)⟩⟩, ⟨.polynomial 24,[0, 45, 1, 55, 30],⟨areaIndex (0,4,9),true,(158211/1000000)⟩⟩,
    ⟨.polynomial 25,[0, 42, 63, 46, 20],⟨areaIndex (0,8,9),true,(20983/125000)⟩⟩, ⟨.polynomial 26,[32],⟨areaIndex (3,5,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[77, 72, 18, 31, 30, 29, 28],⟨areaIndex (0,6,9),true,(56403/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[77, 72, 18, 32, 31, 30, 29],⟨areaIndex (0,7,9),true,(103773/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[9, 42, 33, 32, 31, 30],⟨areaIndex (0,8,9),false,(4688/15625)⟩⟩, ⟨.polynomial 27,[6, 4],⟨areaIndex (0,4,9),true,(87383/500000)⟩⟩,
    ⟨.polynomial 28,[4, 48],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩, ⟨.polynomial 29,[81, 20, 61],⟨areaIndex (0,3,5),true,(40411/125000)⟩⟩,
    ⟨.polynomial 0,[48, 16, 17],⟨areaIndex (0,4,6),false,(97399/200000)⟩⟩, ⟨.polynomial 1,[49, 78, 22],⟨areaIndex (4,5,7),false,(526709/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(526709/1000000)⟩, ⟨areaIndex (0,4,6),false,(97399/200000)⟩, ⟨areaIndex (0,3,5),true,(40411/125000)⟩,
    ⟨areaIndex (4,5,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,9),true,(87383/500000)⟩, ⟨areaIndex (0,8,9),false,(4688/15625)⟩,
    ⟨areaIndex (0,7,9),true,(103773/1000000)⟩, ⟨areaIndex (0,6,9),true,(56403/200000)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩,
    ⟨areaIndex (0,8,9),true,(20983/125000)⟩, ⟨areaIndex (0,4,9),true,(158211/1000000)⟩, ⟨areaIndex (0,3,9),true,(61707/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 30,[79, 72, 16],⟨areaIndex (0,4,6),true,(73239/250000)⟩⟩, ⟨.polynomial 31,[5, 10, 57],⟨areaIndex (0,4,8),true,(43563/100000)⟩⟩,
    ⟨.polynomial 2,[48, 9, 19],⟨areaIndex (0,5,6),false,(2171/6250)⟩⟩, ⟨.polynomial 2,[49, 21, 20],⟨areaIndex (0,6,9),false,(242911/500000)⟩⟩,
    ⟨.polynomial 3,[50, 27, 10],⟨areaIndex (5,7,9),false,(241741/500000)⟩⟩, ⟨.polynomial 32,[70, 18, 59],⟨areaIndex (3,5,8),true,(339467/1000000)⟩⟩,
    ⟨.polynomial 4,[9, 62, 58],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩, ⟨.polynomial 33,[9, 5, 22, 88, 54],⟨areaIndex (0,3,4),true,(264489/1000000)⟩⟩,
    ⟨.polynomial 34,[0, 80, 93, 87, 9],⟨areaIndex (0,3,7),true,(25947/250000)⟩⟩, ⟨.polynomial 35,[11, 18, 24, 82, 56],⟨areaIndex (0,3,9),true,(39681/250000)⟩⟩,
    ⟨.polynomial 7,[91, 82, 89, 28, 11],⟨areaIndex (0,5,7),true,(31989/200000)⟩⟩, ⟨.polynomial 10,[90, 84, 15, 0, 61],⟨areaIndex (0,7,9),true,(61093/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(61093/500000)⟩, ⟨areaIndex (0,5,7),true,(31989/200000)⟩, ⟨areaIndex (0,3,9),true,(39681/250000)⟩,
    ⟨areaIndex (0,3,7),true,(25947/250000)⟩, ⟨areaIndex (0,3,4),true,(264489/1000000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩,
    ⟨areaIndex (3,5,8),true,(339467/1000000)⟩, ⟨areaIndex (5,7,9),false,(241741/500000)⟩, ⟨areaIndex (0,6,9),false,(242911/500000)⟩,
    ⟨areaIndex (0,5,6),false,(2171/6250)⟩, ⟨areaIndex (0,4,8),true,(43563/100000)⟩, ⟨areaIndex (0,4,6),true,(73239/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 11,[30, 0, 85, 84, 8],⟨areaIndex (0,5,7),true,(33791/200000)⟩⟩, ⟨.polynomial 36,[101, 7, 15, 82, 58],⟨areaIndex (0,3,8),true,(15039/125000)⟩⟩,
    ⟨.polynomial 14,[95, 69, 1, 33, 14],⟨areaIndex (0,5,6),true,(163099/1000000)⟩⟩, ⟨.polynomial 15,[96, 69, 0, 8, 62],⟨areaIndex (4,5,6),true,(162193/1000000)⟩⟩,
    ⟨.polynomial 16,[3, 33, 89, 71, 11],⟨areaIndex (0,5,6),true,(166751/1000000)⟩⟩, ⟨.polynomial 17,[0, 69, 90, 71, 64],⟨areaIndex (5,6,9),true,(24451/250000)⟩⟩,
    ⟨.polynomial 18,[17, 73, 90, 2, 15],⟨areaIndex (4,6,7),true,(60929/500000)⟩⟩, ⟨.polynomial 24,[9, 75, 28, 85, 60],⟨areaIndex (0,4,9),true,(12247/62500)⟩⟩,
    ⟨.polynomial 25,[0, 72, 93, 76, 50],⟨areaIndex (0,8,9),true,(87649/500000)⟩⟩, ⟨.polynomial 25,[1, 73, 94, 77, 26],⟨areaIndex (4,5,9),true,(55171/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 70, 61, 60, 59, 58],⟨areaIndex (0,8,9),false,(59389/200000)⟩⟩, ⟨.polynomial 27,[13, 2],⟨areaIndex (0,4,9),true,(200413/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(200413/1000000)⟩, ⟨areaIndex (0,8,9),false,(59389/200000)⟩, ⟨areaIndex (4,5,9),true,(55171/200000)⟩,
    ⟨areaIndex (0,8,9),true,(87649/500000)⟩, ⟨areaIndex (0,4,9),true,(12247/62500)⟩, ⟨areaIndex (4,6,7),true,(60929/500000)⟩,
    ⟨areaIndex (5,6,9),true,(24451/250000)⟩, ⟨areaIndex (0,5,6),true,(166751/1000000)⟩, ⟨areaIndex (4,5,6),true,(162193/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(163099/1000000)⟩, ⟨areaIndex (0,3,8),true,(15039/125000)⟩, ⟨areaIndex (0,5,7),true,(33791/200000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 29,[15, 11, 88],⟨areaIndex (0,3,5),true,(365743/1000000)⟩⟩, ⟨.polynomial 0,[75, 8, 9],⟨areaIndex (0,4,6),false,(428053/1000000)⟩⟩,
    ⟨.polynomial 0,[76, 25, 10],⟨areaIndex (0,5,6),false,(37731/125000)⟩⟩, ⟨.polynomial 1,[77, 106, 14],⟨areaIndex (4,5,7),false,(247521/500000)⟩⟩,
    ⟨.polynomial 30,[107, 100, 9],⟨areaIndex (0,4,6),true,(153929/500000)⟩⟩, ⟨.polynomial 2,[75, 12, 11],⟨areaIndex (0,6,9),false,(114997/250000)⟩⟩,
    ⟨.polynomial 4,[8, 86, 82],⟨areaIndex (4,5,8),true,(92371/200000)⟩⟩, ⟨.polynomial 35,[6, 10, 17, 104, 78],⟨areaIndex (0,3,9),true,(3607/20000)⟩⟩,
    ⟨.polynomial 7,[113, 104, 111, 15, 6],⟨areaIndex (0,5,7),true,(187009/1000000)⟩⟩, ⟨.polynomial 10,[112, 106, 9, 0, 83],⟨areaIndex (0,7,9),true,(13477/100000)⟩⟩,
    ⟨.polynomial 11,[17, 0, 107, 106, 4],⟨areaIndex (0,5,7),true,(11823/62500)⟩⟩, ⟨.polynomial 14,[116, 90, 0, 19, 7],⟨areaIndex (0,5,6),true,(96177/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(96177/500000)⟩, ⟨areaIndex (0,5,7),true,(11823/62500)⟩, ⟨areaIndex (0,7,9),true,(13477/100000)⟩,
    ⟨areaIndex (0,5,7),true,(187009/1000000)⟩, ⟨areaIndex (0,3,9),true,(3607/20000)⟩, ⟨areaIndex (4,5,8),true,(92371/200000)⟩,
    ⟨areaIndex (0,6,9),false,(114997/250000)⟩, ⟨areaIndex (0,4,6),true,(153929/500000)⟩, ⟨areaIndex (4,5,7),false,(247521/500000)⟩,
    ⟨areaIndex (0,5,6),false,(37731/125000)⟩, ⟨areaIndex (0,4,6),false,(428053/1000000)⟩, ⟨areaIndex (0,3,5),true,(365743/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 15,[117, 90, 0, 5, 83],⟨areaIndex (4,5,6),true,(187401/1000000)⟩⟩, ⟨.polynomial 18,[8, 92, 109, 0, 10],⟨areaIndex (4,6,7),true,(15259/100000)⟩⟩,
    ⟨.polynomial 24,[6, 94, 17, 104, 79],⟨areaIndex (0,4,9),true,(53347/250000)⟩⟩, ⟨.polynomial 25,[0, 91, 112, 95, 16],⟨areaIndex (4,5,9),true,(35523/125000)⟩⟩,
    ⟨.polynomial 0,[90, 4, 3],⟨areaIndex (0,4,6),false,(188621/500000)⟩⟩, ⟨.polynomial 0,[91, 12, 4],⟨areaIndex (0,5,6),false,(130869/500000)⟩⟩,
    ⟨.polynomial 1,[92, 121, 7],⟨areaIndex (4,5,7),false,(474829/1000000)⟩⟩, ⟨.polynomial 30,[122, 115, 5],⟨areaIndex (0,4,6),true,(33859/100000)⟩⟩,
    ⟨.polynomial 30,[3, 123, 116],⟨areaIndex (4,6,7),false,(95621/500000)⟩⟩, ⟨.polynomial 4,[5, 101, 97],⟨areaIndex (4,5,8),true,(58773/125000)⟩⟩,
    ⟨.polynomial 7,[127, 118, 125, 10, 5],⟨areaIndex (0,5,7),true,(218509/1000000)⟩⟩, ⟨.polynomial 14,[128, 102, 0, 10, 4],⟨areaIndex (0,5,6),true,(44433/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(44433/200000)⟩, ⟨areaIndex (0,5,7),true,(218509/1000000)⟩, ⟨areaIndex (4,5,8),true,(58773/125000)⟩,
    ⟨areaIndex (4,6,7),false,(95621/500000)⟩, ⟨areaIndex (0,4,6),true,(33859/100000)⟩, ⟨areaIndex (4,5,7),false,(474829/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(130869/500000)⟩, ⟨areaIndex (0,4,6),false,(188621/500000)⟩, ⟨areaIndex (4,5,9),true,(35523/125000)⟩,
    ⟨areaIndex (0,4,9),true,(53347/250000)⟩, ⟨areaIndex (4,6,7),true,(15259/100000)⟩, ⟨areaIndex (4,5,6),true,(187401/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 15,[129, 102, 0, 2, 95],⟨areaIndex (4,5,6),true,(51621/250000)⟩⟩, ⟨.polynomial 18,[5, 104, 121, 0, 4],⟨areaIndex (0,5,6),true,(132533/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(132533/500000)⟩, ⟨areaIndex (4,5,6),true,(51621/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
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
  exact false_of_endpoints (l := 0) (u := 8)
    (index := areaIndex (0,5,6)) (low := (132533/500000)) (high := (130869/500000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmpppmpp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
