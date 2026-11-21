module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmppmm

/-! Scalar-area row `rppmppmppmm` of the six-contact BIRR proof. -/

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

namespace rppmppmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
    ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,4) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,5,8) 7)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (2,5,8) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (2,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,5,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,4,5,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨2,4,5,7,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨7,0,2,4,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨7,0,2,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨7,2,4,5,8⟩)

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

def rel17 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.affine (0,5,7,8))

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.affine (2,3,8,9))

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.affine (2,4,5,7))

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.affine (4,5,8,9))

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.affine (4,7,8,9))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause23 : Clause := [(rel23.index facts true).getD []]

def terms24 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply signed_clause hs terms24 _ (by decide +kernel)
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
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel25 : Relation := (.fan (2,4,8) 9)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (4,7,8) 9)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨5,2,4,7,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (2,4,8,9))

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.affine (2,5,6,7))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.fan (2,4,5) 7)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.affine (2,5,7,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (4,5,6,7))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (2,4,5) 6)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨7,0,2,5,6⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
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
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    clause24_holds p hs,
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[11, 37, 16],⟨areaIndex (0,7,8),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[9, 29, 17],⟨areaIndex (2,7,8),false,(5243/10000)⟩⟩,
    ⟨.polynomial 2,[9, 30, 17],⟨areaIndex (2,7,9),false,(419573/1000000)⟩⟩, ⟨.polynomial 3,[9, 25, 20],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[8, 21, 18],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 5,[40, 29, 39, 31, 13],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 6,[38, 33, 37, 34, 16],⟨areaIndex (2,7,8),true,(19857/125000)⟩⟩, ⟨.polynomial 7,[17, 4, 37, 35, 33],⟨areaIndex (2,4,7),false,(504491/1000000)⟩⟩,
    ⟨.polynomial 8,[47, 26, 46, 31, 20],⟨areaIndex (3,4,7),true,(143063/1000000)⟩⟩, ⟨.polynomial 9,[49, 27, 47, 2, 1],⟨areaIndex (0,7,8),true,(9179/50000)⟩⟩,
    ⟨.polynomial 9,[50, 28, 48, 3, 9],⟨areaIndex (2,4,7),true,(73217/500000)⟩⟩, ⟨.polynomial 10,[51, 27, 1, 39, 9],⟨areaIndex (0,5,7),true,(73589/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(73589/500000)⟩, ⟨areaIndex (2,4,7),true,(73217/500000)⟩, ⟨areaIndex (0,7,8),true,(9179/50000)⟩,
    ⟨areaIndex (3,4,7),true,(143063/1000000)⟩, ⟨areaIndex (2,4,7),false,(504491/1000000)⟩, ⟨areaIndex (2,7,8),true,(19857/125000)⟩,
    ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (2,7,9),false,(419573/1000000)⟩, ⟨areaIndex (2,7,8),false,(5243/10000)⟩, ⟨areaIndex (0,7,8),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[1, 28, 40, 30, 10],⟨areaIndex (4,5,7),true,(4361/25000)⟩⟩, ⟨.polynomial 12,[47, 33, 40, 36, 18],⟨areaIndex (2,4,8),true,(93271/250000)⟩⟩,
    ⟨.polynomial 13,[23, 10, 48, 31, 37],⟨areaIndex (2,8,9),false,(2479/8000)⟩⟩, ⟨.polynomial 14,[1, 29, 42, 32, 19],⟨areaIndex (2,8,9),true,(75393/500000)⟩⟩,
    ⟨.polynomial 15,[10, 33, 0, 38, 12],⟨areaIndex (2,4,9),true,(160071/1000000)⟩⟩, ⟨.polynomial 16,[0, 31, 43, 34, 12],⟨areaIndex (2,8,9),true,(168231/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 32, 44, 35, 3],⟨areaIndex (4,5,9),true,(64081/250000)⟩⟩, ⟨.polynomial 17,[41, 32, 40, 36, 15],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 18,[8, 31, 36],⟨areaIndex (0,7,8),false,(36143/62500)⟩⟩, ⟨.polynomial 19,[55, 3, 17],⟨areaIndex (2,3,9),true,(11497/100000)⟩⟩,
    ⟨.polynomial 20,[32, 50, 9],⟨areaIndex (2,4,7),false,(22143/50000)⟩⟩, ⟨.polynomial 21,[4, 40, 37],⟨areaIndex (4,5,8),true,(110581/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(110581/250000)⟩, ⟨areaIndex (2,4,7),false,(22143/50000)⟩, ⟨areaIndex (2,3,9),true,(11497/100000)⟩,
    ⟨areaIndex (0,7,8),false,(36143/62500)⟩, ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,5,9),true,(64081/250000)⟩,
    ⟨areaIndex (2,8,9),true,(168231/1000000)⟩, ⟨areaIndex (2,4,9),true,(160071/1000000)⟩, ⟨areaIndex (2,8,9),true,(75393/500000)⟩,
    ⟨areaIndex (2,8,9),false,(2479/8000)⟩, ⟨areaIndex (2,4,8),true,(93271/250000)⟩, ⟨areaIndex (4,5,7),true,(4361/25000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[4, 41, 37],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 23,[31],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[60, 35, 29, 28, 27, 26],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.polynomial 24,[5, 9],⟨areaIndex (2,4,9),true,(531/3125)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[19, 3, 31, 30, 29, 28],⟨areaIndex (4,7,9),true,(121999/1000000)⟩⟩, ⟨.polynomial 25,[1, 11, 46],⟨areaIndex (2,4,8),true,(431151/1000000)⟩⟩,
    ⟨.polynomial 26,[1, 47, 43],⟨areaIndex (4,7,8),true,(307999/1000000)⟩⟩, ⟨.polynomial 5,[66, 13, 65, 57, 39],⟨areaIndex (2,3,9),true,(15547/125000)⟩⟩,
    ⟨.polynomial 6,[21, 59, 2, 60, 42],⟨areaIndex (2,7,8),true,(247591/1000000)⟩⟩, ⟨.polynomial 8,[7, 2, 71, 56, 45],⟨areaIndex (3,4,7),true,(210571/1000000)⟩⟩,
    ⟨.polynomial 27,[0, 51, 56, 3, 40],⟨areaIndex (4,7,9),true,(36287/250000)⟩⟩, ⟨.polynomial 28,[68, 51, 63, 11, 43],⟨areaIndex (4,5,7),true,(41939/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(41939/200000)⟩, ⟨areaIndex (4,7,9),true,(36287/250000)⟩, ⟨areaIndex (3,4,7),true,(210571/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(247591/1000000)⟩, ⟨areaIndex (2,3,9),true,(15547/125000)⟩, ⟨areaIndex (4,7,8),true,(307999/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(431151/1000000)⟩, ⟨areaIndex (4,7,9),true,(121999/1000000)⟩, ⟨areaIndex (2,4,9),true,(531/3125)⟩,
    ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩, ⟨areaIndex (4,7,8),true,(76067/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 29,[76, 0, 74, 64, 13],⟨areaIndex (0,5,7),true,(23837/125000)⟩⟩, ⟨.polynomial 9,[77, 6, 75, 4, 16],⟨areaIndex (2,4,7),true,(94207/500000)⟩⟩,
    ⟨.polynomial 30,[66, 57, 63, 2, 15],⟨areaIndex (5,6,7),true,(821/8000)⟩⟩, ⟨.polynomial 15,[7, 56, 21, 61, 35],⟨areaIndex (2,4,9),true,(93027/500000)⟩⟩,
    ⟨.polynomial 16,[0, 54, 66, 57, 35],⟨areaIndex (2,8,9),true,(173349/1000000)⟩⟩, ⟨.polynomial 16,[1, 55, 67, 58, 14],⟨areaIndex (4,5,9),true,(302907/1000000)⟩⟩,
    ⟨.polynomial 18,[5, 53, 58],⟨areaIndex (0,7,8),false,(53477/100000)⟩⟩, ⟨.polynomial 31,[3, 2, 60],⟨areaIndex (2,4,8),true,(452403/1000000)⟩⟩,
    ⟨.polynomial 32,[73, 69, 5],⟨areaIndex (2,5,7),true,(2309/8000)⟩⟩, ⟨.polynomial 21,[3, 62, 59],⟨areaIndex (4,5,8),true,(488907/1000000)⟩⟩,
    ⟨.polynomial 22,[11, 63, 59],⟨areaIndex (4,7,8),true,(82787/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[13, 0, 50, 49, 48, 47],⟨areaIndex (4,7,9),true,(147741/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(147741/1000000)⟩, ⟨areaIndex (4,7,8),true,(82787/250000)⟩, ⟨areaIndex (4,5,8),true,(488907/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(2309/8000)⟩, ⟨areaIndex (2,4,8),true,(452403/1000000)⟩, ⟨areaIndex (0,7,8),false,(53477/100000)⟩,
    ⟨areaIndex (4,5,9),true,(302907/1000000)⟩, ⟨areaIndex (2,8,9),true,(173349/1000000)⟩, ⟨areaIndex (2,4,9),true,(93027/500000)⟩,
    ⟨areaIndex (5,6,7),true,(821/8000)⟩, ⟨areaIndex (2,4,7),true,(94207/500000)⟩, ⟨areaIndex (0,5,7),true,(23837/125000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 33,[58, 3, 12],⟨areaIndex (2,4,7),false,(19899/50000)⟩⟩, ⟨.polynomial 26,[1, 66, 62],⟨areaIndex (4,7,8),true,(333741/1000000)⟩⟩,
    ⟨.polynomial 5,[85, 9, 84, 76, 58],⟨areaIndex (2,3,9),true,(125969/1000000)⟩⟩, ⟨.polynomial 6,[13, 78, 7, 6, 61],⟨areaIndex (2,7,8),true,(291569/1000000)⟩⟩,
    ⟨.polynomial 8,[26, 2, 90, 75, 64],⟨areaIndex (3,4,7),true,(225181/1000000)⟩⟩, ⟨.polynomial 27,[0, 70, 75, 3, 59],⟨areaIndex (4,7,9),true,(78221/500000)⟩⟩,
    ⟨.polynomial 28,[87, 70, 9, 8, 62],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩, ⟨.polynomial 29,[95, 0, 93, 10, 6],⟨areaIndex (0,5,7),true,(28537/125000)⟩⟩,
    ⟨.polynomial 9,[96, 6, 94, 4, 13],⟨areaIndex (2,4,7),true,(28103/125000)⟩⟩, ⟨.polynomial 30,[12, 76, 82, 2, 8],⟨areaIndex (5,6,7),true,(60531/500000)⟩⟩,
    ⟨.polynomial 15,[7, 75, 17, 80, 54],⟨areaIndex (2,4,9),true,(190321/1000000)⟩⟩, ⟨.polynomial 16,[0, 73, 85, 76, 54],⟨areaIndex (2,8,9),true,(174189/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(174189/1000000)⟩, ⟨areaIndex (2,4,9),true,(190321/1000000)⟩, ⟨areaIndex (5,6,7),true,(60531/500000)⟩,
    ⟨areaIndex (2,4,7),true,(28103/125000)⟩, ⟨areaIndex (0,5,7),true,(28537/125000)⟩, ⟨areaIndex (4,5,7),true,(114723/500000)⟩,
    ⟨areaIndex (4,7,9),true,(78221/500000)⟩, ⟨areaIndex (3,4,7),true,(225181/1000000)⟩, ⟨areaIndex (2,7,8),true,(291569/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(125969/1000000)⟩, ⟨areaIndex (4,7,8),true,(333741/1000000)⟩, ⟨areaIndex (2,4,7),false,(19899/50000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 16,[1, 74, 86, 77, 33],⟨areaIndex (4,5,9),true,(38047/125000)⟩⟩, ⟨.polynomial 18,[5, 72, 77],⟨areaIndex (0,7,8),false,(49717/100000)⟩⟩,
    ⟨.polynomial 31,[3, 2, 79],⟨areaIndex (2,4,8),true,(45751/100000)⟩⟩, ⟨.polynomial 32,[92, 88, 5],⟨areaIndex (2,5,7),true,(153531/500000)⟩⟩,
    ⟨.polynomial 34,[0, 72, 80],⟨areaIndex (2,7,8),false,(248119/500000)⟩⟩, ⟨.polynomial 21,[4, 82, 79],⟨areaIndex (4,5,8),true,(61297/125000)⟩⟩,
    ⟨.polynomial 22,[12, 83, 79],⟨areaIndex (4,7,8),true,(171221/500000)⟩⟩, ⟨.polynomial 33,[10, 3, 12],⟨areaIndex (2,4,5),true,(190333/250000)⟩⟩,
    ⟨.polynomial 33,[78, 4, 13],⟨areaIndex (2,4,7),false,(22487/62500)⟩⟩, ⟨.polynomial 33,[79, 12, 5],⟨areaIndex (4,5,7),false,(182207/500000)⟩⟩,
    ⟨.polynomial 5,[105, 10, 104, 96, 78],⟨areaIndex (2,3,9),true,(12623/100000)⟩⟩, ⟨.polynomial 6,[14, 98, 8, 7, 81],⟨areaIndex (2,7,8),true,(330817/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(330817/1000000)⟩, ⟨areaIndex (2,3,9),true,(12623/100000)⟩, ⟨areaIndex (4,5,7),false,(182207/500000)⟩,
    ⟨areaIndex (2,4,7),false,(22487/62500)⟩, ⟨areaIndex (2,4,5),true,(190333/250000)⟩, ⟨areaIndex (4,7,8),true,(171221/500000)⟩,
    ⟨areaIndex (4,5,8),true,(61297/125000)⟩, ⟨areaIndex (2,7,8),false,(248119/500000)⟩, ⟨areaIndex (2,5,7),true,(153531/500000)⟩,
    ⟨areaIndex (2,4,8),true,(45751/100000)⟩, ⟨areaIndex (0,7,8),false,(49717/100000)⟩, ⟨areaIndex (4,5,9),true,(38047/125000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 8,[46, 5, 110, 95, 84],⟨areaIndex (3,4,7),true,(230119/1000000)⟩⟩, ⟨.polynomial 27,[0, 90, 95, 6, 79],⟨areaIndex (4,7,9),true,(8013/50000)⟩⟩,
    ⟨.polynomial 28,[6, 90, 10, 8, 82],⟨areaIndex (4,5,7),true,(15437/62500)⟩⟩, ⟨.polynomial 29,[115, 0, 113, 11, 6],⟨areaIndex (0,5,7),true,(270899/1000000)⟩⟩,
    ⟨.polynomial 9,[116, 9, 114, 4, 14],⟨areaIndex (2,4,7),true,(63513/250000)⟩⟩, ⟨.polynomial 30,[13, 96, 102, 2, 8],⟨areaIndex (5,6,7),true,(143213/1000000)⟩⟩,
    ⟨.polynomial 11,[1, 94, 14, 11, 8],⟨areaIndex (2,7,8),true,(353383/1000000)⟩⟩, ⟨.polynomial 11,[2, 95, 15, 12, 14],⟨areaIndex (4,5,7),true,(64877/250000)⟩⟩,
    ⟨.polynomial 15,[9, 97, 20, 102, 76],⟨areaIndex (2,4,9),true,(191021/1000000)⟩⟩, ⟨.polynomial 16,[0, 95, 107, 98, 76],⟨areaIndex (2,8,9),true,(174327/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 96, 108, 99, 55],⟨areaIndex (4,5,9),true,(304617/1000000)⟩⟩, ⟨.polynomial 18,[7, 94, 99],⟨areaIndex (0,7,8),false,(454567/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(454567/1000000)⟩, ⟨areaIndex (4,5,9),true,(304617/1000000)⟩, ⟨areaIndex (2,8,9),true,(174327/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(191021/1000000)⟩, ⟨areaIndex (4,5,7),true,(64877/250000)⟩, ⟨areaIndex (2,7,8),true,(353383/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(143213/1000000)⟩, ⟨areaIndex (2,4,7),true,(63513/250000)⟩, ⟨areaIndex (0,5,7),true,(270899/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(15437/62500)⟩, ⟨areaIndex (4,7,9),true,(8013/50000)⟩, ⟨areaIndex (3,4,7),true,(230119/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 20,[94, 7, 4],⟨areaIndex (2,5,7),false,(19137/50000)⟩⟩, ⟨.polynomial 31,[4, 3, 102],⟨areaIndex (2,4,8),true,(114587/250000)⟩⟩,
    ⟨.polynomial 32,[115, 111, 8],⟨areaIndex (2,5,7),true,(329213/1000000)⟩⟩, ⟨.polynomial 32,[116, 2, 112],⟨areaIndex (5,6,7),false,(9837/50000)⟩⟩,
    ⟨.polynomial 34,[1, 9, 104],⟨areaIndex (2,5,8),true,(193899/250000)⟩⟩, ⟨.polynomial 35,[9, 108, 11],⟨areaIndex (4,5,6),true,(495721/1000000)⟩⟩,
    ⟨.polynomial 21,[7, 107, 104],⟨areaIndex (4,5,8),true,(490617/1000000)⟩⟩, ⟨.polynomial 22,[17, 108, 104],⟨areaIndex (4,7,8),true,(17313/50000)⟩⟩,
    ⟨.polynomial 36,[102, 121, 2],⟨areaIndex (2,4,6),false,(307579/1000000)⟩⟩, ⟨.polynomial 33,[16, 6, 13],⟨areaIndex (2,4,5),true,(842773/1000000)⟩⟩,
    ⟨.polynomial 33,[104, 7, 14],⟨areaIndex (2,4,7),false,(307579/1000000)⟩⟩, ⟨.polynomial 37,[1, 120, 18, 124, 2],⟨areaIndex (2,5,7),true,(331637/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(331637/1000000)⟩, ⟨areaIndex (2,4,7),false,(307579/1000000)⟩, ⟨areaIndex (2,4,5),true,(842773/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(307579/1000000)⟩, ⟨areaIndex (4,7,8),true,(17313/50000)⟩, ⟨areaIndex (4,5,8),true,(490617/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(495721/1000000)⟩, ⟨areaIndex (2,5,8),true,(193899/250000)⟩, ⟨areaIndex (5,6,7),false,(9837/50000)⟩,
    ⟨areaIndex (2,5,7),true,(329213/1000000)⟩, ⟨areaIndex (2,4,8),true,(114587/250000)⟩, ⟨areaIndex (2,5,7),false,(19137/50000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 6,[19, 7, 10, 0, 106],⟨areaIndex (2,7,8),true,(38943/100000)⟩⟩, ⟨.polynomial 28,[3, 113, 1, 6, 105],⟨areaIndex (4,5,7),true,(268977/1000000)⟩⟩,
    ⟨.polynomial 29,[138, 0, 136, 2, 3],⟨areaIndex (0,5,7),true,(172129/500000)⟩⟩, ⟨.polynomial 9,[15, 4, 137, 2, 7],⟨areaIndex (0,2,7),false,(299193/1000000)⟩⟩,
    ⟨.polynomial 38,[1, 125, 136, 4, 12],⟨areaIndex (0,2,7),true,(319499/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(319499/1000000)⟩, ⟨areaIndex (0,2,7),false,(299193/1000000)⟩, ⟨areaIndex (0,5,7),true,(172129/500000)⟩,
    ⟨areaIndex (4,5,7),true,(268977/1000000)⟩, ⟨areaIndex (2,7,8),true,(38943/100000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.originalDomain.area_vars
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,2,7)) (low := (319499/1000000)) (high := (299193/1000000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmppmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
