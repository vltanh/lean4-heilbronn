module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmppp

/-! Scalar-area row `rppmppmppp` of the six-contact BIRR proof. -/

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

namespace rppmppmppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
    ⟨areaIndex (5,6,8),true,(279/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
    ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,5,8) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,2,3,5,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨0,5,6,7,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,0,4,7,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,4,6,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨5,0,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨5,0,7,8,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨6,0,5,7,8⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨7,0,3,5,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (0,3,5,6))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (0,4,5,7))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (0,4,5,9))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (0,4,6,7))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.affine (0,5,7,9))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (0,6,7,8))

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.affine (3,5,7,9))

def clause36 : Clause := [(rel36.index facts true).getD []]

def terms37 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel38 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨0,4,5,7,9⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (0,4,5,6))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (0,5,7,8))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (4,5,6,7))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (4,5,8,9))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (4,7,8,9))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨5,0,4,6,7⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    clause37_holds p hs,
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 53, 29],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[17, 44, 29],⟨areaIndex (0,4,7),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[15, 41, 23],⟨areaIndex (0,5,7),false,(352543/1000000)⟩⟩, ⟨.polynomial 2,[16, 46, 24],⟨areaIndex (0,7,9),false,(538543/1000000)⟩⟩,
    ⟨.polynomial 3,[11, 38, 30],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 4,[11, 37, 27],⟨areaIndex (3,7,8),false,(201267/500000)⟩⟩,
    ⟨.polynomial 5,[10, 32, 26],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 6,[63, 49, 62, 58, 25],⟨areaIndex (0,2,8),true,(3713/31250)⟩⟩,
    ⟨.polynomial 7,[64, 49, 63, 58, 26],⟨areaIndex (0,2,9),true,(3713/31250)⟩⟩, ⟨.polynomial 8,[25, 8, 56, 53, 57],⟨areaIndex (0,5,6),false,(66919/200000)⟩⟩,
    ⟨.polynomial 9,[59, 50, 57, 53, 8],⟨areaIndex (0,5,6),true,(128181/1000000)⟩⟩, ⟨.polynomial 10,[58, 53, 57, 0, 27],⟨areaIndex (0,6,8),true,(132503/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(132503/1000000)⟩, ⟨areaIndex (0,5,6),true,(128181/1000000)⟩, ⟨areaIndex (0,5,6),false,(66919/200000)⟩,
    ⟨areaIndex (0,2,9),true,(3713/31250)⟩, ⟨areaIndex (0,2,8),true,(3713/31250)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (3,7,8),false,(201267/500000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (0,7,9),false,(538543/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(352543/1000000)⟩, ⟨areaIndex (0,4,7),false,(570997/1000000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[59, 53, 57, 1, 28],⟨areaIndex (0,6,9),true,(6313/62500)⟩⟩, ⟨.polynomial 12,[56, 0, 54, 53, 9],⟨areaIndex (0,5,6),true,(17161/125000)⟩⟩,
    ⟨.polynomial 13,[70, 45, 68, 52, 25],⟨areaIndex (0,3,8),true,(6331/62500)⟩⟩, ⟨.polynomial 14,[67, 50, 0, 51, 9],⟨areaIndex (0,3,4),true,(10839/50000)⟩⟩,
    ⟨.polynomial 15,[0, 43, 65, 51, 31],⟨areaIndex (3,4,5),true,(87567/250000)⟩⟩, ⟨.polynomial 16,[0, 43, 51, 44, 24],⟨areaIndex (4,5,9),true,(44033/250000)⟩⟩,
    ⟨.polynomial 17,[72, 39, 59, 50, 23],⟨areaIndex (0,5,7),true,(19859/125000)⟩⟩, ⟨.polynomial 18,[68, 42, 5, 1, 32],⟨areaIndex (4,5,6),true,(75153/250000)⟩⟩,
    ⟨.polynomial 19,[69, 42, 1, 47, 34],⟨areaIndex (4,5,7),true,(133013/1000000)⟩⟩, ⟨.polynomial 20,[2, 41, 62, 43, 35],⟨areaIndex (5,7,9),true,(96909/1000000)⟩⟩,
    ⟨.polynomial 21,[69, 47, 62, 2, 12],⟨areaIndex (4,6,7),true,(109403/1000000)⟩⟩, ⟨.polynomial 22,[63, 47, 11, 48, 13],⟨areaIndex (6,7,8),true,(14297/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(14297/125000)⟩, ⟨areaIndex (4,6,7),true,(109403/1000000)⟩, ⟨areaIndex (5,7,9),true,(96909/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(133013/1000000)⟩, ⟨areaIndex (4,5,6),true,(75153/250000)⟩, ⟨areaIndex (0,5,7),true,(19859/125000)⟩,
    ⟨areaIndex (4,5,9),true,(44033/250000)⟩, ⟨areaIndex (3,4,5),true,(87567/250000)⟩, ⟨areaIndex (0,3,4),true,(10839/50000)⟩,
    ⟨areaIndex (0,3,8),true,(6331/62500)⟩, ⟨areaIndex (0,5,6),true,(17161/125000)⟩, ⟨areaIndex (0,6,9),true,(6313/62500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[76, 2, 63, 56, 21],⟨areaIndex (3,7,9),true,(37573/250000)⟩⟩, ⟨.polynomial 24,[17, 56, 67, 63, 35],⟨areaIndex (0,3,8),true,(54497/500000)⟩⟩,
    ⟨.polynomial 25,[0, 53, 68, 61, 32],⟨areaIndex (0,4,8),true,(380667/1000000)⟩⟩, ⟨.polynomial 26,[0, 47, 69, 53, 31],⟨areaIndex (0,8,9),true,(75929/500000)⟩⟩,
    ⟨.polynomial 27,[19, 58, 69, 65, 37],⟨areaIndex (0,3,9),true,(61707/500000)⟩⟩, ⟨.polynomial 28,[0, 55, 1, 63, 24],⟨areaIndex (0,4,9),true,(175031/1000000)⟩⟩,
    ⟨.polynomial 29,[0, 50, 71, 56, 23],⟨areaIndex (0,8,9),true,(171177/1000000)⟩⟩, ⟨.polynomial 29,[1, 51, 72, 57, 43],⟨areaIndex (4,5,9),true,(64767/250000)⟩⟩,
    ⟨.polynomial 30,[85, 18, 65],⟨areaIndex (0,3,5),true,(40411/125000)⟩⟩, ⟨.polynomial 31,[49, 14, 12],⟨areaIndex (0,4,7),false,(58139/125000)⟩⟩,
    ⟨.polynomial 32,[50, 75, 2],⟨areaIndex (0,4,9),true,(196071/1000000)⟩⟩, ⟨.polynomial 33,[82, 75, 12],⟨areaIndex (0,4,7),true,(295403/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(295403/1000000)⟩, ⟨areaIndex (0,4,9),true,(196071/1000000)⟩, ⟨areaIndex (0,4,7),false,(58139/125000)⟩,
    ⟨areaIndex (0,3,5),true,(40411/125000)⟩, ⟨areaIndex (4,5,9),true,(64767/250000)⟩, ⟨areaIndex (0,8,9),true,(171177/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(175031/1000000)⟩, ⟨areaIndex (0,3,9),true,(61707/500000)⟩, ⟨areaIndex (0,8,9),true,(75929/500000)⟩,
    ⟨areaIndex (0,4,8),true,(380667/1000000)⟩, ⟨areaIndex (0,3,8),true,(54497/500000)⟩, ⟨areaIndex (3,7,9),true,(37573/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[17, 49, 14],⟨areaIndex (0,7,9),false,(234381/500000)⟩⟩, ⟨.polynomial 35,[77, 25, 13],⟨areaIndex (0,7,8),true,(339879/1000000)⟩⟩,
    ⟨.polynomial 36,[70, 13, 16],⟨areaIndex (3,5,9),true,(340201/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[91, 3, 1, 42, 41, 40, 39],⟨areaIndex (0,7,9),true,(75019/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[14, 55, 43, 42, 41, 40],⟨areaIndex (0,8,9),false,(4688/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[49, 47, 44, 43, 42, 41],⟨areaIndex (3,5,9),false,(54939/100000)⟩⟩,
    ⟨.polynomial 37,[3, 62],⟨areaIndex (4,5,9),true,(3249/12500)⟩⟩, ⟨.polynomial 2,[56, 3, 21],⟨areaIndex (0,5,7),false,(163779/500000)⟩⟩,
    ⟨.polynomial 5,[1, 70, 64],⟨areaIndex (4,5,8),true,(2787/6250)⟩⟩, ⟨.polynomial 38,[12, 14, 19, 86, 59],⟨areaIndex (0,3,9),true,(5001/31250)⟩⟩,
    ⟨.polynomial 9,[95, 86, 93, 27, 12],⟨areaIndex (0,5,6),true,(170533/1000000)⟩⟩, ⟨.polynomial 11,[94, 88, 12, 0, 63],⟨areaIndex (0,6,9),true,(12943/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(12943/100000)⟩, ⟨areaIndex (0,5,6),true,(170533/1000000)⟩, ⟨areaIndex (0,3,9),true,(5001/31250)⟩,
    ⟨areaIndex (4,5,8),true,(2787/6250)⟩, ⟨areaIndex (0,5,7),false,(163779/500000)⟩, ⟨areaIndex (4,5,9),true,(3249/12500)⟩,
    ⟨areaIndex (3,5,9),false,(54939/100000)⟩, ⟨areaIndex (0,8,9),false,(4688/15625)⟩, ⟨areaIndex (0,7,9),true,(75019/250000)⟩,
    ⟨areaIndex (3,5,9),true,(340201/1000000)⟩, ⟨areaIndex (0,7,8),true,(339879/1000000)⟩, ⟨areaIndex (0,7,9),false,(234381/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 39,[12, 89, 13, 29, 64],⟨areaIndex (0,7,9),true,(311969/1000000)⟩⟩, ⟨.polynomial 12,[30, 1, 90, 89, 12],⟨areaIndex (0,5,6),true,(11347/62500)⟩⟩,
    ⟨.polynomial 17,[17, 28, 91, 82, 8],⟨areaIndex (0,5,7),true,(34901/200000)⟩⟩, ⟨.polynomial 19,[100, 73, 0, 6, 65],⟨areaIndex (4,5,7),true,(173931/1000000)⟩⟩,
    ⟨.polynomial 20,[1, 72, 93, 74, 66],⟨areaIndex (5,7,9),true,(19737/200000)⟩⟩, ⟨.polynomial 23,[105, 0, 4, 85, 9],⟨areaIndex (3,7,9),true,(172629/1000000)⟩⟩,
    ⟨.polynomial 40,[18, 79, 94, 2, 10],⟨areaIndex (4,6,7),true,(33313/250000)⟩⟩, ⟨.polynomial 28,[9, 81, 24, 89, 50],⟨areaIndex (0,4,9),true,(210599/1000000)⟩⟩,
    ⟨.polynomial 29,[0, 76, 97, 82, 15],⟨areaIndex (4,5,9),true,(56079/200000)⟩⟩, ⟨.polynomial 41,[91, 76, 3, 83, 52],⟨areaIndex (4,7,9),true,(1689/10000)⟩⟩,
    ⟨.polynomial 42,[74, 105, 8],⟨areaIndex (4,5,6),false,(96489/200000)⟩⟩, ⟨.polynomial 31,[75, 8, 7],⟨areaIndex (0,4,7),false,(408561/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(408561/1000000)⟩, ⟨areaIndex (4,5,6),false,(96489/200000)⟩, ⟨areaIndex (4,7,9),true,(1689/10000)⟩,
    ⟨areaIndex (4,5,9),true,(56079/200000)⟩, ⟨areaIndex (0,4,9),true,(210599/1000000)⟩, ⟨areaIndex (4,6,7),true,(33313/250000)⟩,
    ⟨areaIndex (3,7,9),true,(172629/1000000)⟩, ⟨areaIndex (5,7,9),true,(19737/200000)⟩, ⟨areaIndex (4,5,7),true,(173931/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(34901/200000)⟩, ⟨areaIndex (0,5,6),true,(11347/62500)⟩, ⟨areaIndex (0,7,9),true,(311969/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 32,[76, 101, 3],⟨areaIndex (0,4,9),true,(108699/500000)⟩⟩, ⟨.polynomial 33,[108, 101, 6],⟨areaIndex (0,4,7),true,(79813/250000)⟩⟩,
    ⟨.polynomial 43,[11, 76, 84],⟨areaIndex (0,7,8),false,(550961/1000000)⟩⟩, ⟨.polynomial 34,[12, 76, 10],⟨areaIndex (0,7,9),false,(451353/1000000)⟩⟩,
    ⟨.polynomial 44,[5, 12, 89],⟨areaIndex (4,6,7),false,(107757/500000)⟩⟩, ⟨.polynomial 45,[8, 91, 85],⟨areaIndex (4,5,8),true,(93279/200000)⟩⟩,
    ⟨.polynomial 46,[8, 92, 85],⟨areaIndex (4,7,8),true,(3549/10000)⟩⟩, ⟨.polynomial 1,[83, 5, 15],⟨areaIndex (0,5,7),false,(131907/500000)⟩⟩,
    ⟨.polynomial 9,[117, 108, 115, 17, 8],⟨areaIndex (0,5,6),true,(3089/15625)⟩⟩, ⟨.polynomial 11,[116, 110, 8, 0, 85],⟨areaIndex (0,6,9),true,(28407/200000)⟩⟩,
    ⟨.polynomial 12,[19, 0, 111, 110, 6],⟨areaIndex (0,5,6),true,(197911/1000000)⟩⟩, ⟨.polynomial 47,[120, 96, 0, 19, 12],⟨areaIndex (0,5,7),true,(205131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(205131/1000000)⟩, ⟨areaIndex (0,5,6),true,(197911/1000000)⟩, ⟨areaIndex (0,6,9),true,(28407/200000)⟩,
    ⟨areaIndex (0,5,6),true,(3089/15625)⟩, ⟨areaIndex (0,5,7),false,(131907/500000)⟩, ⟨areaIndex (4,7,8),true,(3549/10000)⟩,
    ⟨areaIndex (4,5,8),true,(93279/200000)⟩, ⟨areaIndex (4,6,7),false,(107757/500000)⟩, ⟨areaIndex (0,7,9),false,(451353/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(550961/1000000)⟩, ⟨areaIndex (0,4,7),true,(79813/250000)⟩, ⟨areaIndex (0,4,9),true,(108699/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 19,[121, 94, 0, 6, 86],⟨areaIndex (4,5,7),true,(195749/1000000)⟩⟩, ⟨.polynomial 40,[11, 98, 113, 0, 8],⟨areaIndex (0,5,7),true,(55559/250000)⟩⟩,
    ⟨.polynomial 40,[12, 99, 114, 1, 6],⟨areaIndex (4,6,7),true,(45387/250000)⟩⟩, ⟨.polynomial 48,[13, 97, 1, 8, 12],⟨areaIndex (4,5,7),true,(197041/1000000)⟩⟩,
    ⟨.polynomial 31,[92, 2, 0],⟨areaIndex (0,4,7),false,(8443/25000)⟩⟩, ⟨.polynomial 33,[0, 117, 2],⟨areaIndex (0,4,6),false,(15793/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(15793/250000)⟩, ⟨areaIndex (0,4,7),false,(8443/25000)⟩, ⟨areaIndex (4,5,7),true,(197041/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(45387/250000)⟩, ⟨areaIndex (0,5,7),true,(55559/250000)⟩, ⟨areaIndex (4,5,7),true,(195749/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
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
  exact false_of_endpoints (l := 125) (u := 0)
    (index := areaIndex (0,4,6)) (low := (93/1000)) (high := (15793/250000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmppp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
