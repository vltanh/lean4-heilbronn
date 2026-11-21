module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmppmmmmpm

/-! Scalar-area row `rmmpmppmmmmpm` of the six-contact IIRR proof. -/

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


namespace rmmpmppmmmmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,5,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,2,3,5⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨4,0,3,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,0,5,1,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨5,0,1,6,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨5,3,4,7,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨7,4,5,1,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.quad (4,7,9,8) [6] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def terms33 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply signed_clause hs terms33 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel34 : Relation := (.fan (0,5,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.fan (0,5,9) 7)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (0,1,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (0,1,9) 7)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (0,7,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (2,5,8) 9)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,4,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,5,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,7,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨5,0,2,3,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨7,0,5,1,8⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨7,0,5,1,9⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨7,0,1,8,9⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,0,3,4,7⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause33_holds p hs,
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[14, 51, 30],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 1,[15, 51, 48],⟨areaIndex (4,5,7),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 2,[8, 38, 25],⟨areaIndex (3,7,8),false,(70769/125000)⟩⟩, ⟨.polynomial 3,[9, 35, 24],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩,
    ⟨.polynomial 4,[9, 36, 23],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 5,[63, 57, 61, 60, 21],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[64, 52, 63, 60, 23],⟨areaIndex (0,3,5),true,(124191/1000000)⟩⟩, ⟨.polynomial 7,[65, 52, 63, 61, 23],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 8,[2, 56, 64, 61, 21],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩, ⟨.polynomial 9,[0, 58, 1, 62, 21],⟨areaIndex (0,2,4),true,(38899/250000)⟩⟩,
    ⟨.polynomial 10,[68, 45, 3, 53, 25],⟨areaIndex (2,3,5),true,(137987/1000000)⟩⟩, ⟨.polynomial 11,[0, 50, 54, 51, 17],⟨areaIndex (2,3,4),true,(68497/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(68497/500000)⟩, ⟨areaIndex (2,3,5),true,(137987/1000000)⟩, ⟨areaIndex (0,2,4),true,(38899/250000)⟩,
    ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩, ⟨areaIndex (0,3,5),true,(124191/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩,
    ⟨areaIndex (3,7,8),false,(70769/125000)⟩, ⟨areaIndex (4,5,7),false,(384997/1000000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[49, 45, 48, 46, 18],⟨areaIndex (3,1,7),true,(60153/500000)⟩⟩, ⟨.polynomial 13,[3, 53, 66, 1, 23],⟨areaIndex (0,3,4),true,(4531/20000)⟩⟩,
    ⟨.polynomial 14,[0, 43, 67, 52, 22],⟨areaIndex (0,4,9),true,(146611/1000000)⟩⟩, ⟨.polynomial 15,[28, 13, 65, 46, 68],⟨areaIndex (4,1,7),false,(416657/1000000)⟩⟩,
    ⟨.polynomial 16,[7, 56, 69, 5, 26],⟨areaIndex (0,3,5),true,(180673/1000000)⟩⟩, ⟨.polynomial 17,[0, 48, 65, 57, 31],⟨areaIndex (3,5,1),true,(107457/1000000)⟩⟩,
    ⟨.polynomial 18,[1, 41, 64, 54, 24],⟨areaIndex (0,5,7),true,(108149/1000000)⟩⟩, ⟨.polynomial 19,[67, 43, 65, 45, 18],⟨areaIndex (5,1,8),true,(128181/1000000)⟩⟩,
    ⟨.polynomial 20,[60, 42, 56, 49, 16],⟨areaIndex (4,5,7),true,(159831/1000000)⟩⟩, ⟨.polynomial 21,[8, 40, 55, 41, 16],⟨areaIndex (1,7,8),true,(123311/1000000)⟩⟩,
    ⟨.polynomial 22,[1, 42, 49, 47, 6],⟨areaIndex (5,7,9),true,(97949/1000000)⟩⟩, ⟨.polynomial 23,[15, 58, 69, 66, 32],⟨areaIndex (0,3,8),true,(46103/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(46103/250000)⟩, ⟨areaIndex (5,7,9),true,(97949/1000000)⟩, ⟨areaIndex (1,7,8),true,(123311/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(159831/1000000)⟩, ⟨areaIndex (5,1,8),true,(128181/1000000)⟩, ⟨areaIndex (0,5,7),true,(108149/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(107457/1000000)⟩, ⟨areaIndex (0,3,5),true,(180673/1000000)⟩, ⟨areaIndex (4,1,7),false,(416657/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(146611/1000000)⟩, ⟨areaIndex (0,3,4),true,(4531/20000)⟩, ⟨areaIndex (3,1,7),true,(60153/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[16, 45, 68, 65, 36],⟨areaIndex (2,8,9),true,(11919/125000)⟩⟩, ⟨.polynomial 25,[1, 46, 69, 60, 37],⟨areaIndex (3,8,9),true,(99811/1000000)⟩⟩,
    ⟨.polynomial 26,[65, 44, 0, 54, 30],⟨areaIndex (3,7,8),true,(347059/1000000)⟩⟩, ⟨.polynomial 27,[62, 5, 0, 7, 32],⟨areaIndex (5,7,8),true,(20319/125000)⟩⟩,
    ⟨.polynomial 28,[63, 46, 2, 0, 25],⟨areaIndex (5,8,9),true,(71329/500000)⟩⟩, ⟨.polynomial 29,[63, 47, 3, 7, 26],⟨areaIndex (1,8,9),true,(6787/50000)⟩⟩,
    ⟨.polynomial 30,[15, 48, 74, 57, 34],⟨areaIndex (0,7,9),true,(127683/500000)⟩⟩, ⟨.polynomial 31,[69, 49, 5, 58, 35],⟨areaIndex (3,7,9),true,(235459/1000000)⟩⟩,
    ⟨.polynomial 32,[36],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[91, 23, 25, 36, 35, 34, 33],⟨areaIndex (0,2,9),true,(124299/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[17, 87, 80, 37, 36, 35, 34],⟨areaIndex (0,5,9),true,(460669/1000000)⟩⟩, ⟨.polynomial 33,[63, 53],⟨areaIndex (3,7,8),true,(93/250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(93/250)⟩, ⟨areaIndex (0,5,9),true,(460669/1000000)⟩, ⟨areaIndex (0,2,9),true,(124299/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,7,9),true,(235459/1000000)⟩, ⟨areaIndex (0,7,9),true,(127683/500000)⟩,
    ⟨areaIndex (1,8,9),true,(6787/50000)⟩, ⟨areaIndex (5,8,9),true,(71329/500000)⟩, ⟨areaIndex (5,7,8),true,(20319/125000)⟩,
    ⟨areaIndex (3,7,8),true,(347059/1000000)⟩, ⟨areaIndex (3,8,9),true,(99811/1000000)⟩, ⟨areaIndex (2,8,9),true,(11919/125000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[1, 80, 7],⟨areaIndex (0,5,8),true,(696327/1000000)⟩⟩, ⟨.polynomial 35,[18, 6, 14],⟨areaIndex (0,5,9),true,(57683/125000)⟩⟩,
    ⟨.polynomial 36,[49, 82, 8],⟨areaIndex (0,1,9),false,(294863/500000)⟩⟩, ⟨.polynomial 37,[0, 8, 59],⟨areaIndex (0,1,7),false,(3017/12500)⟩⟩,
    ⟨.polynomial 38,[9, 84, 58],⟨areaIndex (0,7,8),true,(220683/500000)⟩⟩, ⟨.polynomial 39,[50, 16, 12],⟨areaIndex (2,5,9),false,(65829/100000)⟩⟩,
    ⟨.polynomial 40,[49, 80, 16],⟨areaIndex (4,8,9),false,(148189/1000000)⟩⟩, ⟨.polynomial 2,[49, 79, 15],⟨areaIndex (3,7,8),false,(2483/5000)⟩⟩,
    ⟨.polynomial 2,[50, 80, 8],⟨areaIndex (5,7,8),false,(17947/62500)⟩⟩, ⟨.polynomial 41,[81, 13, 22],⟨areaIndex (3,5,9),true,(53301/125000)⟩⟩,
    ⟨.polynomial 4,[51, 20, 16],⟨areaIndex (3,1,9),false,(282293/500000)⟩⟩, ⟨.polynomial 42,[15, 21, 65],⟨areaIndex (3,7,8),true,(42827/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(42827/100000)⟩, ⟨areaIndex (3,1,9),false,(282293/500000)⟩, ⟨areaIndex (3,5,9),true,(53301/125000)⟩,
    ⟨areaIndex (5,7,8),false,(17947/62500)⟩, ⟨areaIndex (3,7,8),false,(2483/5000)⟩, ⟨areaIndex (4,8,9),false,(148189/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(65829/100000)⟩, ⟨areaIndex (0,7,8),true,(220683/500000)⟩, ⟨areaIndex (0,1,7),false,(3017/12500)⟩,
    ⟨areaIndex (0,1,9),false,(294863/500000)⟩, ⟨areaIndex (0,5,9),true,(57683/125000)⟩, ⟨areaIndex (0,5,8),true,(696327/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 42,[4, 22, 66],⟨areaIndex (3,7,9),false,(303789/1000000)⟩⟩, ⟨.polynomial 5,[107, 101, 105, 35, 65],⟨areaIndex (0,2,4),true,(42451/250000)⟩⟩,
    ⟨.polynomial 7,[108, 95, 106, 26, 66],⟨areaIndex (0,2,8),true,(162031/1000000)⟩⟩, ⟨.polynomial 8,[1, 99, 107, 104, 64],⟨areaIndex (0,2,5),true,(98151/1000000)⟩⟩,
    ⟨.polynomial 10,[110, 87, 35, 95, 67],⟨areaIndex (2,3,5),true,(147513/1000000)⟩⟩, ⟨.polynomial 12,[35, 5, 89, 87, 59],⟨areaIndex (3,1,7),true,(29399/200000)⟩⟩,
    ⟨.polynomial 43,[2, 89, 17, 1, 63],⟨areaIndex (0,3,5),true,(190599/1000000)⟩⟩, ⟨.polynomial 18,[0, 27, 18, 91, 61],⟨areaIndex (0,5,7),true,(127289/1000000)⟩⟩,
    ⟨.polynomial 21,[2, 26, 90, 76, 9],⟨areaIndex (1,7,8),true,(74829/500000)⟩⟩, ⟨.polynomial 44,[1, 0, 16, 82, 12],⟨areaIndex (0,1,7),true,(41857/200000)⟩⟩,
    ⟨.polynomial 44,[2, 1, 17, 83, 18],⟨areaIndex (5,7,8),true,(7781/31250)⟩⟩, ⟨.polynomial 44,[19, 14, 18, 84, 3],⟨areaIndex (1,7,8),false,(44403/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(44403/200000)⟩, ⟨areaIndex (5,7,8),true,(7781/31250)⟩, ⟨areaIndex (0,1,7),true,(41857/200000)⟩,
    ⟨areaIndex (1,7,8),true,(74829/500000)⟩, ⟨areaIndex (0,5,7),true,(127289/1000000)⟩, ⟨areaIndex (0,3,5),true,(190599/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(29399/200000)⟩, ⟨areaIndex (2,3,5),true,(147513/1000000)⟩, ⟨areaIndex (0,2,5),true,(98151/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(162031/1000000)⟩, ⟨areaIndex (0,2,4),true,(42451/250000)⟩, ⟨areaIndex (3,7,9),false,(303789/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 45,[4, 80, 29, 85, 20],⟨areaIndex (5,7,9),true,(147443/1000000)⟩⟩, ⟨.polynomial 46,[3, 79, 20, 81, 1],⟨areaIndex (0,7,9),true,(272551/1000000)⟩⟩,
    ⟨.polynomial 23,[11, 97, 25, 105, 71],⟨areaIndex (0,3,8),true,(19771/100000)⟩⟩, ⟨.polynomial 47,[0, 4, 22, 98, 75],⟨areaIndex (3,7,8),true,(434393/1000000)⟩⟩,
    ⟨.polynomial 47,[76, 20, 1, 5, 99],⟨areaIndex (0,7,8),false,(514729/1000000)⟩⟩, ⟨.polynomial 48,[2, 83, 109, 1, 0],⟨areaIndex (3,8,9),true,(57103/500000)⟩⟩,
    ⟨.polynomial 28,[101, 84, 0, 7, 22],⟨areaIndex (5,8,9),true,(187229/1000000)⟩⟩, ⟨.polynomial 49,[33, 21, 29, 109, 25],⟨areaIndex (0,3,9),true,(36427/250000)⟩⟩,
    ⟨.polynomial 50,[0, 35, 6, 106, 19],⟨areaIndex (0,4,9),true,(224449/1000000)⟩⟩, ⟨.polynomial 30,[0, 87, 113, 36, 26],⟨areaIndex (0,7,9),true,(162683/500000)⟩⟩,
    ⟨.polynomial 34,[82, 114, 3],⟨areaIndex (0,5,9),false,(538237/1000000)⟩⟩, ⟨.polynomial 35,[15, 1, 10],⟨areaIndex (0,5,9),true,(300049/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300049/500000)⟩, ⟨areaIndex (0,5,9),false,(538237/1000000)⟩, ⟨areaIndex (0,7,9),true,(162683/500000)⟩,
    ⟨areaIndex (0,4,9),true,(224449/1000000)⟩, ⟨areaIndex (0,3,9),true,(36427/250000)⟩, ⟨areaIndex (5,8,9),true,(187229/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(57103/500000)⟩, ⟨areaIndex (0,7,8),false,(514729/1000000)⟩, ⟨areaIndex (3,7,8),true,(434393/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(19771/100000)⟩, ⟨areaIndex (0,7,9),true,(272551/1000000)⟩, ⟨areaIndex (5,7,9),true,(147443/1000000)⟩] ++ state4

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,5,9)) (low := (300049/500000)) (high := (538237/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmppmmmmpm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
