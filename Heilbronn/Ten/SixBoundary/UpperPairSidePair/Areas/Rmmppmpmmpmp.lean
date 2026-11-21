module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmpmmpmp

/-! Scalar-area row `rmmppmpmmpmp` of the six-contact IIRR proof. -/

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


namespace rmmppmpmmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,4,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,0,2,5,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,0,2,5,1⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,0,4,1,6⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

def clause30 : Clause := [(rel30.index facts true).getD []]

def terms31 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply signed_clause hs terms31 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel32 : Relation := (.fan (2,4,8) 9)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.fan (2,5,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (3,5,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.fan (3,7,8) 9)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (4,1,7) 6)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨3,0,4,8,9⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (0,3,5) 7)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (3,4,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨0,2,4,5,7⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨2,0,3,5,9⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.fan (0,2,5) 7)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨2,0,3,4,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨5,0,2,3,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨0,2,5,7,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨9,2,3,5,8⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    clause31_holds p hs,
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 49, 41],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[18, 50, 32],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[18, 57, 31],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 3,[19, 55, 31],⟨areaIndex (0,4,7),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 3,[20, 58, 56],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 4,[13, 36, 27],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 5,[70, 62, 68, 66, 26],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 6,[70, 60, 68, 64, 21],⟨areaIndex (0,2,4),true,(268273/1000000)⟩⟩,
    ⟨.polynomial 6,[71, 61, 69, 65, 28],⟨areaIndex (0,5,8),true,(325223/1000000)⟩⟩, ⟨.polynomial 7,[71, 62, 70, 65, 29],⟨areaIndex (0,1,8),true,(299601/1000000)⟩⟩,
    ⟨.polynomial 8,[67, 60, 65, 62, 7],⟨areaIndex (0,4,7),true,(128181/1000000)⟩⟩, ⟨.polynomial 9,[75, 56, 73, 59, 31],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,4,7),true,(128181/1000000)⟩, ⟨areaIndex (0,1,8),true,(299601/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(325223/1000000)⟩, ⟨areaIndex (0,2,4),true,(268273/1000000)⟩, ⟨areaIndex (0,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩, ⟨areaIndex (0,4,7),false,(384997/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(570997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[76, 46, 71, 58, 10],⟨areaIndex (2,3,5),true,(94669/1000000)⟩⟩, ⟨.polynomial 11,[6, 51, 71, 52, 21],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩,
    ⟨.polynomial 11,[7, 52, 72, 53, 32],⟨areaIndex (3,1,8),true,(283151/1000000)⟩⟩, ⟨.polynomial 12,[3, 52, 61, 54, 9],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩,
    ⟨.polynomial 13,[56, 47, 53, 51, 25],⟨areaIndex (3,5,9),true,(152181/1000000)⟩⟩, ⟨.polynomial 14,[56, 48, 54, 2, 26],⟨areaIndex (3,1,9),true,(53299/200000)⟩⟩,
    ⟨.polynomial 15,[75, 63, 38, 24, 33],⟨areaIndex (2,4,5),true,(402279/1000000)⟩⟩, ⟨.polynomial 16,[5, 46, 76, 57, 30],⟨areaIndex (0,4,8),true,(63019/250000)⟩⟩,
    ⟨.polynomial 17,[6, 45, 9, 59, 35],⟨areaIndex (3,4,7),true,(204063/1000000)⟩⟩, ⟨.polynomial 18,[77, 48, 1, 51, 37],⟨areaIndex (4,1,8),true,(116229/1000000)⟩⟩,
    ⟨.polynomial 19,[79, 46, 11, 51, 17],⟨areaIndex (0,4,6),true,(133911/1000000)⟩⟩, ⟨.polynomial 20,[62, 46, 60, 1, 32],⟨areaIndex (4,1,9),true,(220971/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(220971/1000000)⟩, ⟨areaIndex (0,4,6),true,(133911/1000000)⟩, ⟨areaIndex (4,1,8),true,(116229/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(204063/1000000)⟩, ⟨areaIndex (0,4,8),true,(63019/250000)⟩, ⟨areaIndex (2,4,5),true,(402279/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(53299/200000)⟩, ⟨areaIndex (3,5,9),true,(152181/1000000)⟩, ⟨areaIndex (2,3,4),true,(12151/100000)⟩,
    ⟨areaIndex (3,1,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩, ⟨areaIndex (2,3,5),true,(94669/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[86, 63, 80, 12, 37],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 22,[0, 50, 81, 58, 35],⟨areaIndex (0,1,7),true,(107643/1000000)⟩⟩,
    ⟨.polynomial 23,[1, 2, 82, 8, 36],⟨areaIndex (0,1,9),true,(5597/25000)⟩⟩, ⟨.polynomial 24,[1, 51, 77, 52, 23],⟨areaIndex (1,6,7),true,(93397/1000000)⟩⟩,
    ⟨.polynomial 25,[8, 69, 77, 72, 32],⟨areaIndex (0,2,8),true,(63729/200000)⟩⟩, ⟨.polynomial 26,[80, 60, 78, 12, 27],⟨areaIndex (5,8,9),true,(10973/100000)⟩⟩,
    ⟨.polynomial 27,[3, 61, 79, 12, 28],⟨areaIndex (1,8,9),true,(62397/500000)⟩⟩, ⟨.polynomial 28,[77, 54, 72, 68, 38],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 29,[41],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 30,[38],⟨areaIndex (3,1,8),true,(288607/1000000)⟩⟩,
    ⟨.polynomial 30,[42],⟨areaIndex (4,1,8),true,(221841/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[99, 27, 6, 38, 37, 36, 35],⟨areaIndex (0,2,9),true,(202341/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(202341/1000000)⟩, ⟨areaIndex (4,1,8),true,(221841/1000000)⟩, ⟨areaIndex (3,1,8),true,(288607/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (2,4,9),true,(279/2500)⟩, ⟨areaIndex (1,8,9),true,(62397/500000)⟩,
    ⟨areaIndex (5,8,9),true,(10973/100000)⟩, ⟨areaIndex (0,2,8),true,(63729/200000)⟩, ⟨areaIndex (1,6,7),true,(93397/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(5597/25000)⟩, ⟨areaIndex (0,1,7),true,(107643/1000000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[95, 93, 27, 39, 38, 37, 36],⟨areaIndex (0,5,9),true,(101197/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[12, 93, 27, 40, 39, 38, 37],⟨areaIndex (0,1,9),true,(67027/200000)⟩⟩,
    ⟨.polynomial 31,[18, 87],⟨areaIndex (0,3,8),true,(71169/200000)⟩⟩, ⟨.polynomial 31,[56, 88],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[27, 21, 82, 43, 42, 41, 40],⟨areaIndex (2,5,9),true,(114417/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[8, 76, 44, 43, 42, 41],⟨areaIndex (3,5,9),true,(93/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[81, 8, 45, 44, 43, 42],⟨areaIndex (3,1,9),true,(267983/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[22, 75, 46, 45, 44, 43],⟨areaIndex (3,7,9),true,(4117/31250)⟩⟩,
    ⟨.polynomial 0,[8, 93, 85],⟨areaIndex (0,2,8),true,(388341/1000000)⟩⟩, ⟨.polynomial 2,[61, 22, 74],⟨areaIndex (0,5,6),false,(265043/500000)⟩⟩,
    ⟨.polynomial 3,[62, 35, 98],⟨areaIndex (4,5,7),false,(66977/125000)⟩⟩, ⟨.polynomial 32,[15, 88, 70],⟨areaIndex (2,4,8),true,(186/625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (4,5,7),false,(66977/125000)⟩, ⟨areaIndex (0,5,6),false,(265043/500000)⟩,
    ⟨areaIndex (0,2,8),true,(388341/1000000)⟩, ⟨areaIndex (3,7,9),true,(4117/31250)⟩, ⟨areaIndex (3,1,9),true,(267983/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(93/500)⟩, ⟨areaIndex (2,5,9),true,(114417/500000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(71169/200000)⟩, ⟨areaIndex (0,1,9),true,(67027/200000)⟩, ⟨areaIndex (0,5,9),true,(101197/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 33,[7, 89, 18],⟨areaIndex (2,5,8),true,(107891/250000)⟩⟩, ⟨.polynomial 34,[7, 80, 19],⟨areaIndex (3,5,8),true,(38873/100000)⟩⟩,
    ⟨.polynomial 4,[7, 81, 19],⟨areaIndex (3,1,8),true,(485777/1000000)⟩⟩, ⟨.polynomial 4,[59, 82, 20],⟨areaIndex (3,1,9),false,(582343/1000000)⟩⟩,
    ⟨.polynomial 35,[8, 83, 73],⟨areaIndex (3,7,8),true,(19859/62500)⟩⟩, ⟨.polynomial 36,[79, 77, 25],⟨areaIndex (4,1,7),true,(279397/1000000)⟩⟩,
    ⟨.polynomial 6,[117, 34, 9, 111, 68],⟨areaIndex (0,2,4),true,(415213/1000000)⟩⟩, ⟨.polynomial 6,[118, 35, 10, 112, 75],⟨areaIndex (0,5,8),true,(251677/500000)⟩⟩,
    ⟨.polynomial 37,[115, 36, 17, 113, 70],⟨areaIndex (0,3,4),true,(387659/1000000)⟩⟩, ⟨.polynomial 8,[114, 107, 34, 109, 11],⟨areaIndex (0,4,7),true,(145251/1000000)⟩⟩,
    ⟨.polynomial 9,[122, 103, 120, 42, 78],⟨areaIndex (2,3,1),true,(56167/500000)⟩⟩, ⟨.polynomial 10,[123, 17, 118, 105, 57],⟨areaIndex (2,3,5),true,(1849/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(1849/15625)⟩, ⟨areaIndex (2,3,1),true,(56167/500000)⟩, ⟨areaIndex (0,4,7),true,(145251/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(387659/1000000)⟩, ⟨areaIndex (0,5,8),true,(251677/500000)⟩, ⟨areaIndex (0,2,4),true,(415213/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(279397/1000000)⟩, ⟨areaIndex (3,7,8),true,(19859/62500)⟩, ⟨areaIndex (3,1,9),false,(582343/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(485777/1000000)⟩, ⟨areaIndex (3,5,8),true,(38873/100000)⟩, ⟨areaIndex (2,5,8),true,(107891/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 38,[3, 91, 21, 97, 69],⟨areaIndex (0,3,9),true,(202773/1000000)⟩⟩, ⟨.polynomial 39,[36, 8, 22, 94, 69],⟨areaIndex (0,3,7),true,(97407/1000000)⟩⟩,
    ⟨.polynomial 12,[3, 99, 108, 101, 10],⟨areaIndex (2,3,4),true,(128771/1000000)⟩⟩, ⟨.polynomial 13,[30, 94, 100, 13, 72],⟨areaIndex (3,5,9),true,(107963/500000)⟩⟩,
    ⟨.polynomial 14,[103, 95, 101, 13, 73],⟨areaIndex (3,1,9),true,(321757/1000000)⟩⟩, ⟨.polynomial 40,[10, 92, 122, 17, 25],⟨areaIndex (2,4,5),true,(106021/250000)⟩⟩,
    ⟨.polynomial 41,[11, 31, 122, 18, 79],⟨areaIndex (0,4,8),true,(301553/1000000)⟩⟩, ⟨.polynomial 17,[10, 13, 9, 106, 82],⟨areaIndex (3,4,7),true,(31937/125000)⟩⟩,
    ⟨.polynomial 42,[125, 94, 45, 98, 83],⟨areaIndex (4,5,6),true,(94073/1000000)⟩⟩, ⟨.polynomial 19,[126, 93, 11, 0, 22],⟨areaIndex (0,4,6),true,(145957/1000000)⟩⟩,
    ⟨.polynomial 43,[7, 93, 22, 107, 79],⟨areaIndex (2,4,9),true,(116283/1000000)⟩⟩, ⟨.polynomial 44,[4, 102, 120, 109, 88],⟨areaIndex (4,8,9),true,(97909/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(97909/1000000)⟩, ⟨areaIndex (2,4,9),true,(116283/1000000)⟩, ⟨areaIndex (0,4,6),true,(145957/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(94073/1000000)⟩, ⟨areaIndex (3,4,7),true,(31937/125000)⟩, ⟨areaIndex (0,4,8),true,(301553/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(106021/250000)⟩, ⟨areaIndex (3,1,9),true,(321757/1000000)⟩, ⟨areaIndex (3,5,9),true,(107963/500000)⟩,
    ⟨areaIndex (2,3,4),true,(128771/1000000)⟩, ⟨areaIndex (0,3,7),true,(97407/1000000)⟩, ⟨areaIndex (0,3,9),true,(202773/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 26,[35, 103, 121, 8, 70],⟨areaIndex (5,8,9),true,(39491/250000)⟩⟩, ⟨.polynomial 27,[35, 104, 122, 8, 71],⟨areaIndex (1,8,9),true,(16717/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[138, 19, 29, 77, 76, 75, 74],⟨areaIndex (0,2,9),true,(261423/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[134, 132, 19, 78, 77, 76, 75],⟨areaIndex (0,5,9),true,(453369/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[16, 10, 27, 79, 78, 77, 76],⟨areaIndex (2,5,9),true,(287147/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[9, 24, 80, 79, 78, 77],⟨areaIndex (3,7,9),true,(78169/500000)⟩⟩,
    ⟨.polynomial 0,[3, 127, 119],⟨areaIndex (0,2,8),true,(447423/1000000)⟩⟩, ⟨.polynomial 45,[17, 131, 115],⟨areaIndex (0,3,5),true,(283407/1000000)⟩⟩,
    ⟨.polynomial 1,[19, 129, 111],⟨areaIndex (0,3,8),true,(388773/1000000)⟩⟩, ⟨.polynomial 2,[97, 11, 12],⟨areaIndex (0,5,6),false,(516967/1000000)⟩⟩,
    ⟨.polynomial 3,[98, 24, 134],⟨areaIndex (4,5,7),false,(259373/500000)⟩⟩, ⟨.polynomial 32,[12, 124, 11],⟨areaIndex (2,4,8),true,(38399/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(38399/125000)⟩, ⟨areaIndex (4,5,7),false,(259373/500000)⟩, ⟨areaIndex (0,5,6),false,(516967/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(388773/1000000)⟩, ⟨areaIndex (0,3,5),true,(283407/1000000)⟩, ⟨areaIndex (0,2,8),true,(447423/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(78169/500000)⟩, ⟨areaIndex (2,5,9),true,(287147/1000000)⟩, ⟨areaIndex (0,5,9),true,(453369/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(261423/1000000)⟩, ⟨areaIndex (1,8,9),true,(16717/100000)⟩, ⟨areaIndex (5,8,9),true,(39491/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 33,[7, 125, 11],⟨areaIndex (2,5,8),true,(538111/1000000)⟩⟩, ⟨.polynomial 46,[122, 116, 13],⟨areaIndex (3,4,8),true,(283909/1000000)⟩⟩,
    ⟨.polynomial 34,[22, 117, 13],⟨areaIndex (3,5,8),true,(46689/100000)⟩⟩, ⟨.polynomial 4,[22, 118, 13],⟨areaIndex (3,1,8),true,(581927/1000000)⟩⟩,
    ⟨.polynomial 4,[96, 119, 14],⟨areaIndex (3,1,9),false,(539967/1000000)⟩⟩, ⟨.polynomial 35,[11, 120, 110],⟨areaIndex (3,7,8),true,(171169/500000)⟩⟩,
    ⟨.polynomial 5,[154, 146, 152, 33, 110],⟨areaIndex (0,3,1),true,(37249/250000)⟩⟩, ⟨.polynomial 47,[36, 143, 154, 33, 107],⟨areaIndex (0,2,7),true,(3267/31250)⟩⟩,
    ⟨.polynomial 6,[155, 25, 13, 149, 106],⟨areaIndex (0,2,4),true,(7534/15625)⟩⟩, ⟨.polynomial 6,[156, 26, 14, 150, 113],⟨areaIndex (0,5,8),true,(146133/250000)⟩⟩,
    ⟨.polynomial 8,[151, 144, 24, 146, 12],⟨areaIndex (0,4,7),true,(2361/15625)⟩⟩, ⟨.polynomial 48,[152, 144, 28, 19, 109],⟨areaIndex (0,4,9),true,(49179/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(49179/200000)⟩, ⟨areaIndex (0,4,7),true,(2361/15625)⟩, ⟨areaIndex (0,5,8),true,(146133/250000)⟩,
    ⟨areaIndex (0,2,4),true,(7534/15625)⟩, ⟨areaIndex (0,2,7),true,(3267/31250)⟩, ⟨areaIndex (0,3,1),true,(37249/250000)⟩,
    ⟨areaIndex (3,7,8),true,(171169/500000)⟩, ⟨areaIndex (3,1,9),false,(539967/1000000)⟩, ⟨areaIndex (3,1,8),true,(581927/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(46689/100000)⟩, ⟨areaIndex (3,4,8),true,(283909/1000000)⟩, ⟨areaIndex (2,5,8),true,(538111/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 49,[160, 19, 159, 142, 95],⟨areaIndex (2,3,5),true,(130539/1000000)⟩⟩, ⟨.polynomial 50,[161, 9, 6, 144, 114],⟨areaIndex (2,3,1),true,(123269/1000000)⟩⟩,
    ⟨.polynomial 39,[7, 8, 17, 131, 106],⟨areaIndex (0,3,7),true,(21787/200000)⟩⟩, ⟨.polynomial 12,[1, 136, 145, 138, 10],⟨areaIndex (2,3,4),true,(3519/25000)⟩⟩,
    ⟨.polynomial 51,[7, 139, 156, 0, 113],⟨areaIndex (0,3,4),true,(436527/1000000)⟩⟩, ⟨.polynomial 41,[8, 66, 157, 17, 114],⟨areaIndex (0,4,8),true,(12931/40000)⟩⟩,
    ⟨.polynomial 42,[159, 128, 32, 132, 117],⟨areaIndex (4,5,6),true,(95441/1000000)⟩⟩, ⟨.polynomial 19,[160, 127, 8, 0, 20],⟨areaIndex (0,4,6),true,(7611/50000)⟩⟩,
    ⟨.polynomial 52,[167, 131, 161, 19, 118],⟨areaIndex (2,4,5),true,(487981/1000000)⟩⟩, ⟨.polynomial 53,[25, 132, 162, 18, 119],⟨areaIndex (3,4,5),true,(428091/1000000)⟩⟩,
    ⟨.polynomial 44,[4, 137, 155, 20, 123],⟨areaIndex (4,8,9),true,(102401/1000000)⟩⟩, ⟨.polynomial 54,[13, 138, 156, 20, 124],⟨areaIndex (5,8,9),true,(177321/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(177321/1000000)⟩, ⟨areaIndex (4,8,9),true,(102401/1000000)⟩, ⟨areaIndex (3,4,5),true,(428091/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(487981/1000000)⟩, ⟨areaIndex (0,4,6),true,(7611/50000)⟩, ⟨areaIndex (4,5,6),true,(95441/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(12931/40000)⟩, ⟨areaIndex (0,3,4),true,(436527/1000000)⟩, ⟨areaIndex (2,3,4),true,(3519/25000)⟩,
    ⟨areaIndex (0,3,7),true,(21787/200000)⟩, ⟨areaIndex (2,3,1),true,(123269/1000000)⟩, ⟨areaIndex (2,3,5),true,(130539/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 55,[33, 145, 12, 154, 106],⟨areaIndex (2,4,9),true,(64553/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[173, 16, 30, 112, 111, 110, 109],⟨areaIndex (0,2,9),true,(295799/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[9, 29, 113, 112, 111, 110],⟨areaIndex (0,3,9),true,(225081/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[31, 168, 17, 114, 113, 112, 111],⟨areaIndex (0,5,9),true,(477511/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[15, 7, 27, 115, 114, 113, 112],⟨areaIndex (2,5,9),true,(339179/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[7, 26, 116, 115, 114, 113],⟨areaIndex (3,5,9),true,(48817/200000)⟩⟩,
    ⟨.polynomial 56,[22, 166, 157],⟨areaIndex (0,2,5),true,(18159/62500)⟩⟩, ⟨.polynomial 0,[5, 164, 156],⟨areaIndex (0,2,8),true,(481799/1000000)⟩⟩,
    ⟨.polynomial 45,[17, 168, 152],⟨areaIndex (0,3,5),true,(58987/200000)⟩⟩, ⟨.polynomial 1,[6, 166, 148],⟨areaIndex (0,3,8),true,(411081/1000000)⟩⟩,
    ⟨.polynomial 2,[134, 14, 15],⟨areaIndex (0,5,6),false,(63667/125000)⟩⟩, ⟨.polynomial 3,[135, 24, 171],⟨areaIndex (4,5,7),false,(512893/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(512893/1000000)⟩, ⟨areaIndex (0,5,6),false,(63667/125000)⟩, ⟨areaIndex (0,3,8),true,(411081/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(58987/200000)⟩, ⟨areaIndex (0,2,8),true,(481799/1000000)⟩, ⟨areaIndex (0,2,5),true,(18159/62500)⟩,
    ⟨areaIndex (3,5,9),true,(48817/200000)⟩, ⟨areaIndex (2,5,9),true,(339179/1000000)⟩, ⟨areaIndex (0,5,9),true,(477511/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(225081/1000000)⟩, ⟨areaIndex (0,2,9),true,(295799/1000000)⟩, ⟨areaIndex (2,4,9),true,(64553/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 32,[11, 161, 13],⟨areaIndex (2,4,8),true,(324507/1000000)⟩⟩, ⟨.polynomial 33,[8, 162, 13],⟨areaIndex (2,5,8),true,(1219/2000)⟩⟩,
    ⟨.polynomial 46,[159, 153, 15],⟨areaIndex (3,4,8),true,(288401/1000000)⟩⟩, ⟨.polynomial 34,[9, 154, 15],⟨areaIndex (3,5,8),true,(257203/500000)⟩⟩,
    ⟨.polynomial 47,[31, 176, 9, 29, 140],⟨areaIndex (0,2,7),true,(7327/62500)⟩⟩, ⟨.polynomial 6,[10, 23, 9, 182, 139],⟨areaIndex (0,2,4),true,(65411/125000)⟩⟩,
    ⟨.polynomial 6,[11, 24, 10, 183, 146],⟨areaIndex (0,5,8),true,(158593/250000)⟩⟩, ⟨.polynomial 8,[184, 177, 23, 179, 8],⟨areaIndex (0,4,7),true,(154511/1000000)⟩⟩,
    ⟨.polynomial 48,[185, 177, 26, 16, 142],⟨areaIndex (0,4,9),true,(267463/1000000)⟩⟩, ⟨.polynomial 57,[193, 20, 3, 175, 128],⟨areaIndex (2,3,4),true,(75213/500000)⟩⟩,
    ⟨.polynomial 49,[194, 17, 15, 176, 129],⟨areaIndex (2,3,5),true,(72599/500000)⟩⟩, ⟨.polynomial 51,[5, 170, 187, 1, 144],⟨areaIndex (0,3,4),true,(47211/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(47211/100000)⟩, ⟨areaIndex (2,3,5),true,(72599/500000)⟩, ⟨areaIndex (2,3,4),true,(75213/500000)⟩,
    ⟨areaIndex (0,4,9),true,(267463/1000000)⟩, ⟨areaIndex (0,4,7),true,(154511/1000000)⟩, ⟨areaIndex (0,5,8),true,(158593/250000)⟩,
    ⟨areaIndex (0,2,4),true,(65411/125000)⟩, ⟨areaIndex (0,2,7),true,(7327/62500)⟩, ⟨areaIndex (3,5,8),true,(257203/500000)⟩,
    ⟨areaIndex (3,4,8),true,(288401/1000000)⟩, ⟨areaIndex (2,5,8),true,(1219/2000)⟩, ⟨areaIndex (2,4,8),true,(324507/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 41,[6, 97, 188, 11, 145],⟨areaIndex (0,4,8),true,(172309/500000)⟩⟩, ⟨.polynomial 42,[190, 159, 29, 163, 148],⟨areaIndex (4,5,6),true,(96153/1000000)⟩⟩,
    ⟨.polynomial 19,[191, 158, 6, 0, 14],⟨areaIndex (0,4,6),true,(30961/200000)⟩⟩, ⟨.polynomial 52,[20, 162, 192, 13, 149],⟨areaIndex (2,4,5),true,(21993/40000)⟩⟩,
    ⟨.polynomial 53,[19, 163, 193, 12, 150],⟨areaIndex (3,4,5),true,(469691/1000000)⟩⟩, ⟨.polynomial 58,[10, 178, 186, 15, 156],⟨areaIndex (5,8,9),true,(3067/15625)⟩⟩,
    ⟨.polynomial 44,[5, 169, 187, 15, 155],⟨areaIndex (4,8,9),true,(53379/500000)⟩⟩, ⟨.polynomial 55,[29, 176, 10, 185, 137],⟨areaIndex (2,4,9),true,(143343/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[204, 14, 24, 143, 142, 141, 140],⟨areaIndex (0,2,9),true,(316387/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[9, 23, 144, 143, 142, 141],⟨areaIndex (0,3,9),true,(24087/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[25, 199, 15, 145, 144, 143, 142],⟨areaIndex (0,5,9),true,(62043/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[12, 7, 21, 146, 145, 144, 143],⟨areaIndex (2,5,9),true,(191089/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(191089/500000)⟩, ⟨areaIndex (0,5,9),true,(62043/125000)⟩, ⟨areaIndex (0,3,9),true,(24087/100000)⟩,
    ⟨areaIndex (0,2,9),true,(316387/1000000)⟩, ⟨areaIndex (2,4,9),true,(143343/1000000)⟩, ⟨areaIndex (4,8,9),true,(53379/500000)⟩,
    ⟨areaIndex (5,8,9),true,(3067/15625)⟩, ⟨areaIndex (3,4,5),true,(469691/1000000)⟩, ⟨areaIndex (2,4,5),true,(21993/40000)⟩,
    ⟨areaIndex (0,4,6),true,(30961/200000)⟩, ⟨areaIndex (4,5,6),true,(96153/1000000)⟩, ⟨areaIndex (0,4,8),true,(172309/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[7, 20, 147, 146, 145, 144],⟨areaIndex (3,5,9),true,(26839/100000)⟩⟩, ⟨.polynomial 56,[20, 197, 188],⟨areaIndex (0,2,5),true,(4738/15625)⟩⟩,
    ⟨.polynomial 0,[5, 195, 187],⟨areaIndex (0,2,8),true,(502387/1000000)⟩⟩, ⟨.polynomial 1,[5, 196, 178],⟨areaIndex (0,3,8),true,(42687/100000)⟩⟩,
    ⟨.polynomial 2,[164, 13, 14],⟨areaIndex (0,5,6),false,(506039/1000000)⟩⟩, ⟨.polynomial 3,[165, 21, 201],⟨areaIndex (4,5,7),false,(254743/500000)⟩⟩,
    ⟨.polynomial 32,[10, 191, 11],⟨areaIndex (2,4,8),true,(343101/1000000)⟩⟩, ⟨.polynomial 33,[7, 192, 13],⟨areaIndex (2,5,8),true,(335733/500000)⟩⟩,
    ⟨.polynomial 34,[7, 183, 14],⟨areaIndex (3,5,8),true,(278839/500000)⟩⟩, ⟨.polynomial 59,[217, 26, 7, 5, 172],⟨areaIndex (0,3,5),true,(319743/1000000)⟩⟩,
    ⟨.polynomial 47,[28, 206, 8, 26, 170],⟨areaIndex (0,2,7),true,(6309/50000)⟩⟩, ⟨.polynomial 6,[9, 22, 8, 212, 169],⟨areaIndex (0,2,4),true,(8651/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(8651/15625)⟩, ⟨areaIndex (0,2,7),true,(6309/50000)⟩, ⟨areaIndex (0,3,5),true,(319743/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(278839/500000)⟩, ⟨areaIndex (2,5,8),true,(335733/500000)⟩, ⟨areaIndex (2,4,8),true,(343101/1000000)⟩,
    ⟨areaIndex (4,5,7),false,(254743/500000)⟩, ⟨areaIndex (0,5,6),false,(506039/1000000)⟩, ⟨areaIndex (0,3,8),true,(42687/100000)⟩,
    ⟨areaIndex (0,2,8),true,(502387/1000000)⟩, ⟨areaIndex (0,2,5),true,(4738/15625)⟩, ⟨areaIndex (3,5,9),true,(26839/100000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 6,[10, 23, 9, 213, 176],⟨areaIndex (0,5,8),true,(167799/250000)⟩⟩, ⟨.polynomial 8,[214, 207, 22, 209, 8],⟨areaIndex (0,4,7),true,(155993/1000000)⟩⟩,
    ⟨.polynomial 48,[215, 207, 25, 15, 172],⟨areaIndex (0,4,9),true,(71961/250000)⟩⟩, ⟨.polynomial 49,[223, 15, 13, 205, 158],⟨areaIndex (2,3,5),true,(79019/500000)⟩⟩,
    ⟨.polynomial 41,[4, 125, 216, 9, 173],⟨areaIndex (0,4,8),true,(91113/250000)⟩⟩, ⟨.polynomial 42,[218, 187, 26, 191, 176],⟨areaIndex (4,5,6),true,(96447/1000000)⟩⟩,
    ⟨.polynomial 19,[219, 186, 4, 0, 12],⟨areaIndex (0,4,6),true,(15621/100000)⟩⟩, ⟨.polynomial 52,[17, 190, 220, 11, 177],⟨areaIndex (2,4,5),true,(60381/100000)⟩⟩,
    ⟨.polynomial 53,[10, 191, 221, 11, 178],⟨areaIndex (3,4,5),true,(254601/500000)⟩⟩, ⟨.polynomial 25,[4, 206, 214, 14, 184],⟨areaIndex (4,8,9),true,(55827/500000)⟩⟩,
    ⟨.polynomial 58,[9, 207, 215, 14, 185],⟨areaIndex (5,8,9),true,(211877/1000000)⟩⟩, ⟨.polynomial 55,[26, 204, 8, 213, 165],⟨areaIndex (2,4,9),true,(153769/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(153769/1000000)⟩, ⟨areaIndex (5,8,9),true,(211877/1000000)⟩, ⟨areaIndex (4,8,9),true,(55827/500000)⟩,
    ⟨areaIndex (3,4,5),true,(254601/500000)⟩, ⟨areaIndex (2,4,5),true,(60381/100000)⟩, ⟨areaIndex (0,4,6),true,(15621/100000)⟩,
    ⟨areaIndex (4,5,6),true,(96447/1000000)⟩, ⟨areaIndex (0,4,8),true,(91113/250000)⟩, ⟨areaIndex (2,3,5),true,(79019/500000)⟩,
    ⟨areaIndex (0,4,9),true,(71961/250000)⟩, ⟨areaIndex (0,4,7),true,(155993/1000000)⟩, ⟨areaIndex (0,5,8),true,(167799/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[232, 12, 21, 171, 170, 169, 168],⟨areaIndex (0,2,9),true,(165143/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[15, 226, 12, 172, 171, 170, 169],⟨areaIndex (0,5,9),true,(517663/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[10, 6, 18, 173, 172, 171, 170],⟨areaIndex (2,5,9),true,(209819/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[6, 18, 174, 173, 172, 171],⟨areaIndex (3,5,9),true,(290967/1000000)⟩⟩,
    ⟨.polynomial 56,[17, 224, 215],⟨areaIndex (0,2,5),true,(15609/50000)⟩⟩, ⟨.polynomial 0,[4, 222, 214],⟨areaIndex (0,2,8),true,(258143/500000)⟩⟩,
    ⟨.polynomial 2,[190, 11, 12],⟨areaIndex (0,5,6),false,(25217/50000)⟩⟩, ⟨.polynomial 3,[191, 17, 227],⟨areaIndex (4,5,7),false,(127001/250000)⟩⟩,
    ⟨.polynomial 32,[8, 217, 10],⟨areaIndex (2,4,8),true,(358423/1000000)⟩⟩, ⟨.polynomial 33,[6, 218, 10],⟨areaIndex (2,5,8),true,(144903/200000)⟩⟩,
    ⟨.polynomial 34,[6, 209, 11],⟨areaIndex (3,5,8),true,(148961/250000)⟩⟩, ⟨.polynomial 47,[23, 231, 6, 21, 195],⟨areaIndex (0,2,7),true,(2647/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2647/20000)⟩, ⟨areaIndex (3,5,8),true,(148961/250000)⟩, ⟨areaIndex (2,5,8),true,(144903/200000)⟩,
    ⟨areaIndex (2,4,8),true,(358423/1000000)⟩, ⟨areaIndex (4,5,7),false,(127001/250000)⟩, ⟨areaIndex (0,5,6),false,(25217/50000)⟩,
    ⟨areaIndex (0,2,8),true,(258143/500000)⟩, ⟨areaIndex (0,2,5),true,(15609/50000)⟩, ⟨areaIndex (3,5,9),true,(290967/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(209819/500000)⟩, ⟨areaIndex (0,5,9),true,(517663/1000000)⟩, ⟨areaIndex (0,2,9),true,(165143/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 6,[7, 19, 6, 237, 194],⟨areaIndex (0,2,4),true,(288391/500000)⟩⟩, ⟨.polynomial 6,[8, 20, 7, 238, 201],⟨areaIndex (0,5,8),true,(349611/500000)⟩⟩,
    ⟨.polynomial 8,[239, 232, 19, 234, 7],⟨areaIndex (0,4,7),true,(78389/500000)⟩⟩, ⟨.polynomial 48,[240, 232, 22, 13, 197],⟨areaIndex (0,4,9),true,(61873/200000)⟩⟩,
    ⟨.polynomial 49,[248, 13, 11, 230, 183],⟨areaIndex (2,3,5),true,(168739/1000000)⟩⟩, ⟨.polynomial 41,[4, 150, 241, 8, 198],⟨areaIndex (0,4,8),true,(380367/1000000)⟩⟩,
    ⟨.polynomial 42,[243, 212, 23, 216, 201],⟨areaIndex (4,5,6),true,(96607/1000000)⟩⟩, ⟨.polynomial 19,[244, 211, 4, 0, 11],⟨areaIndex (0,4,6),true,(2451/15625)⟩⟩,
    ⟨.polynomial 60,[15, 9, 6, 3, 200],⟨areaIndex (0,3,5),true,(10599/31250)⟩⟩, ⟨.polynomial 52,[16, 216, 246, 11, 203],⟨areaIndex (2,4,5),true,(40613/62500)⟩⟩,
    ⟨.polynomial 53,[1, 217, 247, 11, 204],⟨areaIndex (3,4,5),true,(543771/1000000)⟩⟩, ⟨.polynomial 25,[5, 232, 240, 14, 210],⟨areaIndex (4,8,9),true,(14573/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(14573/125000)⟩, ⟨areaIndex (3,4,5),true,(543771/1000000)⟩, ⟨areaIndex (2,4,5),true,(40613/62500)⟩,
    ⟨areaIndex (0,3,5),true,(10599/31250)⟩, ⟨areaIndex (0,4,6),true,(2451/15625)⟩, ⟨areaIndex (4,5,6),true,(96607/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(380367/1000000)⟩, ⟨areaIndex (2,3,5),true,(168739/1000000)⟩, ⟨areaIndex (0,4,9),true,(61873/200000)⟩,
    ⟨areaIndex (0,4,7),true,(78389/500000)⟩, ⟨areaIndex (0,5,8),true,(349611/500000)⟩, ⟨areaIndex (0,2,4),true,(288391/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 58,[10, 233, 241, 14, 211],⟨areaIndex (5,8,9),true,(224671/1000000)⟩⟩, ⟨.polynomial 55,[24, 230, 9, 239, 191],⟨areaIndex (2,4,9),true,(162783/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[258, 13, 20, 197, 196, 195, 194],⟨areaIndex (0,2,9),true,(170191/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[6, 252, 13, 198, 197, 196, 195],⟨areaIndex (0,5,9),true,(66767/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[11, 6, 18, 199, 198, 197, 196],⟨areaIndex (2,5,9),true,(225757/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[6, 18, 200, 199, 198, 197],⟨areaIndex (3,5,9),true,(77701/250000)⟩⟩,
    ⟨.polynomial 56,[18, 250, 241],⟨areaIndex (0,2,5),true,(6367/20000)⟩⟩, ⟨.polynomial 0,[4, 248, 240],⟨areaIndex (0,2,8),true,(263191/500000)⟩⟩,
    ⟨.polynomial 2,[216, 12, 13],⟨areaIndex (0,5,6),false,(251763/500000)⟩⟩, ⟨.polynomial 3,[217, 18, 253],⟨areaIndex (4,5,7),false,(507219/1000000)⟩⟩,
    ⟨.polynomial 32,[8, 243, 10],⟨areaIndex (2,4,8),true,(372367/1000000)⟩⟩, ⟨.polynomial 33,[6, 244, 10],⟨areaIndex (2,5,8),true,(153837/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(153837/200000)⟩, ⟨areaIndex (2,4,8),true,(372367/1000000)⟩, ⟨areaIndex (4,5,7),false,(507219/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(251763/500000)⟩, ⟨areaIndex (0,2,8),true,(263191/500000)⟩, ⟨areaIndex (0,2,5),true,(6367/20000)⟩,
    ⟨areaIndex (3,5,9),true,(77701/250000)⟩, ⟨areaIndex (2,5,9),true,(225757/500000)⟩, ⟨areaIndex (0,5,9),true,(66767/125000)⟩,
    ⟨areaIndex (0,2,9),true,(170191/500000)⟩, ⟨areaIndex (2,4,9),true,(162783/1000000)⟩, ⟨areaIndex (5,8,9),true,(224671/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 34,[6, 235, 11],⟨areaIndex (3,5,8),true,(25139/40000)⟩⟩, ⟨.polynomial 47,[24, 257, 6, 22, 221],⟨areaIndex (0,2,7),true,(136791/1000000)⟩⟩,
    ⟨.polynomial 6,[7, 20, 6, 263, 220],⟨areaIndex (0,2,4),true,(594281/1000000)⟩⟩, ⟨.polynomial 6,[8, 21, 7, 264, 227],⟨areaIndex (0,5,8),true,(144087/200000)⟩⟩,
    ⟨.polynomial 61,[2, 22, 8, 25, 228],⟨areaIndex (0,7,8),true,(199299/1000000)⟩⟩, ⟨.polynomial 62,[10, 0, 9, 261, 223],⟨areaIndex (0,2,7),true,(13733/100000)⟩⟩,
    ⟨.polynomial 8,[267, 260, 22, 262, 9],⟨areaIndex (0,4,7),true,(4911/31250)⟩⟩, ⟨.polynomial 48,[268, 260, 25, 15, 225],⟨areaIndex (0,4,9),true,(327087/1000000)⟩⟩,
    ⟨.polynomial 49,[276, 15, 13, 258, 211],⟨areaIndex (2,3,5),true,(22189/125000)⟩⟩, ⟨.polynomial 41,[6, 178, 269, 10, 226],⟨areaIndex (0,4,8),true,(197029/500000)⟩⟩,
    ⟨.polynomial 42,[271, 240, 26, 244, 229],⟨areaIndex (4,5,6),true,(96681/1000000)⟩⟩, ⟨.polynomial 19,[272, 239, 4, 0, 13],⟨areaIndex (0,4,6),true,(157201/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(157201/1000000)⟩, ⟨areaIndex (4,5,6),true,(96681/1000000)⟩, ⟨areaIndex (0,4,8),true,(197029/500000)⟩,
    ⟨areaIndex (2,3,5),true,(22189/125000)⟩, ⟨areaIndex (0,4,9),true,(327087/1000000)⟩, ⟨areaIndex (0,4,7),true,(4911/31250)⟩,
    ⟨areaIndex (0,2,7),true,(13733/100000)⟩, ⟨areaIndex (0,7,8),true,(199299/1000000)⟩, ⟨areaIndex (0,5,8),true,(144087/200000)⟩,
    ⟨areaIndex (0,2,4),true,(594281/1000000)⟩, ⟨areaIndex (0,2,7),true,(136791/1000000)⟩, ⟨areaIndex (3,5,8),true,(25139/40000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 60,[17, 11, 8, 3, 228],⟨areaIndex (0,3,5),true,(73181/200000)⟩⟩, ⟨.polynomial 52,[18, 244, 274, 13, 231],⟨areaIndex (2,4,5),true,(344193/500000)⟩⟩,
    ⟨.polynomial 53,[1, 245, 275, 13, 232],⟨areaIndex (3,4,5),true,(287239/500000)⟩⟩, ⟨.polynomial 25,[5, 260, 268, 16, 238],⟨areaIndex (4,8,9),true,(24189/200000)⟩⟩,
    ⟨.polynomial 58,[12, 261, 269, 16, 239],⟨areaIndex (5,8,9),true,(58767/250000)⟩⟩, ⟨.polynomial 55,[26, 258, 9, 267, 219],⟨areaIndex (2,4,9),true,(84931/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[286, 15, 22, 225, 224, 223, 222],⟨areaIndex (0,2,9),true,(86977/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[10, 5, 19, 226, 225, 224, 223],⟨areaIndex (2,5,9),true,(239103/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[5, 19, 227, 226, 225, 224],⟨areaIndex (3,5,9),true,(164039/500000)⟩⟩, ⟨.polynomial 56,[15, 277, 268],⟨areaIndex (0,2,5),true,(32333/100000)⟩⟩,
    ⟨.polynomial 0,[3, 275, 267],⟨areaIndex (0,2,8),true,(133477/250000)⟩⟩, ⟨.polynomial 2,[243, 11, 12],⟨areaIndex (0,5,6),false,(100623/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(100623/200000)⟩, ⟨areaIndex (0,2,8),true,(133477/250000)⟩, ⟨areaIndex (0,2,5),true,(32333/100000)⟩,
    ⟨areaIndex (3,5,9),true,(164039/500000)⟩, ⟨areaIndex (2,5,9),true,(239103/500000)⟩, ⟨areaIndex (0,2,9),true,(86977/250000)⟩,
    ⟨areaIndex (2,4,9),true,(84931/500000)⟩, ⟨areaIndex (5,8,9),true,(58767/250000)⟩, ⟨areaIndex (4,8,9),true,(24189/200000)⟩,
    ⟨areaIndex (3,4,5),true,(287239/500000)⟩, ⟨areaIndex (2,4,5),true,(344193/500000)⟩, ⟨areaIndex (0,3,5),true,(73181/200000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 32,[6, 269, 8],⟨areaIndex (2,4,8),true,(383807/1000000)⟩⟩, ⟨.polynomial 33,[5, 270, 8],⟨areaIndex (2,5,8),true,(403137/500000)⟩⟩,
    ⟨.polynomial 33,[242, 271, 9],⟨areaIndex (2,5,9),false,(71029/125000)⟩⟩, ⟨.polynomial 34,[6, 262, 10],⟨areaIndex (3,5,8),true,(328073/500000)⟩⟩,
    ⟨.polynomial 47,[25, 284, 6, 21, 248],⟨areaIndex (0,2,7),true,(35033/250000)⟩⟩, ⟨.polynomial 6,[7, 19, 6, 290, 247],⟨areaIndex (0,2,4),true,(121677/200000)⟩⟩,
    ⟨.polynomial 6,[8, 20, 7, 291, 254],⟨areaIndex (0,5,8),true,(737533/1000000)⟩⟩, ⟨.polynomial 61,[2, 21, 8, 24, 255],⟨areaIndex (0,7,8),true,(103033/500000)⟩⟩,
    ⟨.polynomial 62,[10, 0, 9, 288, 250],⟨areaIndex (0,2,7),true,(142071/1000000)⟩⟩, ⟨.polynomial 8,[294, 287, 21, 289, 9],⟨areaIndex (0,4,7),true,(157343/1000000)⟩⟩,
    ⟨.polynomial 49,[302, 14, 12, 284, 237],⟨areaIndex (2,3,5),true,(92407/500000)⟩⟩, ⟨.polynomial 13,[20, 270, 276, 7, 248],⟨areaIndex (3,5,9),true,(41953/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(41953/125000)⟩, ⟨areaIndex (2,3,5),true,(92407/500000)⟩, ⟨areaIndex (0,4,7),true,(157343/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(142071/1000000)⟩, ⟨areaIndex (0,7,8),true,(103033/500000)⟩, ⟨areaIndex (0,5,8),true,(737533/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(121677/200000)⟩, ⟨areaIndex (0,2,7),true,(35033/250000)⟩, ⟨areaIndex (3,5,8),true,(328073/500000)⟩,
    ⟨areaIndex (2,5,9),false,(71029/125000)⟩, ⟨areaIndex (2,5,8),true,(403137/500000)⟩, ⟨areaIndex (2,4,8),true,(383807/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 41,[6, 205, 296, 11, 253],⟨areaIndex (0,4,8),true,(202617/500000)⟩⟩, ⟨.polynomial 60,[15, 9, 6, 2, 253],⟨areaIndex (0,3,5),true,(388773/1000000)⟩⟩,
    ⟨.polynomial 52,[16, 269, 299, 12, 256],⟨areaIndex (2,4,5),true,(720401/1000000)⟩⟩, ⟨.polynomial 53,[1, 270, 300, 11, 257],⟨areaIndex (3,4,5),true,(600539/1000000)⟩⟩,
    ⟨.polynomial 58,[9, 285, 293, 14, 263],⟨areaIndex (5,8,9),true,(243619/1000000)⟩⟩, ⟨.polynomial 63,[291, 0, 286, 5, 14],⟨areaIndex (3,8,9),true,(47401/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[310, 12, 19, 249, 248, 247, 246],⟨areaIndex (0,2,9),true,(353807/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[8, 4, 17, 250, 249, 248, 247],⟨areaIndex (2,5,9),true,(125093/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[4, 16, 251, 250, 249, 248],⟨areaIndex (3,5,9),true,(85683/250000)⟩⟩, ⟨.polynomial 56,[12, 301, 292],⟨areaIndex (0,2,5),true,(328071/1000000)⟩⟩,
    ⟨.polynomial 0,[3, 299, 291],⟨areaIndex (0,2,8),true,(539807/1000000)⟩⟩, ⟨.polynomial 33,[3, 292, 6],⟨areaIndex (2,5,8),true,(836991/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(836991/1000000)⟩, ⟨areaIndex (0,2,8),true,(539807/1000000)⟩, ⟨areaIndex (0,2,5),true,(328071/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(85683/250000)⟩, ⟨areaIndex (2,5,9),true,(125093/250000)⟩, ⟨areaIndex (0,2,9),true,(353807/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(47401/500000)⟩, ⟨areaIndex (5,8,9),true,(243619/1000000)⟩, ⟨areaIndex (3,4,5),true,(600539/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(720401/1000000)⟩, ⟨areaIndex (0,3,5),true,(388773/1000000)⟩, ⟨areaIndex (0,4,8),true,(202617/500000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 33,[264, 293, 7],⟨areaIndex (2,5,9),false,(559681/1000000)⟩⟩, ⟨.polynomial 34,[4, 7, 8],⟨areaIndex (3,5,8),true,(681153/1000000)⟩⟩,
    ⟨.polynomial 47,[20, 306, 4, 16, 270],⟨areaIndex (0,2,7),true,(35733/250000)⟩⟩, ⟨.polynomial 6,[5, 14, 4, 312, 269],⟨areaIndex (0,2,4),true,(12403/20000)⟩⟩,
    ⟨.polynomial 6,[6, 15, 5, 313, 276],⟨areaIndex (0,5,8),true,(150359/200000)⟩⟩, ⟨.polynomial 61,[2, 16, 6, 19, 277],⟨areaIndex (0,7,8),true,(26449/125000)⟩⟩,
    ⟨.polynomial 62,[8, 0, 7, 310, 272],⟨areaIndex (0,2,7),true,(2923/20000)⟩⟩, ⟨.polynomial 49,[323, 11, 9, 305, 258],⟨areaIndex (2,3,5),true,(95509/500000)⟩⟩,
    ⟨.polynomial 13,[16, 14, 297, 6, 269],⟨areaIndex (3,5,9),true,(14109/40000)⟩⟩, ⟨.polynomial 60,[11, 7, 4, 1, 273],⟨areaIndex (0,3,5),true,(204771/500000)⟩⟩,
    ⟨.polynomial 52,[12, 289, 319, 10, 276],⟨areaIndex (2,4,5),true,(149397/200000)⟩⟩, ⟨.polynomial 53,[1, 290, 320, 9, 277],⟨areaIndex (3,4,5),true,(624103/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(624103/1000000)⟩, ⟨areaIndex (2,4,5),true,(149397/200000)⟩, ⟨areaIndex (0,3,5),true,(204771/500000)⟩,
    ⟨areaIndex (3,5,9),true,(14109/40000)⟩, ⟨areaIndex (2,3,5),true,(95509/500000)⟩, ⟨areaIndex (0,2,7),true,(2923/20000)⟩,
    ⟨areaIndex (0,7,8),true,(26449/125000)⟩, ⟨areaIndex (0,5,8),true,(150359/200000)⟩, ⟨areaIndex (0,2,4),true,(12403/20000)⟩,
    ⟨areaIndex (0,2,7),true,(35733/250000)⟩, ⟨areaIndex (3,5,8),true,(681153/1000000)⟩, ⟨areaIndex (2,5,9),false,(559681/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 58,[7, 305, 313, 12, 283],⟨areaIndex (5,8,9),true,(250717/1000000)⟩⟩, ⟨.polynomial 63,[311, 0, 306, 4, 12],⟨areaIndex (3,8,9),true,(100271/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[330, 10, 15, 269, 268, 267, 266],⟨areaIndex (0,2,9),true,(11207/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[5, 324, 10, 270, 269, 268, 267],⟨areaIndex (0,5,9),true,(580463/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[8, 5, 16, 271, 270, 269, 268],⟨areaIndex (2,5,9),true,(518819/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[5, 15, 272, 271, 270, 269],⟨areaIndex (3,5,9),true,(177989/500000)⟩⟩,
    ⟨.polynomial 56,[11, 322, 313],⟨areaIndex (0,2,5),true,(6643/20000)⟩⟩, ⟨.polynomial 1,[288, 320, 5],⟨areaIndex (0,3,9),false,(358169/1000000)⟩⟩,
    ⟨.polynomial 33,[3, 313, 7],⟨areaIndex (2,5,8),true,(107817/125000)⟩⟩, ⟨.polynomial 33,[285, 314, 8],⟨areaIndex (2,5,9),false,(552583/1000000)⟩⟩,
    ⟨.polynomial 34,[4, 8, 9],⟨areaIndex (3,5,8),true,(353483/500000)⟩⟩, ⟨.polynomial 10,[339, 5, 13, 321, 3],⟨areaIndex (2,3,5),true,(19877/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(19877/100000)⟩, ⟨areaIndex (3,5,8),true,(353483/500000)⟩, ⟨areaIndex (2,5,9),false,(552583/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(107817/125000)⟩, ⟨areaIndex (0,3,9),false,(358169/1000000)⟩, ⟨areaIndex (0,2,5),true,(6643/20000)⟩,
    ⟨areaIndex (3,5,9),true,(177989/500000)⟩, ⟨areaIndex (2,5,9),true,(518819/1000000)⟩, ⟨areaIndex (0,5,9),true,(580463/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(11207/31250)⟩, ⟨areaIndex (3,8,9),true,(100271/1000000)⟩, ⟨areaIndex (5,8,9),true,(250717/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 13,[12, 10, 313, 1, 285],⟨areaIndex (3,5,9),true,(188163/500000)⟩⟩, ⟨.polynomial 52,[6, 304, 334, 4, 291],⟨areaIndex (2,4,5),true,(769109/1000000)⟩⟩,
    ⟨.polynomial 64,[11, 1, 10, 324, 6],⟨areaIndex (2,5,9),true,(527523/1000000)⟩⟩, ⟨.polynomial 64,[7, 5, 11, 325, 2],⟨areaIndex (0,2,9),false,(15299/40000)⟩⟩,
    ⟨.polynomial 65,[12, 321, 329, 1, 0],⟨areaIndex (5,8,9),true,(26941/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[5, 3, 8, 284, 283, 282, 281],⟨areaIndex (2,5,9),true,(33459/62500)⟩⟩,
    ⟨.polynomial 33,[0, 323, 1],⟨areaIndex (2,5,8),true,(448877/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(448877/500000)⟩, ⟨areaIndex (2,5,9),true,(33459/62500)⟩, ⟨areaIndex (5,8,9),true,(26941/100000)⟩,
    ⟨areaIndex (0,2,9),false,(15299/40000)⟩, ⟨areaIndex (2,5,9),true,(527523/1000000)⟩, ⟨areaIndex (2,4,5),true,(769109/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(188163/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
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
  have hb8 := replay_sound hs hx hrel hb7 areaSteps8_checked
  have hb9 := replay_sound hs hx hrel hb8 areaSteps9_checked
  have hb10 := replay_sound hs hx hrel hb9 areaSteps10_checked
  have hb11 := replay_sound hs hx hrel hb10 areaSteps11_checked
  have hb12 := replay_sound hs hx hrel hb11 areaSteps12_checked
  have hb13 := replay_sound hs hx hrel hb12 areaSteps13_checked
  have hb14 := replay_sound hs hx hrel hb13 areaSteps14_checked
  have hb15 := replay_sound hs hx hrel hb14 areaSteps15_checked
  have hb16 := replay_sound hs hx hrel hb15 areaSteps16_checked
  have hb17 := replay_sound hs hx hrel hb16 areaSteps17_checked
  have hb18 := replay_sound hs hx hrel hb17 areaSteps18_checked
  have hb19 := replay_sound hs hx hrel hb18 areaSteps19_checked
  have hb20 := replay_sound hs hx hrel hb19 areaSteps20_checked
  have hb21 := replay_sound hs hx hrel hb20 areaSteps21_checked
  have hb22 := replay_sound hs hx hrel hb21 areaSteps22_checked
  have hb23 := replay_sound hs hx hrel hb22 areaSteps23_checked
  exact false_of_endpoints (l := 0) (u := 295)
    (index := areaIndex (2,5,8)) (low := (448877/500000)) (high := (8963/10000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmpmmpmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
