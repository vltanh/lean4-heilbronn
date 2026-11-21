module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmmp

/-! Scalar-area row `rmmpmpmmmp` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,7,8),false,(13812825666721/21480739000000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩,
    ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,7,8) true ((13812825666721/21480739000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC025 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,4,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,5,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,5⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,2,4,5,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,0,5,1,7⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨4,0,5,6,7⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨5,0,3,4,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨5,0,4,6,7⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨1,0,4,6,7⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.quad (2,8,4,5) [6, 7, 9] true)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (3,8,4,5) [6, 7, 9] true)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (4,7,9,8) [6] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def terms33 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply signed_clause hs terms33 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms34 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply signed_clause hs terms34 _ (by decide +kernel)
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
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel35 : Relation := (.fan (0,2,8) 9)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (2,4,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (2,5,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (2,6,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (3,4,5) 7)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (3,6,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,7,8) 9)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨3,0,5,7,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.fan (0,4,7) 6)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.fan (3,4,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (4,7,8) 6)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨4,3,6,7,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨7,3,4,6,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.fan (3,5,6) 7)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨3,2,5,6,9⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨7,0,4,6,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.fan (0,5,6) 7)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.fan (3,4,7) 6)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨4,0,2,7,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨4,0,6,7,9⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨5,3,4,8,9⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨7,3,4,5,1⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨7,3,4,1,6⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def terms77 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply signed_clause hs terms77 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel78 : Relation := (.fan (2,4,5) 7)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.fan (2,4,7) 6)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.fan (3,1,6) 7)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.fan (4,7,9) 6)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨3,0,5,6,8⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨4,2,6,7,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨6,0,3,4,7⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨6,3,4,1,7⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨7,2,4,5,1⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨7,2,4,1,6⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨9,2,3,5,8⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.fan (2,7,8) 9)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.fan (3,4,1) 6)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.fan (3,4,1) 7)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.plucker ⟨3,0,2,7,8⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨1,3,4,6,7⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨6,2,4,7,8⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨7,2,3,4,5⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.fan (2,4,1) 7)

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨4,0,2,6,7⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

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
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause33_holds p hs,
    clause34_holds p hs,
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    clause77_holds p hs,
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[18, 54, 41],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[18, 60, 40],⟨areaIndex (0,5,6),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[19, 57, 40],⟨areaIndex (0,4,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 3,[19, 62, 39],⟨areaIndex (0,1,6),false,(316233/500000)⟩⟩,
    ⟨.polynomial 4,[11, 45, 32],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 5,[72, 66, 71, 68, 27],⟨areaIndex (0,3,5),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 6,[73, 66, 71, 69, 25],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 7,[0, 63, 72, 68, 23],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 8,[0, 65, 72, 69, 23],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩, ⟨.polynomial 8,[1, 66, 73, 70, 31],⟨areaIndex (0,5,8),true,(11997/40000)⟩⟩,
    ⟨.polynomial 9,[70, 65, 68, 66, 27],⟨areaIndex (0,1,7),true,(7471/62500)⟩⟩, ⟨.polynomial 10,[78, 60, 3, 64, 33],⟨areaIndex (2,3,5),true,(108731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(108731/1000000)⟩, ⟨areaIndex (0,1,7),true,(7471/62500)⟩, ⟨areaIndex (0,5,8),true,(11997/40000)⟩,
    ⟨areaIndex (0,2,4),true,(123703/500000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(108407/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (0,1,6),false,(316233/500000)⟩,
    ⟨areaIndex (0,4,7),false,(570997/1000000)⟩, ⟨areaIndex (0,5,6),false,(570997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[6, 56, 74, 57, 19],⟨areaIndex (0,3,4),true,(297641/1000000)⟩⟩, ⟨.polynomial 11,[7, 57, 75, 58, 33],⟨areaIndex (3,5,8),true,(283151/1000000)⟩⟩,
    ⟨.polynomial 12,[2, 57, 64, 59, 9],⟨areaIndex (2,3,4),true,(65931/500000)⟩⟩, ⟨.polynomial 13,[60, 56, 58, 1, 23],⟨areaIndex (3,5,9),true,(53299/200000)⟩⟩,
    ⟨.polynomial 14,[7, 55, 75, 65, 33],⟨areaIndex (2,4,6),true,(23131/200000)⟩⟩, ⟨.polynomial 15,[4, 54, 78, 61, 27],⟨areaIndex (0,4,8),true,(253981/1000000)⟩⟩,
    ⟨.polynomial 16,[79, 53, 76, 58, 34],⟨areaIndex (4,5,7),true,(110559/1000000)⟩⟩, ⟨.polynomial 17,[80, 53, 78, 0, 16],⟨areaIndex (4,5,6),true,(819/6250)⟩⟩,
    ⟨.polynomial 18,[80, 54, 79, 55, 17],⟨areaIndex (4,1,6),true,(128181/1000000)⟩⟩, ⟨.polynomial 19,[6, 52, 69, 64, 29],⟨areaIndex (2,4,9),true,(112053/1000000)⟩⟩,
    ⟨.polynomial 20,[67, 53, 65, 59, 30],⟨areaIndex (4,5,9),true,(53659/250000)⟩⟩, ⟨.polynomial 21,[15, 68, 84, 11, 37],⟨areaIndex (0,3,5),true,(7901/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7901/50000)⟩, ⟨areaIndex (4,5,9),true,(53659/250000)⟩, ⟨areaIndex (2,4,9),true,(112053/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(128181/1000000)⟩, ⟨areaIndex (4,5,6),true,(819/6250)⟩, ⟨areaIndex (4,5,7),true,(110559/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(253981/1000000)⟩, ⟨areaIndex (2,4,6),true,(23131/200000)⟩, ⟨areaIndex (3,5,9),true,(53299/200000)⟩,
    ⟨areaIndex (2,3,4),true,(65931/500000)⟩, ⟨areaIndex (3,5,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(297641/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[0, 5, 85, 66, 34],⟨areaIndex (0,5,7),true,(94121/1000000)⟩⟩, ⟨.polynomial 23,[1, 2, 86, 9, 35],⟨areaIndex (0,5,9),true,(125589/500000)⟩⟩,
    ⟨.polynomial 24,[87, 55, 1, 6, 24],⟨areaIndex (4,5,7),true,(67317/500000)⟩⟩, ⟨.polynomial 25,[87, 54, 16, 6, 23],⟨areaIndex (4,1,7),true,(63137/500000)⟩⟩,
    ⟨.polynomial 26,[10, 74, 82, 76, 32],⟨areaIndex (0,2,8),true,(79947/250000)⟩⟩, ⟨.polynomial 27,[3, 70, 83, 13, 28],⟨areaIndex (5,8,9),true,(131741/1000000)⟩⟩,
    ⟨.polynomial 28,[73, 54, 71, 63, 34],⟨areaIndex (3,6,9),true,(279/2500)⟩⟩, ⟨.polynomial 29,[37],⟨areaIndex (2,5,8),true,(181919/500000)⟩⟩,
    ⟨.polynomial 30,[38],⟨areaIndex (3,5,8),true,(181919/500000)⟩⟩, ⟨.polynomial 30,[40],⟨areaIndex (4,5,8),true,(134913/500000)⟩⟩,
    ⟨.polynomial 31,[42],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 32,[39],⟨areaIndex (4,7,9),true,(147/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩, ⟨areaIndex (4,5,8),true,(134913/500000)⟩,
    ⟨areaIndex (3,5,8),true,(181919/500000)⟩, ⟨areaIndex (2,5,8),true,(181919/500000)⟩, ⟨areaIndex (3,6,9),true,(279/2500)⟩,
    ⟨areaIndex (5,8,9),true,(131741/1000000)⟩, ⟨areaIndex (0,2,8),true,(79947/250000)⟩, ⟨areaIndex (4,1,7),true,(63137/500000)⟩,
    ⟨areaIndex (4,5,7),true,(67317/500000)⟩, ⟨areaIndex (0,5,9),true,(125589/500000)⟩, ⟨areaIndex (0,5,7),true,(94121/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[103, 27, 7, 39, 38, 37, 36],⟨areaIndex (0,2,9),true,(98481/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[13, 98, 27, 40, 39, 38, 37],⟨areaIndex (0,5,9),true,(342897/1000000)⟩⟩,
    ⟨.polynomial 33,[20, 92],⟨areaIndex (0,3,8),true,(89247/250000)⟩⟩, ⟨.polynomial 33,[57, 93],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[28, 89, 8, 43, 42, 41, 40],⟨areaIndex (2,5,9),true,(84481/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[93, 24, 88, 44, 43, 42, 41],⟨areaIndex (2,6,9),true,(29981/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[87, 9, 45, 44, 43, 42],⟨areaIndex (3,5,9),true,(288501/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[50, 9, 46, 45, 44, 43],⟨areaIndex (5,8,9),false,(134149/500000)⟩⟩,
    ⟨.polynomial 34,[8, 67],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 35,[8, 99, 91],⟨areaIndex (0,2,8),true,(191481/500000)⟩⟩,
    ⟨.polynomial 1,[63, 105, 26],⟨areaIndex (0,5,6),false,(532957/1000000)⟩⟩, ⟨.polynomial 2,[64, 22, 20],⟨areaIndex (0,4,7),false,(264121/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(264121/500000)⟩, ⟨areaIndex (0,5,6),false,(532957/1000000)⟩, ⟨areaIndex (0,2,8),true,(191481/500000)⟩,
    ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (5,8,9),false,(134149/500000)⟩, ⟨areaIndex (3,5,9),true,(288501/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(29981/200000)⟩, ⟨areaIndex (2,5,9),true,(84481/250000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(89247/250000)⟩, ⟨areaIndex (0,5,9),true,(342897/1000000)⟩, ⟨areaIndex (0,2,9),true,(98481/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 3,[64, 107, 27],⟨areaIndex (0,1,6),false,(119457/200000)⟩⟩, ⟨.polynomial 36,[27, 95, 80],⟨areaIndex (2,4,8),true,(298053/1000000)⟩⟩,
    ⟨.polynomial 37,[9, 96, 20],⟨areaIndex (2,5,8),true,(112533/200000)⟩⟩, ⟨.polynomial 38,[9, 97, 75],⟨areaIndex (2,6,8),true,(67181/200000)⟩⟩,
    ⟨.polynomial 39,[62, 94, 25],⟨areaIndex (3,4,7),false,(128743/200000)⟩⟩, ⟨.polynomial 39,[63, 18, 95],⟨areaIndex (4,5,7),false,(375349/1000000)⟩⟩,
    ⟨.polynomial 4,[11, 95, 24],⟨areaIndex (3,5,8),true,(256621/500000)⟩⟩, ⟨.polynomial 4,[62, 96, 25],⟨areaIndex (3,5,9),false,(527411/1000000)⟩⟩,
    ⟨.polynomial 40,[25, 97, 80],⟨areaIndex (3,6,8),true,(186/625)⟩⟩, ⟨.polynomial 41,[12, 98, 80],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 7,[49, 114, 123, 119, 74],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩, ⟨.polynomial 8,[0, 41, 13, 120, 74],⟨areaIndex (0,2,4),true,(178959/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(178959/500000)⟩, ⟨areaIndex (0,2,5),true,(106969/1000000)⟩, ⟨areaIndex (3,7,8),true,(2091/5000)⟩,
    ⟨areaIndex (3,6,8),true,(186/625)⟩, ⟨areaIndex (3,5,9),false,(527411/1000000)⟩, ⟨areaIndex (3,5,8),true,(256621/500000)⟩,
    ⟨areaIndex (4,5,7),false,(375349/1000000)⟩, ⟨areaIndex (3,4,7),false,(128743/200000)⟩, ⟨areaIndex (2,6,8),true,(67181/200000)⟩,
    ⟨areaIndex (2,5,8),true,(112533/200000)⟩, ⟨areaIndex (2,4,8),true,(298053/1000000)⟩, ⟨areaIndex (0,1,6),false,(119457/200000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 9,[120, 35, 118, 116, 77],⟨areaIndex (0,1,7),true,(30141/250000)⟩⟩, ⟨.polynomial 10,[128, 110, 2, 46, 83],⟨areaIndex (2,3,5),true,(116489/1000000)⟩⟩,
    ⟨.polynomial 11,[38, 106, 23, 107, 69],⟨areaIndex (0,3,4),true,(388003/1000000)⟩⟩, ⟨.polynomial 42,[39, 5, 24, 105, 70],⟨areaIndex (0,3,7),true,(131999/1000000)⟩⟩,
    ⟨.polynomial 12,[2, 107, 114, 109, 8],⟨areaIndex (2,3,4),true,(35729/250000)⟩⟩, ⟨.polynomial 13,[110, 106, 108, 10, 73],⟨areaIndex (3,5,9),true,(329247/1000000)⟩⟩,
    ⟨.polynomial 14,[6, 46, 125, 115, 83],⟨areaIndex (2,4,6),true,(73609/500000)⟩⟩, ⟨.polynomial 43,[4, 47, 126, 112, 84],⟨areaIndex (3,4,6),true,(6097/40000)⟩⟩,
    ⟨.polynomial 15,[5, 34, 129, 112, 78],⟨areaIndex (0,4,8),true,(68473/200000)⟩⟩, ⟨.polynomial 16,[130, 41, 127, 109, 85],⟨areaIndex (4,5,7),true,(138773/1000000)⟩⟩,
    ⟨.polynomial 17,[131, 104, 129, 0, 22],⟨areaIndex (4,5,6),true,(73307/500000)⟩⟩, ⟨.polynomial 18,[131, 105, 130, 43, 23],⟨areaIndex (4,1,6),true,(144413/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(144413/1000000)⟩, ⟨areaIndex (4,5,6),true,(73307/500000)⟩, ⟨areaIndex (4,5,7),true,(138773/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68473/200000)⟩, ⟨areaIndex (3,4,6),true,(6097/40000)⟩, ⟨areaIndex (2,4,6),true,(73609/500000)⟩,
    ⟨areaIndex (3,5,9),true,(329247/1000000)⟩, ⟨areaIndex (2,3,4),true,(35729/250000)⟩, ⟨areaIndex (0,3,7),true,(131999/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(388003/1000000)⟩, ⟨areaIndex (2,3,5),true,(116489/1000000)⟩, ⟨areaIndex (0,1,7),true,(30141/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 44,[131, 104, 3, 106, 24],⟨areaIndex (4,6,8),true,(54697/500000)⟩⟩, ⟨.polynomial 19,[8, 104, 23, 116, 81],⟨areaIndex (2,4,9),true,(15033/125000)⟩⟩,
    ⟨.polynomial 21,[15, 119, 135, 12, 88],⟨areaIndex (0,3,5),true,(86511/500000)⟩⟩, ⟨.polynomial 45,[16, 41, 136, 24, 89],⟨areaIndex (0,5,8),true,(46787/100000)⟩⟩,
    ⟨.polynomial 22,[1, 6, 137, 118, 86],⟨areaIndex (0,5,7),true,(101627/1000000)⟩⟩, ⟨.polynomial 24,[138, 106, 0, 6, 30],⟨areaIndex (4,5,7),true,(74529/500000)⟩⟩,
    ⟨.polynomial 25,[138, 105, 17, 6, 29],⟨areaIndex (4,1,7),true,(137209/1000000)⟩⟩, ⟨.polynomial 46,[15, 111, 137, 21, 26],⟨areaIndex (0,7,8),true,(59617/250000)⟩⟩,
    ⟨.polynomial 47,[138, 109, 3, 114, 26],⟨areaIndex (0,6,7),true,(94307/1000000)⟩⟩, ⟨.polynomial 26,[12, 127, 135, 31, 85],⟨areaIndex (0,2,8),true,(1537/4000)⟩⟩,
    ⟨.polynomial 48,[13, 123, 136, 126, 100],⟨areaIndex (4,8,9),true,(13099/125000)⟩⟩, ⟨.polynomial 49,[3, 124, 137, 25, 101],⟨areaIndex (7,8,9),true,(55373/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(55373/500000)⟩, ⟨areaIndex (4,8,9),true,(13099/125000)⟩, ⟨areaIndex (0,2,8),true,(1537/4000)⟩,
    ⟨areaIndex (0,6,7),true,(94307/1000000)⟩, ⟨areaIndex (0,7,8),true,(59617/250000)⟩, ⟨areaIndex (4,1,7),true,(137209/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(74529/500000)⟩, ⟨areaIndex (0,5,7),true,(101627/1000000)⟩, ⟨areaIndex (0,5,8),true,(46787/100000)⟩,
    ⟨areaIndex (0,3,5),true,(86511/500000)⟩, ⟨areaIndex (2,4,9),true,(15033/125000)⟩, ⟨areaIndex (4,6,8),true,(54697/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 27,[46, 125, 138, 18, 40],⟨areaIndex (0,3,9),true,(29123/125000)⟩⟩, ⟨.polynomial 27,[47, 126, 139, 19, 84],⟨areaIndex (5,8,9),true,(42763/250000)⟩⟩,
    ⟨.polynomial 50,[129, 2, 127, 50, 90],⟨areaIndex (3,7,9),true,(242847/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[154, 27, 5, 90, 89, 88, 87],⟨areaIndex (0,2,9),true,(122341/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[13, 149, 12, 91, 90, 89, 88],⟨areaIndex (0,5,9),true,(1236/3125)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[27, 138, 38, 92, 91, 90, 89],⟨areaIndex (2,5,9),true,(98919/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[142, 23, 38, 93, 92, 91, 90],⟨areaIndex (2,6,9),true,(174033/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[23, 34, 94, 93, 92, 91],⟨areaIndex (3,6,9),true,(61367/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[39, 97, 95, 94, 93, 92],⟨areaIndex (4,7,9),false,(467971/1000000)⟩⟩, ⟨.polynomial 35,[5, 147, 139],⟨areaIndex (0,2,8),true,(215341/500000)⟩⟩,
    ⟨.polynomial 0,[9, 148, 135],⟨areaIndex (0,3,8),true,(52373/125000)⟩⟩, ⟨.polynomial 1,[112, 154, 24],⟨areaIndex (0,5,6),false,(517383/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(517383/1000000)⟩, ⟨areaIndex (0,3,8),true,(52373/125000)⟩, ⟨areaIndex (0,2,8),true,(215341/500000)⟩,
    ⟨areaIndex (4,7,9),false,(467971/1000000)⟩, ⟨areaIndex (3,6,9),true,(61367/500000)⟩, ⟨areaIndex (2,6,9),true,(174033/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(98919/250000)⟩, ⟨areaIndex (0,5,9),true,(1236/3125)⟩, ⟨areaIndex (0,2,9),true,(122341/500000)⟩,
    ⟨areaIndex (3,7,9),true,(242847/1000000)⟩, ⟨areaIndex (5,8,9),true,(42763/250000)⟩, ⟨areaIndex (0,3,9),true,(29123/125000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 2,[113, 19, 18],⟨areaIndex (0,4,7),false,(63289/125000)⟩⟩, ⟨.polynomial 3,[113, 156, 25],⟨areaIndex (0,1,6),false,(581053/1000000)⟩⟩,
    ⟨.polynomial 51,[157, 17, 132],⟨areaIndex (0,4,7),true,(280307/1000000)⟩⟩, ⟨.polynomial 36,[25, 145, 16],⟨areaIndex (2,4,8),true,(39757/125000)⟩⟩,
    ⟨.polynomial 37,[10, 146, 14],⟨areaIndex (2,5,8),true,(41233/62500)⟩⟩, ⟨.polynomial 38,[10, 147, 125],⟨areaIndex (2,6,8),true,(360033/1000000)⟩⟩,
    ⟨.polynomial 39,[112, 144, 24],⟨areaIndex (3,4,7),false,(629291/1000000)⟩⟩, ⟨.polynomial 52,[146, 144, 20],⟨areaIndex (3,4,8),true,(36349/125000)⟩⟩,
    ⟨.polynomial 4,[38, 145, 18],⟨areaIndex (3,5,8),true,(593299/1000000)⟩⟩, ⟨.polynomial 4,[112, 146, 19],⟨areaIndex (3,5,9),false,(4881/10000)⟩⟩,
    ⟨.polynomial 40,[14, 147, 130],⟨areaIndex (3,6,8),true,(154367/500000)⟩⟩, ⟨.polynomial 41,[20, 148, 23],⟨areaIndex (3,7,8),true,(446593/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(446593/1000000)⟩, ⟨areaIndex (3,6,8),true,(154367/500000)⟩, ⟨areaIndex (3,5,9),false,(4881/10000)⟩,
    ⟨areaIndex (3,5,8),true,(593299/1000000)⟩, ⟨areaIndex (3,4,8),true,(36349/125000)⟩, ⟨areaIndex (3,4,7),false,(629291/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(360033/1000000)⟩, ⟨areaIndex (2,5,8),true,(41233/62500)⟩, ⟨areaIndex (2,4,8),true,(39757/125000)⟩,
    ⟨areaIndex (0,4,7),true,(280307/1000000)⟩, ⟨areaIndex (0,1,6),false,(581053/1000000)⟩, ⟨areaIndex (0,4,7),false,(63289/125000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 53,[142, 35, 134],⟨areaIndex (4,7,8),true,(147697/500000)⟩⟩, ⟨.polynomial 7,[49, 165, 174, 170, 125],⟨areaIndex (0,2,5),true,(59763/500000)⟩⟩,
    ⟨.polynomial 8,[0, 41, 16, 171, 125],⟨areaIndex (0,2,4),true,(83037/200000)⟩⟩, ⟨.polynomial 9,[171, 34, 12, 167, 128],⟨areaIndex (0,1,7),true,(63803/500000)⟩⟩,
    ⟨.polynomial 54,[179, 7, 37, 163, 130],⟨areaIndex (2,3,5),true,(129239/1000000)⟩⟩, ⟨.polynomial 11,[38, 9, 18, 158, 120],⟨areaIndex (0,3,4),true,(453483/1000000)⟩⟩,
    ⟨.polynomial 42,[39, 6, 19, 156, 121],⟨areaIndex (0,3,7),true,(154537/1000000)⟩⟩, ⟨.polynomial 12,[2, 158, 165, 160, 9],⟨areaIndex (2,3,4),true,(31371/200000)⟩⟩,
    ⟨.polynomial 13,[161, 157, 159, 11, 124],⟨areaIndex (3,5,9),true,(351081/1000000)⟩⟩, ⟨.polynomial 14,[6, 46, 176, 166, 134],⟨areaIndex (2,4,6),true,(165673/1000000)⟩⟩,
    ⟨.polynomial 43,[4, 47, 177, 163, 135],⟨areaIndex (3,4,6),true,(17309/100000)⟩⟩, ⟨.polynomial 15,[5, 85, 180, 15, 129],⟨areaIndex (0,4,8),true,(186017/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(186017/500000)⟩, ⟨areaIndex (3,4,6),true,(17309/100000)⟩, ⟨areaIndex (2,4,6),true,(165673/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(351081/1000000)⟩, ⟨areaIndex (2,3,4),true,(31371/200000)⟩, ⟨areaIndex (0,3,7),true,(154537/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(453483/1000000)⟩, ⟨areaIndex (2,3,5),true,(129239/1000000)⟩, ⟨areaIndex (0,1,7),true,(63803/500000)⟩,
    ⟨areaIndex (0,2,4),true,(83037/200000)⟩, ⟨areaIndex (0,2,5),true,(59763/500000)⟩, ⟨areaIndex (4,7,8),true,(147697/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 55,[80, 17, 21, 16, 6],⟨areaIndex (4,7,8),false,(62243/100000)⟩⟩, ⟨.polynomial 17,[182, 155, 180, 43, 24],⟨areaIndex (4,5,6),true,(154853/1000000)⟩⟩,
    ⟨.polynomial 18,[182, 156, 181, 43, 25],⟨areaIndex (4,1,6),true,(152677/1000000)⟩⟩, ⟨.polynomial 19,[7, 40, 23, 166, 131],⟨areaIndex (2,4,9),true,(26989/200000)⟩⟩,
    ⟨.polynomial 56,[5, 15, 20, 158, 21],⟨areaIndex (4,6,8),true,(1941/15625)⟩⟩, ⟨.polynomial 21,[15, 170, 186, 12, 139],⟨areaIndex (0,3,5),true,(192617/1000000)⟩⟩,
    ⟨.polynomial 45,[16, 92, 187, 25, 140],⟨areaIndex (0,5,8),true,(273403/500000)⟩⟩, ⟨.polynomial 22,[1, 49, 188, 169, 137],⟨areaIndex (0,5,7),true,(107021/1000000)⟩⟩,
    ⟨.polynomial 24,[189, 157, 0, 6, 32],⟨areaIndex (4,5,7),true,(78389/500000)⟩⟩, ⟨.polynomial 25,[189, 156, 17, 6, 31],⟨areaIndex (4,1,7),true,(144607/1000000)⟩⟩,
    ⟨.polynomial 46,[15, 21, 31, 22, 27],⟨areaIndex (0,7,8),true,(67867/250000)⟩⟩, ⟨.polynomial 47,[32, 160, 3, 165, 77],⟨areaIndex (0,6,7),true,(2999/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(2999/31250)⟩, ⟨areaIndex (0,7,8),true,(67867/250000)⟩, ⟨areaIndex (4,1,7),true,(144607/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(78389/500000)⟩, ⟨areaIndex (0,5,7),true,(107021/1000000)⟩, ⟨areaIndex (0,5,8),true,(273403/500000)⟩,
    ⟨areaIndex (0,3,5),true,(192617/1000000)⟩, ⟨areaIndex (4,6,8),true,(1941/15625)⟩, ⟨areaIndex (2,4,9),true,(26989/200000)⟩,
    ⟨areaIndex (4,1,6),true,(152677/1000000)⟩, ⟨areaIndex (4,5,6),true,(154853/1000000)⟩, ⟨areaIndex (4,7,8),false,(62243/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 57,[97, 157, 45, 166, 39],⟨areaIndex (3,6,7),true,(128349/1000000)⟩⟩, ⟨.polynomial 48,[13, 174, 187, 29, 151],⟨areaIndex (4,8,9),true,(22357/200000)⟩⟩,
    ⟨.polynomial 58,[7, 175, 188, 29, 152],⟨areaIndex (5,8,9),true,(96139/500000)⟩⟩, ⟨.polynomial 49,[4, 176, 189, 27, 153],⟨areaIndex (7,8,9),true,(1211/10000)⟩⟩,
    ⟨.polynomial 59,[47, 182, 190, 46, 92],⟨areaIndex (0,2,9),true,(274251/1000000)⟩⟩, ⟨.polynomial 27,[48, 178, 191, 20, 93],⟨areaIndex (0,3,9),true,(258793/1000000)⟩⟩,
    ⟨.polynomial 50,[181, 2, 179, 102, 142],⟨areaIndex (3,7,9),true,(12453/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[13, 200, 12, 142, 141, 140, 139],⟨areaIndex (0,5,9),true,(212977/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 41, 9, 143, 142, 141, 140],⟨areaIndex (0,7,9),true,(27591/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[28, 190, 40, 144, 143, 142, 141],⟨areaIndex (2,5,9),true,(427943/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[194, 24, 40, 145, 144, 143, 142],⟨areaIndex (2,6,9),true,(185647/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[24, 36, 146, 145, 144, 143],⟨areaIndex (3,6,9),true,(65703/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(65703/500000)⟩, ⟨areaIndex (2,6,9),true,(185647/1000000)⟩, ⟨areaIndex (2,5,9),true,(427943/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(27591/125000)⟩, ⟨areaIndex (0,5,9),true,(212977/500000)⟩, ⟨areaIndex (3,7,9),true,(12453/50000)⟩,
    ⟨areaIndex (0,3,9),true,(258793/1000000)⟩, ⟨areaIndex (0,2,9),true,(274251/1000000)⟩, ⟨areaIndex (7,8,9),true,(1211/10000)⟩,
    ⟨areaIndex (5,8,9),true,(96139/500000)⟩, ⟨areaIndex (4,8,9),true,(22357/200000)⟩, ⟨areaIndex (3,6,7),true,(128349/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[41, 23, 147, 146, 145, 144],⟨areaIndex (4,7,9),false,(91159/200000)⟩⟩, ⟨.polynomial 35,[8, 199, 191],⟨areaIndex (0,2,8),true,(460251/1000000)⟩⟩,
    ⟨.polynomial 0,[8, 200, 187],⟨areaIndex (0,3,8),true,(444793/1000000)⟩⟩, ⟨.polynomial 1,[164, 206, 25],⟨areaIndex (0,5,6),false,(63643/125000)⟩⟩,
    ⟨.polynomial 2,[165, 20, 19],⟨areaIndex (0,4,7),false,(246599/500000)⟩⟩, ⟨.polynomial 3,[165, 208, 26],⟨areaIndex (0,1,6),false,(572789/1000000)⟩⟩,
    ⟨.polynomial 51,[209, 18, 184],⟨areaIndex (0,4,7),true,(17623/62500)⟩⟩, ⟨.polynomial 36,[27, 197, 17],⟨areaIndex (2,4,8),true,(33973/100000)⟩⟩,
    ⟨.polynomial 37,[10, 198, 17],⟨areaIndex (2,5,8),true,(713221/1000000)⟩⟩, ⟨.polynomial 38,[10, 199, 177],⟨areaIndex (2,6,8),true,(371647/1000000)⟩⟩,
    ⟨.polynomial 39,[164, 196, 25],⟨areaIndex (3,4,7),false,(621571/1000000)⟩⟩, ⟨.polynomial 52,[198, 196, 21],⟨areaIndex (3,4,8),true,(59557/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(59557/200000)⟩, ⟨areaIndex (3,4,7),false,(621571/1000000)⟩, ⟨areaIndex (2,6,8),true,(371647/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(713221/1000000)⟩, ⟨areaIndex (2,4,8),true,(33973/100000)⟩, ⟨areaIndex (0,4,7),true,(17623/62500)⟩,
    ⟨areaIndex (0,1,6),false,(572789/1000000)⟩, ⟨areaIndex (0,4,7),false,(246599/500000)⟩, ⟨areaIndex (0,5,6),false,(63643/125000)⟩,
    ⟨areaIndex (0,3,8),true,(444793/1000000)⟩, ⟨areaIndex (0,2,8),true,(460251/1000000)⟩, ⟨areaIndex (4,7,9),false,(91159/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 60,[198, 23, 185],⟨areaIndex (3,5,6),true,(314349/1000000)⟩⟩, ⟨.polynomial 4,[40, 198, 22],⟨areaIndex (3,5,8),true,(636359/1000000)⟩⟩,
    ⟨.polynomial 4,[165, 199, 23],⟨areaIndex (3,5,9),false,(233437/500000)⟩⟩, ⟨.polynomial 40,[15, 200, 183],⟨areaIndex (3,6,8),true,(158703/500000)⟩⟩,
    ⟨.polynomial 41,[21, 201, 24],⟨areaIndex (3,7,8),true,(11579/25000)⟩⟩, ⟨.polynomial 53,[195, 36, 187],⟨areaIndex (4,7,8),true,(19389/62500)⟩⟩,
    ⟨.polynomial 7,[51, 218, 227, 223, 178],⟨areaIndex (0,2,5),true,(126033/1000000)⟩⟩, ⟨.polynomial 8,[0, 43, 17, 224, 178],⟨areaIndex (0,2,4),true,(111887/250000)⟩⟩,
    ⟨.polynomial 9,[224, 36, 13, 220, 181],⟨areaIndex (0,1,7),true,(26551/200000)⟩⟩, ⟨.polynomial 54,[232, 7, 39, 216, 183],⟨areaIndex (2,3,5),true,(69903/500000)⟩⟩,
    ⟨.polynomial 11,[40, 10, 19, 211, 173],⟨areaIndex (0,3,4),true,(486663/1000000)⟩⟩, ⟨.polynomial 42,[41, 6, 20, 209, 174],⟨areaIndex (0,3,7),true,(86803/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(86803/500000)⟩, ⟨areaIndex (0,3,4),true,(486663/1000000)⟩, ⟨areaIndex (2,3,5),true,(69903/500000)⟩,
    ⟨areaIndex (0,1,7),true,(26551/200000)⟩, ⟨areaIndex (0,2,4),true,(111887/250000)⟩, ⟨areaIndex (0,2,5),true,(126033/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(19389/62500)⟩, ⟨areaIndex (3,7,8),true,(11579/25000)⟩, ⟨areaIndex (3,6,8),true,(158703/500000)⟩,
    ⟨areaIndex (3,5,9),false,(233437/500000)⟩, ⟨areaIndex (3,5,8),true,(636359/1000000)⟩, ⟨areaIndex (3,5,6),true,(314349/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 12,[2, 211, 218, 213, 9],⟨areaIndex (2,3,4),true,(166091/1000000)⟩⟩, ⟨.polynomial 61,[3, 25, 219, 12, 10],⟨areaIndex (2,3,6),true,(101967/1000000)⟩⟩,
    ⟨.polynomial 13,[215, 211, 213, 12, 178],⟨areaIndex (3,5,9),true,(14513/40000)⟩⟩, ⟨.polynomial 14,[7, 49, 230, 220, 188],⟨areaIndex (2,4,6),true,(44203/250000)⟩⟩,
    ⟨.polynomial 62,[8, 138, 233, 20, 186],⟨areaIndex (0,4,8),true,(198891/500000)⟩⟩, ⟨.polynomial 43,[6, 51, 232, 218, 190],⟨areaIndex (3,4,6),true,(184813/1000000)⟩⟩,
    ⟨.polynomial 55,[7, 12, 23, 18, 134],⟨areaIndex (3,4,7),true,(50803/125000)⟩⟩, ⟨.polynomial 55,[135, 20, 24, 19, 8],⟨areaIndex (4,7,8),false,(28289/50000)⟩⟩,
    ⟨.polynomial 17,[237, 210, 235, 47, 27],⟨areaIndex (4,5,6),true,(160427/1000000)⟩⟩, ⟨.polynomial 18,[237, 211, 236, 47, 28],⟨areaIndex (4,1,6),true,(39533/250000)⟩⟩,
    ⟨.polynomial 19,[9, 44, 26, 221, 186],⟨areaIndex (2,4,9),true,(1471/10000)⟩⟩, ⟨.polynomial 56,[5, 17, 23, 213, 24],⟨areaIndex (4,6,8),true,(68397/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(68397/500000)⟩, ⟨areaIndex (2,4,9),true,(1471/10000)⟩, ⟨areaIndex (4,1,6),true,(39533/250000)⟩,
    ⟨areaIndex (4,5,6),true,(160427/1000000)⟩, ⟨areaIndex (4,7,8),false,(28289/50000)⟩, ⟨areaIndex (3,4,7),true,(50803/125000)⟩,
    ⟨areaIndex (3,4,6),true,(184813/1000000)⟩, ⟨areaIndex (0,4,8),true,(198891/500000)⟩, ⟨areaIndex (2,4,6),true,(44203/250000)⟩,
    ⟨areaIndex (3,5,9),true,(14513/40000)⟩, ⟨areaIndex (2,3,6),true,(101967/1000000)⟩, ⟨areaIndex (2,3,4),true,(166091/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 21,[17, 225, 241, 14, 194],⟨areaIndex (0,3,5),true,(205837/1000000)⟩⟩, ⟨.polynomial 45,[18, 147, 242, 28, 195],⟨areaIndex (0,5,8),true,(73773/125000)⟩⟩,
    ⟨.polynomial 22,[1, 53, 243, 224, 192],⟨areaIndex (0,5,7),true,(55553/500000)⟩⟩, ⟨.polynomial 24,[244, 212, 0, 6, 35],⟨areaIndex (4,5,7),true,(80887/500000)⟩⟩,
    ⟨.polynomial 25,[244, 211, 19, 6, 34],⟨areaIndex (4,1,7),true,(14933/100000)⟩⟩, ⟨.polynomial 46,[17, 23, 34, 24, 30],⟨areaIndex (0,7,8),true,(18547/62500)⟩⟩,
    ⟨.polynomial 63,[35, 211, 45, 220, 41],⟨areaIndex (0,6,7),true,(102569/1000000)⟩⟩, ⟨.polynomial 64,[12, 213, 26, 221, 11],⟨areaIndex (3,6,7),true,(142937/1000000)⟩⟩,
    ⟨.polynomial 48,[15, 229, 242, 32, 206],⟨areaIndex (4,8,9),true,(117307/1000000)⟩⟩, ⟨.polynomial 58,[7, 230, 243, 31, 207],⟨areaIndex (5,8,9),true,(41371/200000)⟩⟩,
    ⟨.polynomial 49,[4, 231, 244, 29, 208],⟨areaIndex (7,8,9),true,(64079/500000)⟩⟩, ⟨.polynomial 59,[51, 237, 245, 49, 147],⟨areaIndex (0,2,9),true,(59197/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59197/200000)⟩, ⟨areaIndex (7,8,9),true,(64079/500000)⟩, ⟨areaIndex (5,8,9),true,(41371/200000)⟩,
    ⟨areaIndex (4,8,9),true,(117307/1000000)⟩, ⟨areaIndex (3,6,7),true,(142937/1000000)⟩, ⟨areaIndex (0,6,7),true,(102569/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(18547/62500)⟩, ⟨areaIndex (4,1,7),true,(14933/100000)⟩, ⟨areaIndex (4,5,7),true,(80887/500000)⟩,
    ⟨areaIndex (0,5,7),true,(55553/500000)⟩, ⟨areaIndex (0,5,8),true,(73773/125000)⟩, ⟨areaIndex (0,3,5),true,(205837/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 27,[52, 233, 246, 21, 148],⟨areaIndex (0,3,9),true,(136707/500000)⟩⟩, ⟨.polynomial 50,[236, 2, 234, 157, 197],⟨areaIndex (3,7,9),true,(126647/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[13, 255, 12, 197, 196, 195, 194],⟨areaIndex (0,5,9),true,(221897/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[27, 44, 9, 198, 197, 196, 195],⟨areaIndex (0,7,9),true,(29593/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[30, 245, 43, 199, 198, 197, 196],⟨areaIndex (2,5,9),true,(89467/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[27, 25, 43, 200, 199, 198, 197],⟨areaIndex (2,6,9),true,(24491/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[24, 38, 201, 200, 199, 198],⟨areaIndex (3,6,9),true,(17121/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[44, 23, 202, 201, 200, 199],⟨areaIndex (4,7,9),false,(109209/250000)⟩⟩,
    ⟨.polynomial 35,[8, 254, 246],⟨areaIndex (0,2,8),true,(96397/200000)⟩⟩, ⟨.polynomial 0,[8, 255, 242],⟨areaIndex (0,3,8),true,(229707/500000)⟩⟩,
    ⟨.polynomial 1,[219, 261, 25],⟨areaIndex (0,5,6),false,(50357/100000)⟩⟩, ⟨.polynomial 2,[220, 20, 19],⟨areaIndex (0,4,7),false,(484117/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(484117/1000000)⟩, ⟨areaIndex (0,5,6),false,(50357/100000)⟩, ⟨areaIndex (0,3,8),true,(229707/500000)⟩,
    ⟨areaIndex (0,2,8),true,(96397/200000)⟩, ⟨areaIndex (4,7,9),false,(109209/250000)⟩, ⟨areaIndex (3,6,9),true,(17121/125000)⟩,
    ⟨areaIndex (2,6,9),true,(24491/125000)⟩, ⟨areaIndex (2,5,9),true,(89467/200000)⟩, ⟨areaIndex (0,7,9),true,(29593/125000)⟩,
    ⟨areaIndex (0,5,9),true,(221897/500000)⟩, ⟨areaIndex (3,7,9),true,(126647/500000)⟩, ⟨areaIndex (0,3,9),true,(136707/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 2,[221, 53, 21],⟨areaIndex (4,5,7),false,(363923/1000000)⟩⟩, ⟨.polynomial 3,[221, 264, 27],⟨areaIndex (0,1,6),false,(283667/500000)⟩⟩,
    ⟨.polynomial 51,[265, 19, 240],⟨areaIndex (0,4,7),true,(288569/1000000)⟩⟩, ⟨.polynomial 65,[24, 20, 236],⟨areaIndex (0,5,6),true,(12267/40000)⟩⟩,
    ⟨.polynomial 36,[29, 254, 19],⟨areaIndex (2,4,8),true,(357407/1000000)⟩⟩, ⟨.polynomial 37,[12, 255, 19],⟨areaIndex (2,5,8),true,(74719/100000)⟩⟩,
    ⟨.polynomial 38,[12, 256, 234],⟨areaIndex (2,6,8),true,(47741/125000)⟩⟩, ⟨.polynomial 39,[221, 253, 27],⟨areaIndex (3,4,7),false,(24663/40000)⟩⟩,
    ⟨.polynomial 66,[0, 38, 246],⟨areaIndex (3,6,7),false,(169381/500000)⟩⟩, ⟨.polynomial 52,[256, 254, 24],⟨areaIndex (3,4,8),true,(303307/1000000)⟩⟩,
    ⟨.polynomial 60,[256, 26, 243],⟨areaIndex (3,5,6),true,(328937/1000000)⟩⟩, ⟨.polynomial 4,[44, 256, 25],⟨areaIndex (3,5,8),true,(16567/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(16567/25000)⟩, ⟨areaIndex (3,5,6),true,(328937/1000000)⟩, ⟨areaIndex (3,4,8),true,(303307/1000000)⟩,
    ⟨areaIndex (3,6,7),false,(169381/500000)⟩, ⟨areaIndex (3,4,7),false,(24663/40000)⟩, ⟨areaIndex (2,6,8),true,(47741/125000)⟩,
    ⟨areaIndex (2,5,8),true,(74719/100000)⟩, ⟨areaIndex (2,4,8),true,(357407/1000000)⟩, ⟨areaIndex (0,5,6),true,(12267/40000)⟩,
    ⟨areaIndex (0,4,7),true,(288569/1000000)⟩, ⟨areaIndex (0,1,6),false,(283667/500000)⟩, ⟨areaIndex (4,5,7),false,(363923/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 4,[223, 257, 26],⟨areaIndex (3,5,9),false,(452297/1000000)⟩⟩, ⟨.polynomial 40,[18, 258, 241],⟨areaIndex (3,6,8),true,(40371/125000)⟩⟩,
    ⟨.polynomial 41,[24, 259, 27],⟨areaIndex (3,7,8),true,(118613/250000)⟩⟩, ⟨.polynomial 53,[253, 39, 245],⟨areaIndex (4,7,8),true,(161397/500000)⟩⟩,
    ⟨.polynomial 7,[56, 276, 285, 281, 236],⟨areaIndex (0,2,5),true,(12971/100000)⟩⟩, ⟨.polynomial 8,[0, 48, 20, 282, 236],⟨areaIndex (0,2,4),true,(29483/62500)⟩⟩,
    ⟨.polynomial 9,[282, 39, 15, 278, 239],⟨areaIndex (0,1,7),true,(137311/1000000)⟩⟩, ⟨.polynomial 67,[282, 41, 50, 15, 240],⟨areaIndex (0,6,8),true,(29207/125000)⟩⟩,
    ⟨.polynomial 68,[285, 278, 51, 29, 239],⟨areaIndex (0,4,9),true,(58909/200000)⟩⟩, ⟨.polynomial 54,[292, 9, 44, 276, 243],⟨areaIndex (2,3,5),true,(73237/500000)⟩⟩,
    ⟨.polynomial 11,[45, 12, 24, 271, 233],⟨areaIndex (0,3,4),true,(506899/1000000)⟩⟩, ⟨.polynomial 42,[46, 8, 25, 269, 234],⟨areaIndex (0,3,7),true,(37329/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(37329/200000)⟩, ⟨areaIndex (0,3,4),true,(506899/1000000)⟩, ⟨areaIndex (2,3,5),true,(73237/500000)⟩,
    ⟨areaIndex (0,4,9),true,(58909/200000)⟩, ⟨areaIndex (0,6,8),true,(29207/125000)⟩, ⟨areaIndex (0,1,7),true,(137311/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(29483/62500)⟩, ⟨areaIndex (0,2,5),true,(12971/100000)⟩, ⟨areaIndex (4,7,8),true,(161397/500000)⟩,
    ⟨areaIndex (3,7,8),true,(118613/250000)⟩, ⟨areaIndex (3,6,8),true,(40371/125000)⟩, ⟨areaIndex (3,5,9),false,(452297/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 61,[2, 29, 278, 13, 11],⟨areaIndex (2,3,6),true,(111991/1000000)⟩⟩, ⟨.polynomial 13,[274, 270, 272, 13, 237],⟨areaIndex (3,5,9),true,(370003/1000000)⟩⟩,
    ⟨.polynomial 14,[8, 53, 289, 279, 247],⟨areaIndex (2,4,6),true,(185231/1000000)⟩⟩, ⟨.polynomial 62,[9, 197, 292, 22, 245],⟨areaIndex (0,4,8),true,(418749/1000000)⟩⟩,
    ⟨.polynomial 69,[10, 12, 25, 23, 192],⟨areaIndex (2,4,7),true,(44183/100000)⟩⟩, ⟨.polynomial 43,[6, 56, 292, 278, 250],⟨areaIndex (3,4,6),true,(38537/200000)⟩⟩,
    ⟨.polynomial 55,[7, 14, 27, 20, 194],⟨areaIndex (3,4,7),true,(434463/1000000)⟩⟩, ⟨.polynomial 55,[195, 23, 28, 21, 8],⟨areaIndex (4,7,8),false,(265237/500000)⟩⟩,
    ⟨.polynomial 17,[297, 270, 295, 52, 32],⟨areaIndex (4,5,6),true,(41099/250000)⟩⟩, ⟨.polynomial 18,[297, 271, 296, 52, 33],⟨areaIndex (4,1,6),true,(32401/200000)⟩⟩,
    ⟨.polynomial 70,[297, 202, 13, 272, 34],⟨areaIndex (4,6,9),true,(5653/50000)⟩⟩, ⟨.polynomial 56,[5, 19, 25, 273, 27],⟨areaIndex (4,6,8),true,(2291/15625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(2291/15625)⟩, ⟨areaIndex (4,6,9),true,(5653/50000)⟩, ⟨areaIndex (4,1,6),true,(32401/200000)⟩,
    ⟨areaIndex (4,5,6),true,(41099/250000)⟩, ⟨areaIndex (4,7,8),false,(265237/500000)⟩, ⟨areaIndex (3,4,7),true,(434463/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(38537/200000)⟩, ⟨areaIndex (2,4,7),true,(44183/100000)⟩, ⟨areaIndex (0,4,8),true,(418749/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(185231/1000000)⟩, ⟨areaIndex (3,5,9),true,(370003/1000000)⟩, ⟨areaIndex (2,3,6),true,(111991/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 21,[19, 285, 301, 14, 254],⟨areaIndex (0,3,5),true,(213847/1000000)⟩⟩, ⟨.polynomial 45,[20, 207, 302, 31, 255],⟨areaIndex (0,5,8),true,(617593/1000000)⟩⟩,
    ⟨.polynomial 22,[1, 58, 303, 284, 252],⟨areaIndex (0,5,7),true,(56887/500000)⟩⟩, ⟨.polynomial 24,[304, 272, 0, 6, 40],⟨areaIndex (4,5,7),true,(165311/1000000)⟩⟩,
    ⟨.polynomial 71,[18, 0, 293, 286, 254],⟨areaIndex (2,5,7),true,(5093/50000)⟩⟩, ⟨.polynomial 72,[290, 55, 15, 211, 252],⟨areaIndex (4,5,9),true,(80899/250000)⟩⟩,
    ⟨.polynomial 25,[306, 273, 23, 8, 40],⟨areaIndex (4,1,7),true,(152973/1000000)⟩⟩, ⟨.polynomial 46,[19, 27, 40, 28, 35],⟨areaIndex (0,7,8),true,(159883/500000)⟩⟩,
    ⟨.polynomial 63,[41, 273, 52, 282, 48],⟨areaIndex (0,6,7),true,(27959/250000)⟩⟩, ⟨.polynomial 73,[14, 279, 291, 2, 44],⟨areaIndex (3,1,7),true,(75059/500000)⟩⟩,
    ⟨.polynomial 74,[15, 277, 0, 284, 37],⟨areaIndex (4,1,7),true,(40121/250000)⟩⟩, ⟨.polynomial 64,[16, 277, 32, 285, 15],⟨areaIndex (3,6,7),true,(79673/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(79673/500000)⟩, ⟨areaIndex (4,1,7),true,(40121/250000)⟩, ⟨areaIndex (3,1,7),true,(75059/500000)⟩,
    ⟨areaIndex (0,6,7),true,(27959/250000)⟩, ⟨areaIndex (0,7,8),true,(159883/500000)⟩, ⟨areaIndex (4,1,7),true,(152973/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(80899/250000)⟩, ⟨areaIndex (2,5,7),true,(5093/50000)⟩, ⟨areaIndex (4,5,7),true,(165311/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(56887/500000)⟩, ⟨areaIndex (0,5,8),true,(617593/1000000)⟩, ⟨areaIndex (0,3,5),true,(213847/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 26,[20, 298, 306, 43, 273],⟨areaIndex (4,8,9),true,(1531/12500)⟩⟩, ⟨.polynomial 75,[29, 299, 307, 42, 274],⟨areaIndex (6,8,9),true,(97141/1000000)⟩⟩,
    ⟨.polynomial 58,[12, 295, 308, 38, 272],⟨areaIndex (5,8,9),true,(215917/1000000)⟩⟩, ⟨.polynomial 49,[7, 296, 309, 36, 273],⟨areaIndex (7,8,9),true,(16743/125000)⟩⟩,
    ⟨.polynomial 59,[61, 302, 310, 59, 212],⟨areaIndex (0,2,9),true,(308891/1000000)⟩⟩, ⟨.polynomial 27,[62, 298, 311, 27, 213],⟨areaIndex (0,3,9),true,(141043/500000)⟩⟩,
    ⟨.polynomial 76,[308, 12, 61, 301, 41],⟨areaIndex (2,4,9),true,(39629/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[18, 320, 17, 262, 261, 260, 259],⟨areaIndex (0,5,9),true,(45491/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[34, 309, 50, 263, 262, 261, 260],⟨areaIndex (2,5,9),true,(45963/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[32, 30, 50, 264, 263, 262, 261],⟨areaIndex (2,6,9),true,(12849/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[28, 44, 265, 264, 263, 262],⟨areaIndex (3,6,9),true,(17579/125000)⟩⟩, ⟨.polynomial 77,[43, 7],⟨areaIndex (3,7,8),true,(488353/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(488353/1000000)⟩, ⟨areaIndex (3,6,9),true,(17579/125000)⟩, ⟨areaIndex (2,6,9),true,(12849/62500)⟩,
    ⟨areaIndex (2,5,9),true,(45963/100000)⟩, ⟨areaIndex (0,5,9),true,(45491/100000)⟩, ⟨areaIndex (2,4,9),true,(39629/250000)⟩,
    ⟨areaIndex (0,3,9),true,(141043/500000)⟩, ⟨areaIndex (0,2,9),true,(308891/1000000)⟩, ⟨areaIndex (7,8,9),true,(16743/125000)⟩,
    ⟨areaIndex (5,8,9),true,(215917/1000000)⟩, ⟨areaIndex (6,8,9),true,(97141/1000000)⟩, ⟨areaIndex (4,8,9),true,(1531/12500)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 35,[7, 318, 310],⟨areaIndex (0,2,8),true,(494891/1000000)⟩⟩, ⟨.polynomial 0,[7, 319, 306],⟨areaIndex (0,3,8),true,(234043/500000)⟩⟩,
    ⟨.polynomial 2,[283, 23, 22],⟨areaIndex (0,4,7),false,(59739/125000)⟩⟩, ⟨.polynomial 51,[326, 18, 301],⟨areaIndex (0,4,7),true,(74459/250000)⟩⟩,
    ⟨.polynomial 65,[25, 19, 297],⟨areaIndex (0,5,6),true,(31861/100000)⟩⟩, ⟨.polynomial 78,[36, 24, 25],⟨areaIndex (2,4,5),true,(709001/1000000)⟩⟩,
    ⟨.polynomial 78,[284, 25, 26],⟨areaIndex (2,4,7),false,(629129/1000000)⟩⟩, ⟨.polynomial 79,[0, 40, 305],⟨areaIndex (2,6,7),false,(175449/500000)⟩⟩,
    ⟨.polynomial 36,[13, 318, 19],⟨areaIndex (2,4,8),true,(93499/250000)⟩⟩, ⟨.polynomial 37,[12, 319, 18],⟨areaIndex (2,5,8),true,(768547/1000000)⟩⟩,
    ⟨.polynomial 37,[286, 320, 19],⟨areaIndex (2,5,9),false,(587383/1000000)⟩⟩, ⟨.polynomial 38,[13, 321, 21],⟨areaIndex (2,6,8),true,(15829/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(15829/40000)⟩, ⟨areaIndex (2,5,9),false,(587383/1000000)⟩, ⟨areaIndex (2,5,8),true,(768547/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(93499/250000)⟩, ⟨areaIndex (2,6,7),false,(175449/500000)⟩, ⟨areaIndex (2,4,7),false,(629129/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(709001/1000000)⟩, ⟨areaIndex (0,5,6),true,(31861/100000)⟩, ⟨areaIndex (0,4,7),true,(74459/250000)⟩,
    ⟨areaIndex (0,4,7),false,(59739/125000)⟩, ⟨areaIndex (0,3,8),true,(234043/500000)⟩, ⟨areaIndex (0,2,8),true,(494891/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 39,[286, 318, 32],⟨areaIndex (3,4,7),false,(306519/500000)⟩⟩, ⟨.polynomial 39,[287, 42, 319],⟨areaIndex (4,5,7),false,(171943/500000)⟩⟩,
    ⟨.polynomial 66,[1, 26, 312],⟨areaIndex (3,4,6),false,(90173/250000)⟩⟩, ⟨.polynomial 66,[2, 45, 313],⟨areaIndex (3,6,7),false,(327353/1000000)⟩⟩,
    ⟨.polynomial 52,[323, 321, 27],⟨areaIndex (3,4,8),true,(964/3125)⟩⟩, ⟨.polynomial 60,[323, 29, 310],⟨areaIndex (3,5,6),true,(172673/500000)⟩⟩,
    ⟨.polynomial 4,[52, 323, 27],⟨areaIndex (3,5,8),true,(16973/25000)⟩⟩, ⟨.polynomial 4,[290, 324, 28],⟨areaIndex (3,5,9),false,(88647/200000)⟩⟩,
    ⟨.polynomial 80,[34, 32, 311],⟨areaIndex (3,1,6),true,(12577/31250)⟩⟩, ⟨.polynomial 40,[22, 326, 31],⟨areaIndex (3,6,8),true,(330773/1000000)⟩⟩,
    ⟨.polynomial 53,[320, 46, 312],⟨areaIndex (4,7,8),true,(20789/62500)⟩⟩, ⟨.polynomial 81,[321, 48, 312],⟨areaIndex (4,7,9),true,(14953/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(14953/50000)⟩, ⟨areaIndex (4,7,8),true,(20789/62500)⟩, ⟨areaIndex (3,6,8),true,(330773/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(12577/31250)⟩, ⟨areaIndex (3,5,9),false,(88647/200000)⟩, ⟨areaIndex (3,5,8),true,(16973/25000)⟩,
    ⟨areaIndex (3,5,6),true,(172673/500000)⟩, ⟨areaIndex (3,4,8),true,(964/3125)⟩, ⟨areaIndex (3,6,7),false,(327353/1000000)⟩,
    ⟨areaIndex (3,4,6),false,(90173/250000)⟩, ⟨areaIndex (4,5,7),false,(171943/500000)⟩, ⟨areaIndex (3,4,7),false,(306519/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 7,[66, 344, 353, 349, 304],⟨areaIndex (0,2,5),true,(66229/500000)⟩⟩, ⟨.polynomial 8,[0, 57, 24, 350, 304],⟨areaIndex (0,2,4),true,(2437/5000)⟩⟩,
    ⟨.polynomial 67,[349, 48, 58, 21, 307],⟨areaIndex (0,6,8),true,(252119/1000000)⟩⟩, ⟨.polynomial 54,[358, 8, 50, 342, 309],⟨areaIndex (2,3,5),true,(37641/250000)⟩⟩,
    ⟨.polynomial 11,[51, 11, 26, 337, 299],⟨areaIndex (0,3,4),true,(519601/1000000)⟩⟩, ⟨.polynomial 82,[52, 7, 27, 11, 300],⟨areaIndex (0,3,6),true,(154481/500000)⟩⟩,
    ⟨.polynomial 42,[53, 30, 28, 336, 301],⟨areaIndex (0,3,7),true,(98361/500000)⟩⟩, ⟨.polynomial 61,[3, 32, 345, 13, 11],⟨areaIndex (2,3,6),true,(15029/125000)⟩⟩,
    ⟨.polynomial 13,[341, 337, 339, 13, 304],⟨areaIndex (3,5,9),true,(11701/31250)⟩⟩, ⟨.polynomial 14,[7, 60, 356, 27, 314],⟨areaIndex (2,4,6),true,(192951/1000000)⟩⟩,
    ⟨.polynomial 62,[8, 264, 359, 25, 312],⟨areaIndex (0,4,8),true,(436311/1000000)⟩⟩, ⟨.polynomial 69,[9, 12, 31, 26, 259],⟨areaIndex (2,4,7),true,(236573/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(236573/500000)⟩, ⟨areaIndex (0,4,8),true,(436311/1000000)⟩, ⟨areaIndex (2,4,6),true,(192951/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(11701/31250)⟩, ⟨areaIndex (2,3,6),true,(15029/125000)⟩, ⟨areaIndex (0,3,7),true,(98361/500000)⟩,
    ⟨areaIndex (0,3,6),true,(154481/500000)⟩, ⟨areaIndex (0,3,4),true,(519601/1000000)⟩, ⟨areaIndex (2,3,5),true,(37641/250000)⟩,
    ⟨areaIndex (0,6,8),true,(252119/1000000)⟩, ⟨areaIndex (0,2,4),true,(2437/5000)⟩, ⟨areaIndex (0,2,5),true,(66229/500000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 43,[7, 63, 359, 345, 317],⟨areaIndex (3,4,6),true,(198101/1000000)⟩⟩, ⟨.polynomial 55,[8, 14, 33, 20, 261],⟨areaIndex (3,4,7),true,(457919/1000000)⟩⟩,
    ⟨.polynomial 16,[363, 51, 34, 342, 318],⟨areaIndex (4,5,7),true,(169921/1000000)⟩⟩, ⟨.polynomial 17,[364, 337, 362, 0, 36],⟨areaIndex (4,5,6),true,(33623/200000)⟩⟩,
    ⟨.polynomial 83,[6, 17, 31, 338, 33],⟨areaIndex (4,6,8),true,(157299/1000000)⟩⟩, ⟨.polynomial 21,[16, 350, 366, 13, 319],⟨areaIndex (0,3,5),true,(109571/500000)⟩⟩,
    ⟨.polynomial 45,[17, 272, 367, 32, 320],⟨areaIndex (0,5,8),true,(634957/1000000)⟩⟩, ⟨.polynomial 71,[15, 4, 37, 349, 317],⟨areaIndex (2,5,7),true,(105033/1000000)⟩⟩,
    ⟨.polynomial 72,[353, 53, 11, 274, 315],⟨areaIndex (4,5,9),true,(333547/1000000)⟩⟩, ⟨.polynomial 84,[15, 343, 368, 57, 30],⟨areaIndex (0,6,7),true,(120747/1000000)⟩⟩,
    ⟨.polynomial 85,[9, 337, 25, 344, 30],⟨areaIndex (4,1,6),true,(85309/500000)⟩⟩, ⟨.polynomial 46,[16, 24, 43, 47, 34],⟨areaIndex (0,7,8),true,(343997/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(343997/1000000)⟩, ⟨areaIndex (4,1,6),true,(85309/500000)⟩, ⟨areaIndex (0,6,7),true,(120747/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(333547/1000000)⟩, ⟨areaIndex (2,5,7),true,(105033/1000000)⟩, ⟨areaIndex (0,5,8),true,(634957/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(109571/500000)⟩, ⟨areaIndex (4,6,8),true,(157299/1000000)⟩, ⟨areaIndex (4,5,6),true,(33623/200000)⟩,
    ⟨areaIndex (4,5,7),true,(169921/1000000)⟩, ⟨areaIndex (3,4,7),true,(457919/1000000)⟩, ⟨areaIndex (3,4,6),true,(198101/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 86,[12, 342, 4, 61, 34],⟨areaIndex (2,1,7),true,(176973/1000000)⟩⟩, ⟨.polynomial 87,[13, 340, 0, 347, 41],⟨areaIndex (4,1,7),true,(172303/1000000)⟩⟩,
    ⟨.polynomial 73,[12, 344, 356, 0, 36],⟨areaIndex (3,1,7),true,(42609/250000)⟩⟩, ⟨.polynomial 74,[13, 342, 0, 349, 35],⟨areaIndex (4,1,7),true,(178513/1000000)⟩⟩,
    ⟨.polynomial 26,[17, 362, 370, 43, 337],⟨areaIndex (4,8,9),true,(127869/1000000)⟩⟩, ⟨.polynomial 75,[26, 363, 371, 41, 338],⟨areaIndex (6,8,9),true,(12779/125000)⟩⟩,
    ⟨.polynomial 58,[11, 359, 372, 35, 336],⟨areaIndex (5,8,9),true,(13849/62500)⟩⟩, ⟨.polynomial 49,[7, 360, 373, 55, 337],⟨areaIndex (7,8,9),true,(1123/8000)⟩⟩,
    ⟨.polynomial 88,[371, 1, 366, 37, 332],⟨areaIndex (3,8,9),true,(23359/250000)⟩⟩, ⟨.polynomial 59,[61, 367, 375, 60, 277],⟨areaIndex (0,2,9),true,(158503/500000)⟩⟩,
    ⟨.polynomial 27,[62, 1, 376, 25, 278],⟨areaIndex (0,3,9),true,(288213/1000000)⟩⟩, ⟨.polynomial 76,[373, 14, 62, 366, 39],⟨areaIndex (2,4,9),true,(6657/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6657/40000)⟩, ⟨areaIndex (0,3,9),true,(288213/1000000)⟩, ⟨areaIndex (0,2,9),true,(158503/500000)⟩,
    ⟨areaIndex (3,8,9),true,(23359/250000)⟩, ⟨areaIndex (7,8,9),true,(1123/8000)⟩, ⟨areaIndex (5,8,9),true,(13849/62500)⟩,
    ⟨areaIndex (6,8,9),true,(12779/125000)⟩, ⟨areaIndex (4,8,9),true,(127869/1000000)⟩, ⟨areaIndex (4,1,7),true,(178513/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(42609/250000)⟩, ⟨areaIndex (4,1,7),true,(172303/1000000)⟩, ⟨areaIndex (2,1,7),true,(176973/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 89,[374, 5, 370, 27, 49],⟨areaIndex (3,8,9),true,(47183/500000)⟩⟩, ⟨.polynomial 90,[1, 5, 371, 37, 329],⟨areaIndex (2,7,9),true,(330157/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[30, 28, 50, 329, 328, 327, 326],⟨areaIndex (2,6,9),true,(107599/500000)⟩⟩, ⟨.polynomial 77,[40, 7],⟨areaIndex (3,7,8),true,(508399/1000000)⟩⟩,
    ⟨.polynomial 35,[6, 382, 374],⟨areaIndex (0,2,8),true,(251503/500000)⟩⟩, ⟨.polynomial 0,[6, 383, 4],⟨areaIndex (0,3,8),true,(475579/1000000)⟩⟩,
    ⟨.polynomial 51,[389, 20, 364],⟨areaIndex (0,4,7),true,(306747/1000000)⟩⟩, ⟨.polynomial 78,[31, 23, 28],⟨areaIndex (2,4,5),true,(7481/10000)⟩⟩,
    ⟨.polynomial 78,[346, 24, 29],⟨areaIndex (2,4,7),false,(310673/500000)⟩⟩, ⟨.polynomial 78,[347, 33, 25],⟨areaIndex (4,5,7),false,(318121/1000000)⟩⟩,
    ⟨.polynomial 79,[1, 36, 368],⟨areaIndex (2,6,7),false,(67079/200000)⟩⟩, ⟨.polynomial 36,[11, 381, 18],⟨areaIndex (2,4,8),true,(193647/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(193647/500000)⟩, ⟨areaIndex (2,6,7),false,(67079/200000)⟩, ⟨areaIndex (4,5,7),false,(318121/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(310673/500000)⟩, ⟨areaIndex (2,4,5),true,(7481/10000)⟩, ⟨areaIndex (0,4,7),true,(306747/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(475579/1000000)⟩, ⟨areaIndex (0,2,8),true,(251503/500000)⟩, ⟨areaIndex (3,7,8),true,(508399/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(107599/500000)⟩, ⟨areaIndex (2,7,9),true,(330157/1000000)⟩, ⟨areaIndex (3,8,9),true,(47183/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 38,[9, 382, 18],⟨areaIndex (2,6,8),true,(41043/100000)⟩⟩, ⟨.polynomial 91,[11, 383, 17],⟨areaIndex (2,7,8),true,(140883/250000)⟩⟩,
    ⟨.polynomial 39,[36, 380, 35],⟨areaIndex (3,4,5),true,(18021/25000)⟩⟩, ⟨.polynomial 39,[349, 381, 36],⟨areaIndex (3,4,7),false,(152107/250000)⟩⟩,
    ⟨.polynomial 92,[349, 39, 29],⟨areaIndex (3,1,6),false,(119337/200000)⟩⟩, ⟨.polynomial 93,[39, 26, 25],⟨areaIndex (3,4,1),true,(201717/250000)⟩⟩,
    ⟨.polynomial 66,[2, 41, 376],⟨areaIndex (3,6,7),false,(317327/1000000)⟩⟩, ⟨.polynomial 52,[386, 18, 26],⟨areaIndex (3,4,8),true,(63047/200000)⟩⟩,
    ⟨.polynomial 52,[352, 387, 19],⟨areaIndex (4,8,9),false,(76817/500000)⟩⟩, ⟨.polynomial 4,[48, 20, 26],⟨areaIndex (3,5,8),true,(345191/500000)⟩⟩,
    ⟨.polynomial 4,[353, 21, 27],⟨areaIndex (3,5,9),false,(218101/500000)⟩⟩, ⟨.polynomial 53,[381, 42, 373],⟨areaIndex (4,7,8),true,(343299/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(343299/1000000)⟩, ⟨areaIndex (3,5,9),false,(218101/500000)⟩, ⟨areaIndex (3,5,8),true,(345191/500000)⟩,
    ⟨areaIndex (4,8,9),false,(76817/500000)⟩, ⟨areaIndex (3,4,8),true,(63047/200000)⟩, ⟨areaIndex (3,6,7),false,(317327/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(201717/250000)⟩, ⟨areaIndex (3,1,6),false,(119337/200000)⟩, ⟨areaIndex (3,4,7),false,(152107/250000)⟩,
    ⟨areaIndex (3,4,5),true,(18021/25000)⟩, ⟨areaIndex (2,7,8),true,(140883/250000)⟩, ⟨areaIndex (2,6,8),true,(41043/100000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 7,[58, 404, 413, 409, 364],⟨areaIndex (0,2,5),true,(134239/1000000)⟩⟩, ⟨.polynomial 8,[0, 50, 20, 410, 364],⟨areaIndex (0,2,4),true,(498073/1000000)⟩⟩,
    ⟨.polynomial 94,[417, 22, 55, 401, 368],⟨areaIndex (2,3,7),true,(59459/500000)⟩⟩, ⟨.polynomial 11,[45, 7, 21, 12, 358],⟨areaIndex (0,3,4),true,(273813/500000)⟩⟩,
    ⟨.polynomial 13,[360, 5, 395, 6, 13],⟨areaIndex (3,8,9),false,(117279/1000000)⟩⟩, ⟨.polynomial 14,[3, 49, 412, 21, 370],⟨areaIndex (2,4,6),true,(202519/1000000)⟩⟩,
    ⟨.polynomial 69,[4, 6, 23, 18, 314],⟨areaIndex (2,4,7),true,(501307/1000000)⟩⟩, ⟨.polynomial 43,[3, 51, 414, 16, 372],⟨areaIndex (3,4,6),true,(8407/40000)⟩⟩,
    ⟨.polynomial 55,[4, 8, 25, 12, 16],⟨areaIndex (0,4,8),true,(233961/500000)⟩⟩, ⟨.polynomial 55,[5, 9, 26, 13, 317],⟨areaIndex (3,4,7),true,(246249/500000)⟩⟩,
    ⟨.polynomial 55,[318, 18, 27, 14, 6],⟨areaIndex (4,7,8),false,(232837/500000)⟩⟩, ⟨.polynomial 16,[420, 43, 28, 399, 375],⟨areaIndex (4,5,7),true,(9311/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9311/50000)⟩, ⟨areaIndex (4,7,8),false,(232837/500000)⟩, ⟨areaIndex (3,4,7),true,(246249/500000)⟩,
    ⟨areaIndex (0,4,8),true,(233961/500000)⟩, ⟨areaIndex (3,4,6),true,(8407/40000)⟩, ⟨areaIndex (2,4,7),true,(501307/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(202519/1000000)⟩, ⟨areaIndex (3,8,9),false,(117279/1000000)⟩, ⟨areaIndex (0,3,4),true,(273813/500000)⟩,
    ⟨areaIndex (2,3,7),true,(59459/500000)⟩, ⟨areaIndex (0,2,4),true,(498073/1000000)⟩, ⟨areaIndex (0,2,5),true,(134239/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 95,[18, 394, 4, 44, 20],⟨areaIndex (4,1,6),true,(184997/1000000)⟩⟩, ⟨.polynomial 96,[19, 388, 46, 0, 20],⟨areaIndex (4,1,7),true,(178601/1000000)⟩⟩,
    ⟨.polynomial 97,[8, 388, 25, 396, 27],⟨areaIndex (4,6,8),true,(169961/1000000)⟩⟩, ⟨.polynomial 98,[12, 3, 8, 405, 23],⟨areaIndex (2,5,7),true,(113023/1000000)⟩⟩,
    ⟨.polynomial 86,[9, 394, 0, 2, 30],⟨areaIndex (2,1,7),true,(105003/500000)⟩⟩, ⟨.polynomial 87,[10, 392, 0, 399, 30],⟨areaIndex (4,1,7),true,(49309/250000)⟩⟩,
    ⟨.polynomial 99,[11, 392, 28, 400, 7],⟨areaIndex (2,6,7),true,(212659/1000000)⟩⟩, ⟨.polynomial 73,[9, 397, 409, 1, 33],⟨areaIndex (3,1,7),true,(201637/1000000)⟩⟩,
    ⟨.polynomial 74,[10, 395, 0, 402, 25],⟨areaIndex (4,1,7),true,(25429/125000)⟩⟩, ⟨.polynomial 26,[12, 415, 423, 33, 24],⟨areaIndex (0,2,8),true,(517691/1000000)⟩⟩,
    ⟨.polynomial 26,[13, 416, 424, 34, 391],⟨areaIndex (4,8,9),true,(33739/250000)⟩⟩, ⟨.polynomial 100,[421, 0, 417, 414, 18],⟨areaIndex (2,4,9),true,(45191/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(45191/250000)⟩, ⟨areaIndex (4,8,9),true,(33739/250000)⟩, ⟨areaIndex (0,2,8),true,(517691/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(25429/125000)⟩, ⟨areaIndex (3,1,7),true,(201637/1000000)⟩, ⟨areaIndex (2,6,7),true,(212659/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(49309/250000)⟩, ⟨areaIndex (2,1,7),true,(105003/500000)⟩, ⟨areaIndex (2,5,7),true,(113023/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(169961/1000000)⟩, ⟨areaIndex (4,1,7),true,(178601/1000000)⟩, ⟨areaIndex (4,1,6),true,(184997/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 101,[17, 7, 3],⟨areaIndex (2,4,1),true,(182949/200000)⟩⟩, ⟨.polynomial 101,[386, 8, 4],⟨areaIndex (2,4,7),false,(288459/500000)⟩⟩,
    ⟨.polynomial 79,[20, 7, 408],⟨areaIndex (2,4,7),true,(254089/500000)⟩⟩, ⟨.polynomial 79,[1, 8, 409],⟨areaIndex (2,4,6),false,(271259/1000000)⟩⟩,
    ⟨.polynomial 36,[4, 422, 5],⟨areaIndex (2,4,8),true,(5109/12500)⟩⟩, ⟨.polynomial 53,[411, 14, 403],⟨areaIndex (4,7,8),true,(355961/1000000)⟩⟩,
    ⟨.polynomial 102,[443, 1, 8, 5, 389],⟨areaIndex (0,2,4),true,(541749/1000000)⟩⟩, ⟨.polynomial 103,[0, 413, 438, 4, 3],⟨areaIndex (0,4,7),true,(359963/1000000)⟩⟩,
    ⟨.polynomial 69,[1, 2, 0, 3, 6],⟨areaIndex (0,4,8),true,(294639/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(294639/500000)⟩, ⟨areaIndex (0,4,7),true,(359963/1000000)⟩, ⟨areaIndex (0,2,4),true,(541749/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(355961/1000000)⟩, ⟨areaIndex (2,4,8),true,(5109/12500)⟩, ⟨areaIndex (2,4,6),false,(271259/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(254089/500000)⟩, ⟨areaIndex (2,4,7),false,(288459/500000)⟩, ⟨areaIndex (2,4,1),true,(182949/200000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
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
  have hb24 := replay_sound hs hx hrel hb23 areaSteps24_checked
  have hb25 := replay_sound hs hx hrel hb24 areaSteps25_checked
  have hb26 := replay_sound hs hx hrel hb25 areaSteps26_checked
  have hb27 := replay_sound hs hx hrel hb26 areaSteps27_checked
  have hb28 := replay_sound hs hx hrel hb27 areaSteps28_checked
  have hb29 := replay_sound hs hx hrel hb28 areaSteps29_checked
  have hb30 := replay_sound hs hx hrel hb29 areaSteps30_checked
  have hb31 := replay_sound hs hx hrel hb30 areaSteps31_checked
  exact false_of_endpoints (l := 0) (u := 341)
    (index := areaIndex (0,4,8)) (low := (294639/500000)) (high := (578067/1000000)) hb31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
