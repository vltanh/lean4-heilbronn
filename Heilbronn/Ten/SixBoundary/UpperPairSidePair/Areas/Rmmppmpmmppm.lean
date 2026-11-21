module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmpmmppm

/-! Scalar-area row `rmmppmpmmppm` of the six-contact IIRR proof. -/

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


namespace rmmppmpmmppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,1,9),false,(68189700886603/101018387800000)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,1,9) true ((68189700886603/101018387800000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC003 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,0,4,5,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (4,5,9,8) [6] false)

def clause31 : Clause := [(rel31.index facts true).getD []]

def terms32 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply signed_clause hs terms32 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms33 : SignedPoly := [(-5,[(5,9,3)]), (-3,[(5,9,4)]), (-3,[(5,9,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply signed_clause hs terms33 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).1
  change min (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + min (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + min (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) ≤ 11*sarea (W 5) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 5) (W 9) (W 8) ≤ 5*sarea (W 5) (W 9) (W 8) := by
    have hd : 0 < sarea (W 5) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms34 : SignedPoly := [(-5,[(1,8,3)]), (-3,[(1,8,4)]), (11,[(1,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply signed_clause hs terms34 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).1
  change min (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + min (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + min (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) ≤ 11*sarea (W 1) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel35 : Relation := (.fan (0,2,8) 9)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (0,4,5) 6)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.fan (2,4,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (2,1,8) 9)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.fan (2,7,8) 9)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (3,4,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (3,5,1) 7)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (3,5,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (3,1,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (3,6,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (3,7,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (4,1,8) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨1,0,4,8,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨1,0,5,8,9⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨1,2,3,7,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨1,4,6,7,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨9,2,3,4,1⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨9,3,5,1,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.fan (0,3,8) 9)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.fan (2,4,1) 7)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.fan (4,5,8) 6)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.fan (4,1,7) 6)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨0,4,1,7,8⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨3,2,5,1,9⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨4,0,1,7,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨5,0,2,4,7⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨8,0,2,7,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨8,0,3,1,6⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def terms85 : SignedPoly := [(-5,[(5,8,3)]), (-3,[(5,8,4)]), (11,[(5,8,9)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply signed_clause hs terms85 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).1
  change min (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + min (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + min (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) ≤ 11*sarea (W 5) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel86 : Relation := (.fan (2,5,1) 7)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.fan (2,5,8) 9)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.fan (3,4,1) 7)

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.fan (4,5,7) 6)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.plucker ⟨2,0,1,7,8⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨1,3,4,8,9⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨7,0,2,4,8⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨8,3,4,5,7⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.fan (2,1,8) 7)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.fan (3,1,8) 7)

def clause103 : Clause := [(rel103.index facts false).getD []]

def rel104 : Relation := (.fan (3,1,9) 7)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.plucker ⟨4,0,5,8,9⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨4,2,1,7,8⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨8,0,2,4,5⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.plucker ⟨8,0,2,5,7⟩)

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause118 : Clause := [(rel118.index facts false).getD []]

def rel119 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.plucker ⟨8,2,3,1,9⟩)

def clause121 : Clause := [(rel121.index facts false).getD []]

def rel122 : Relation := (.plucker ⟨8,4,5,7,9⟩)

def clause122 : Clause := [(rel122.index facts false).getD []]

def rel123 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause124 : Clause := [(rel124.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124]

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
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel),
    clause32_holds p hs,
    clause33_holds p hs,
    clause34_holds p hs,
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    clause85_holds p hs,
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 false (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 false (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 false (by decide) (by decide +kernel),
    equation_clause hs rel122 false (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[16, 53, 29],⟨areaIndex (0,4,7),false,(223233/500000)⟩⟩, ⟨.polynomial 0,[17, 59, 54],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 1,[17, 56, 55],⟨areaIndex (5,1,7),false,(12727/40000)⟩⟩, ⟨.polynomial 2,[69, 62, 68, 66, 23],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 3,[69, 61, 68, 63, 17],⟨areaIndex (0,2,4),true,(247139/1000000)⟩⟩, ⟨.polynomial 4,[65, 58, 64, 59, 20],⟨areaIndex (0,4,7),true,(179479/1000000)⟩⟩,
    ⟨.polynomial 5,[72, 45, 2, 56, 24],⟨areaIndex (2,3,1),true,(5413/40000)⟩⟩, ⟨.polynomial 6,[3, 49, 68, 50, 14],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩,
    ⟨.polynomial 7,[51, 44, 49, 47, 17],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 8,[4, 38, 3, 57, 25],⟨areaIndex (2,4,7),true,(23643/100000)⟩⟩,
    ⟨.polynomial 9,[2, 39, 4, 53, 26],⟨areaIndex (3,4,7),true,(6189/25000)⟩⟩, ⟨.polynomial 10,[3, 39, 70, 53, 21],⟨areaIndex (0,4,8),true,(281423/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(281423/1000000)⟩, ⟨areaIndex (3,4,7),true,(6189/25000)⟩, ⟨areaIndex (2,4,7),true,(23643/100000)⟩,
    ⟨areaIndex (3,1,9),true,(75709/200000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩, ⟨areaIndex (2,3,1),true,(5413/40000)⟩,
    ⟨areaIndex (0,4,7),true,(179479/1000000)⟩, ⟨areaIndex (0,2,4),true,(247139/1000000)⟩, ⟨areaIndex (0,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (5,1,7),false,(12727/40000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,4,7),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[71, 44, 0, 47, 29],⟨areaIndex (4,1,8),true,(58071/200000)⟩⟩, ⟨.polynomial 12,[72, 39, 7, 43, 11],⟨areaIndex (0,4,6),true,(128439/1000000)⟩⟩,
    ⟨.polynomial 13,[57, 40, 3, 44, 12],⟨areaIndex (3,4,6),true,(2769/20000)⟩⟩, ⟨.polynomial 14,[80, 58, 74, 8, 27],⟨areaIndex (0,3,1),true,(4/25)⟩⟩,
    ⟨.polynomial 15,[0, 45, 75, 56, 26],⟨areaIndex (0,1,7),true,(56547/500000)⟩⟩, ⟨.polynomial 16,[1, 4, 76, 56, 27],⟨areaIndex (0,1,8),true,(547017/1000000)⟩⟩,
    ⟨.polynomial 17,[2, 45, 77, 9, 28],⟨areaIndex (0,1,9),true,(79591/250000)⟩⟩, ⟨.polynomial 18,[75, 6, 1, 54, 35],⟨areaIndex (5,1,8),true,(40283/250000)⟩⟩,
    ⟨.polynomial 19,[76, 47, 1, 55, 36],⟨areaIndex (5,1,9),true,(1641/12500)⟩⟩, ⟨.polynomial 20,[83, 54, 75, 10, 20],⟨areaIndex (3,5,7),true,(109683/1000000)⟩⟩,
    ⟨.polynomial 21,[76, 51, 5, 55, 19],⟨areaIndex (0,4,7),true,(90359/500000)⟩⟩, ⟨.polynomial 21,[77, 52, 6, 56, 22],⟨areaIndex (5,1,7),true,(128789/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(128789/1000000)⟩, ⟨areaIndex (0,4,7),true,(90359/500000)⟩, ⟨areaIndex (3,5,7),true,(109683/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(1641/12500)⟩, ⟨areaIndex (5,1,8),true,(40283/250000)⟩, ⟨areaIndex (0,1,9),true,(79591/250000)⟩,
    ⟨areaIndex (0,1,8),true,(547017/1000000)⟩, ⟨areaIndex (0,1,7),true,(56547/500000)⟩, ⟨areaIndex (0,3,1),true,(4/25)⟩,
    ⟨areaIndex (3,4,6),true,(2769/20000)⟩, ⟨areaIndex (0,4,6),true,(128439/1000000)⟩, ⟨areaIndex (4,1,8),true,(58071/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[12, 68, 76, 71, 28],⟨areaIndex (0,2,8),true,(336253/1000000)⟩⟩, ⟨.polynomial 23,[86, 12, 7, 67, 32],⟨areaIndex (0,4,8),true,(291983/1000000)⟩⟩,
    ⟨.polynomial 24,[8, 62, 78, 65, 44],⟨areaIndex (1,8,9),true,(13081/62500)⟩⟩, ⟨.polynomial 25,[69, 7, 66, 59, 35],⟨areaIndex (4,1,8),true,(317199/1000000)⟩⟩,
    ⟨.polynomial 26,[70, 1, 64, 0, 35],⟨areaIndex (4,8,9),true,(109847/1000000)⟩⟩, ⟨.polynomial 27,[68, 53, 67, 9, 37],⟨areaIndex (1,6,8),true,(145579/1000000)⟩⟩,
    ⟨.polynomial 28,[79, 1, 74, 71, 36],⟨areaIndex (2,4,9),true,(30427/250000)⟩⟩, ⟨.polynomial 29,[62, 4, 2, 10, 36],⟨areaIndex (5,8,9),true,(107869/1000000)⟩⟩,
    ⟨.polynomial 30,[41],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 31,[37],⟨areaIndex (4,5,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[100, 29, 9, 37, 36, 35, 34],⟨areaIndex (0,2,9),true,(201379/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[19, 94, 17, 38, 37, 36, 35],⟨areaIndex (0,1,9),true,(205593/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(205593/500000)⟩, ⟨areaIndex (0,2,9),true,(201379/1000000)⟩, ⟨areaIndex (4,5,9),true,(147/500)⟩,
    ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (5,8,9),true,(107869/1000000)⟩, ⟨areaIndex (2,4,9),true,(30427/250000)⟩,
    ⟨areaIndex (1,6,8),true,(145579/1000000)⟩, ⟨areaIndex (4,8,9),true,(109847/1000000)⟩, ⟨areaIndex (4,1,8),true,(317199/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(13081/62500)⟩, ⟨areaIndex (0,4,8),true,(291983/1000000)⟩, ⟨areaIndex (0,2,8),true,(336253/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[10, 88],⟨areaIndex (0,3,8),true,(379789/1000000)⟩⟩, ⟨.polynomial 32,[55, 89],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[31, 86, 84, 41, 40, 39, 38],⟨areaIndex (2,1,9),true,(55007/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[90, 29, 84, 42, 41, 40, 39],⟨areaIndex (2,7,9),true,(45711/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[25, 78, 43, 42, 41, 40],⟨areaIndex (3,6,9),true,(2277/20000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[30, 78, 44, 43, 42, 41],⟨areaIndex (3,7,9),true,(143607/1000000)⟩⟩,
    ⟨.polynomial 33,[8, 10],⟨areaIndex (3,5,9),true,(241121/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[50, 15, 46, 45, 44, 43],⟨areaIndex (1,8,9),false,(27719/100000)⟩⟩,
    ⟨.polynomial 34,[51, 17],⟨areaIndex (4,1,8),false,(566143/1000000)⟩⟩, ⟨.polynomial 35,[10, 97, 89],⟨areaIndex (0,2,8),true,(387379/1000000)⟩⟩,
    ⟨.polynomial 36,[32, 101, 80],⟨areaIndex (0,4,5),true,(314439/1000000)⟩⟩, ⟨.polynomial 0,[63, 30, 76],⟨areaIndex (0,4,7),false,(106593/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(106593/250000)⟩, ⟨areaIndex (0,4,5),true,(314439/1000000)⟩, ⟨areaIndex (0,2,8),true,(387379/1000000)⟩,
    ⟨areaIndex (4,1,8),false,(566143/1000000)⟩, ⟨areaIndex (1,8,9),false,(27719/100000)⟩, ⟨areaIndex (3,5,9),true,(241121/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(143607/1000000)⟩, ⟨areaIndex (3,6,9),true,(2277/20000)⟩, ⟨areaIndex (2,7,9),true,(45711/250000)⟩,
    ⟨areaIndex (2,1,9),true,(55007/125000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩, ⟨areaIndex (0,3,8),true,(379789/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 0,[64, 25, 31],⟨areaIndex (4,1,7),false,(262327/500000)⟩⟩, ⟨.polynomial 1,[103, 32, 25],⟨areaIndex (0,5,1),true,(334883/1000000)⟩⟩,
    ⟨.polynomial 37,[19, 94, 21],⟨areaIndex (2,4,8),true,(64911/200000)⟩⟩, ⟨.polynomial 38,[12, 95, 24],⟨areaIndex (2,1,8),true,(46397/62500)⟩⟩,
    ⟨.polynomial 39,[12, 96, 73],⟨areaIndex (2,7,8),true,(92211/250000)⟩⟩, ⟨.polynomial 40,[94, 89, 24],⟨areaIndex (3,4,8),true,(295847/1000000)⟩⟩,
    ⟨.polynomial 41,[32, 94, 30],⟨areaIndex (3,5,1),true,(20717/62500)⟩⟩, ⟨.polynomial 42,[12, 91, 23],⟨areaIndex (3,5,8),true,(44199/100000)⟩⟩,
    ⟨.polynomial 43,[63, 92, 29],⟨areaIndex (3,1,9),false,(497841/1000000)⟩⟩, ⟨.polynomial 44,[16, 93, 79],⟨areaIndex (3,6,8),true,(5997/20000)⟩⟩,
    ⟨.polynomial 45,[16, 94, 79],⟨areaIndex (3,7,8),true,(329607/1000000)⟩⟩, ⟨.polynomial 46,[89, 84, 29],⟨areaIndex (4,1,8),true,(331579/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(331579/1000000)⟩, ⟨areaIndex (3,7,8),true,(329607/1000000)⟩, ⟨areaIndex (3,6,8),true,(5997/20000)⟩,
    ⟨areaIndex (3,1,9),false,(497841/1000000)⟩, ⟨areaIndex (3,5,8),true,(44199/100000)⟩, ⟨areaIndex (3,5,1),true,(20717/62500)⟩,
    ⟨areaIndex (3,4,8),true,(295847/1000000)⟩, ⟨areaIndex (2,7,8),true,(92211/250000)⟩, ⟨areaIndex (2,1,8),true,(46397/62500)⟩,
    ⟨areaIndex (2,4,8),true,(64911/200000)⟩, ⟨areaIndex (0,5,1),true,(334883/1000000)⟩, ⟨areaIndex (4,1,7),false,(262327/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 3,[125, 34, 14, 119, 73],⟨areaIndex (0,2,4),true,(180823/500000)⟩⟩, ⟨.polynomial 4,[14, 44, 120, 115, 76],⟨areaIndex (0,4,7),true,(49637/250000)⟩⟩,
    ⟨.polynomial 5,[128, 101, 46, 112, 80],⟨areaIndex (2,3,1),true,(72013/500000)⟩⟩, ⟨.polynomial 6,[47, 9, 26, 106, 70],⟨areaIndex (0,3,4),true,(38857/100000)⟩⟩,
    ⟨.polynomial 47,[48, 8, 27, 9, 71],⟨areaIndex (0,3,5),true,(245717/1000000)⟩⟩, ⟨.polynomial 8,[4, 94, 3, 113, 81],⟨areaIndex (2,4,7),true,(18227/62500)⟩⟩,
    ⟨.polynomial 48,[5, 6, 125, 15, 78],⟨areaIndex (0,4,8),true,(87129/250000)⟩⟩, ⟨.polynomial 9,[3, 96, 5, 110, 83],⟨areaIndex (3,4,7),true,(30081/100000)⟩⟩,
    ⟨.polynomial 11,[127, 100, 1, 103, 23],⟨areaIndex (0,4,5),true,(399259/1000000)⟩⟩, ⟨.polynomial 12,[128, 95, 7, 99, 20],⟨areaIndex (0,4,6),true,(39553/250000)⟩⟩,
    ⟨.polynomial 49,[0, 10, 3, 100, 86],⟨areaIndex (4,6,8),true,(6481/62500)⟩⟩, ⟨.polynomial 13,[114, 97, 3, 101, 22],⟨areaIndex (3,4,6),true,(176339/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(176339/1000000)⟩, ⟨areaIndex (4,6,8),true,(6481/62500)⟩, ⟨areaIndex (0,4,6),true,(39553/250000)⟩,
    ⟨areaIndex (0,4,5),true,(399259/1000000)⟩, ⟨areaIndex (3,4,7),true,(30081/100000)⟩, ⟨areaIndex (0,4,8),true,(87129/250000)⟩,
    ⟨areaIndex (2,4,7),true,(18227/62500)⟩, ⟨areaIndex (0,3,5),true,(245717/1000000)⟩, ⟨areaIndex (0,3,4),true,(38857/100000)⟩,
    ⟨areaIndex (2,3,1),true,(72013/500000)⟩, ⟨areaIndex (0,4,7),true,(49637/250000)⟩, ⟨areaIndex (0,2,4),true,(180823/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 50,[7, 105, 126, 39, 89],⟨areaIndex (3,5,7),true,(17509/125000)⟩⟩, ⟨.polynomial 14,[138, 116, 132, 10, 85],⟨areaIndex (0,3,1),true,(166097/1000000)⟩⟩,
    ⟨.polynomial 15,[0, 103, 133, 114, 84],⟨areaIndex (0,1,7),true,(14357/125000)⟩⟩, ⟨.polynomial 16,[1, 15, 134, 114, 85],⟨areaIndex (0,1,8),true,(555943/1000000)⟩⟩,
    ⟨.polynomial 18,[26, 16, 0, 111, 92],⟨areaIndex (5,1,8),true,(99419/500000)⟩⟩, ⟨.polynomial 51,[136, 50, 41, 17, 90],⟨areaIndex (4,1,9),true,(21503/62500)⟩⟩,
    ⟨.polynomial 52,[28, 51, 42, 1, 91],⟨areaIndex (5,1,9),true,(23191/125000)⟩⟩, ⟨.polynomial 53,[16, 102, 40, 119, 22],⟨areaIndex (2,1,7),true,(10911/100000)⟩⟩,
    ⟨.polynomial 54,[120, 53, 119, 103, 23],⟨areaIndex (1,7,8),true,(168741/1000000)⟩⟩, ⟨.polynomial 55,[111, 0, 110, 51, 36],⟨areaIndex (1,6,7),true,(99461/1000000)⟩⟩,
    ⟨.polynomial 21,[136, 111, 7, 115, 34],⟨areaIndex (5,1,7),true,(34003/250000)⟩⟩, ⟨.polynomial 23,[46, 23, 7, 29, 90],⟨areaIndex (0,4,8),true,(362943/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(362943/1000000)⟩, ⟨areaIndex (5,1,7),true,(34003/250000)⟩, ⟨areaIndex (1,6,7),true,(99461/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(168741/1000000)⟩, ⟨areaIndex (2,1,7),true,(10911/100000)⟩, ⟨areaIndex (5,1,9),true,(23191/125000)⟩,
    ⟨areaIndex (4,1,9),true,(21503/62500)⟩, ⟨areaIndex (5,1,8),true,(99419/500000)⟩, ⟨areaIndex (0,1,8),true,(555943/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(14357/125000)⟩, ⟨areaIndex (0,3,1),true,(166097/1000000)⟩, ⟨areaIndex (3,5,7),true,(17509/125000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 56,[0, 120, 136, 30, 88],⟨areaIndex (0,3,8),true,(197637/500000)⟩⟩, ⟨.polynomial 57,[0, 8, 9, 29, 92],⟨areaIndex (0,5,8),true,(202663/500000)⟩⟩,
    ⟨.polynomial 24,[10, 122, 138, 125, 104],⟨areaIndex (1,8,9),true,(105401/500000)⟩⟩, ⟨.polynomial 25,[33, 10, 126, 119, 95],⟨areaIndex (4,1,8),true,(335639/1000000)⟩⟩,
    ⟨.polynomial 26,[34, 1, 124, 0, 95],⟨areaIndex (4,8,9),true,(58477/500000)⟩⟩, ⟨.polynomial 27,[128, 113, 31, 12, 97],⟨areaIndex (1,6,8),true,(165077/1000000)⟩⟩,
    ⟨.polynomial 58,[32, 3, 126, 0, 97],⟨areaIndex (6,8,9),true,(12273/125000)⟩⟩, ⟨.polynomial 59,[123, 4, 2, 14, 46],⟨areaIndex (5,8,9),true,(144961/1000000)⟩⟩,
    ⟨.polynomial 60,[56, 136, 144, 53, 48],⟨areaIndex (0,2,9),true,(357/1250)⟩⟩, ⟨.polynomial 61,[57, 129, 145, 84, 49],⟨areaIndex (0,3,9),true,(132481/500000)⟩⟩,
    ⟨.polynomial 62,[143, 16, 55, 135, 37],⟨areaIndex (2,4,9),true,(5859/40000)⟩⟩, ⟨.polynomial 63,[136, 3, 131, 61, 99],⟨areaIndex (3,5,9),true,(16461/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(16461/62500)⟩, ⟨areaIndex (2,4,9),true,(5859/40000)⟩, ⟨areaIndex (0,3,9),true,(132481/500000)⟩,
    ⟨areaIndex (0,2,9),true,(357/1250)⟩, ⟨areaIndex (5,8,9),true,(144961/1000000)⟩, ⟨areaIndex (6,8,9),true,(12273/125000)⟩,
    ⟨areaIndex (1,6,8),true,(165077/1000000)⟩, ⟨areaIndex (4,8,9),true,(58477/500000)⟩, ⟨areaIndex (4,1,8),true,(335639/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(105401/500000)⟩, ⟨areaIndex (0,5,8),true,(202663/500000)⟩, ⟨areaIndex (0,3,8),true,(197637/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 64,[0, 9, 132, 17, 39],⟨areaIndex (5,8,9),true,(146179/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[23, 156, 21, 100, 99, 98, 97],⟨areaIndex (0,1,9),true,(52049/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[35, 146, 46, 101, 100, 99, 98],⟨areaIndex (2,1,9),true,(228599/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[150, 33, 46, 102, 101, 100, 99],⟨areaIndex (2,7,9),true,(111201/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[28, 42, 103, 102, 101, 100],⟨areaIndex (3,6,9),true,(129869/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[33, 42, 104, 103, 102, 101],⟨areaIndex (3,7,9),true,(171931/1000000)⟩⟩,
    ⟨.polynomial 33,[68, 5],⟨areaIndex (3,5,9),true,(264107/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[110, 15, 106, 105, 104, 103],⟨areaIndex (1,8,9),false,(272161/1000000)⟩⟩,
    ⟨.polynomial 34,[111, 17],⟨areaIndex (4,1,8),false,(560621/1000000)⟩⟩, ⟨.polynomial 35,[12, 157, 149],⟨areaIndex (0,2,8),true,(1179/2500)⟩⟩,
    ⟨.polynomial 65,[12, 158, 142],⟨areaIndex (0,3,8),true,(225481/500000)⟩⟩, ⟨.polynomial 0,[123, 32, 136],⟨areaIndex (0,4,7),false,(42461/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(42461/100000)⟩, ⟨areaIndex (0,3,8),true,(225481/500000)⟩, ⟨areaIndex (0,2,8),true,(1179/2500)⟩,
    ⟨areaIndex (4,1,8),false,(560621/1000000)⟩, ⟨areaIndex (1,8,9),false,(272161/1000000)⟩, ⟨areaIndex (3,5,9),true,(264107/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(171931/1000000)⟩, ⟨areaIndex (3,6,9),true,(129869/1000000)⟩, ⟨areaIndex (2,7,9),true,(111201/500000)⟩,
    ⟨areaIndex (2,1,9),true,(228599/500000)⟩, ⟨areaIndex (0,1,9),true,(52049/125000)⟩, ⟨areaIndex (5,8,9),true,(146179/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 0,[124, 46, 33],⟨areaIndex (4,1,7),false,(252531/500000)⟩⟩, ⟨.polynomial 1,[163, 34, 26],⟨areaIndex (0,5,1),true,(85967/250000)⟩⟩,
    ⟨.polynomial 66,[122, 30, 139],⟨areaIndex (2,4,7),false,(301123/500000)⟩⟩, ⟨.polynomial 37,[16, 155, 22],⟨areaIndex (2,4,8),true,(356429/1000000)⟩⟩,
    ⟨.polynomial 38,[13, 156, 25],⟨areaIndex (2,1,8),true,(761/1000)⟩⟩, ⟨.polynomial 39,[13, 157, 134],⟨areaIndex (2,7,8),true,(204201/500000)⟩⟩,
    ⟨.polynomial 40,[155, 150, 25],⟨areaIndex (3,4,8),true,(151477/500000)⟩⟩, ⟨.polynomial 41,[42, 155, 32],⟨areaIndex (3,5,1),true,(92271/250000)⟩⟩,
    ⟨.polynomial 42,[13, 152, 19],⟨areaIndex (3,5,8),true,(251643/500000)⟩⟩, ⟨.polynomial 43,[124, 153, 30],⟨areaIndex (3,1,9),false,(99267/200000)⟩⟩,
    ⟨.polynomial 44,[17, 154, 27],⟨areaIndex (3,6,8),true,(321053/1000000)⟩⟩, ⟨.polynomial 45,[17, 155, 140],⟨areaIndex (3,7,8),true,(357931/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(357931/1000000)⟩, ⟨areaIndex (3,6,8),true,(321053/1000000)⟩, ⟨areaIndex (3,1,9),false,(99267/200000)⟩,
    ⟨areaIndex (3,5,8),true,(251643/500000)⟩, ⟨areaIndex (3,5,1),true,(92271/250000)⟩, ⟨areaIndex (3,4,8),true,(151477/500000)⟩,
    ⟨areaIndex (2,7,8),true,(204201/500000)⟩, ⟨areaIndex (2,1,8),true,(761/1000)⟩, ⟨areaIndex (2,4,8),true,(356429/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(301123/500000)⟩, ⟨areaIndex (0,5,1),true,(85967/250000)⟩, ⟨areaIndex (4,1,7),false,(252531/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 67,[154, 49, 144],⟨areaIndex (4,5,8),true,(9053/31250)⟩⟩, ⟨.polynomial 68,[151, 147, 39],⟨areaIndex (4,1,7),true,(285461/1000000)⟩⟩,
    ⟨.polynomial 46,[152, 51, 32],⟨areaIndex (4,1,8),true,(361773/1000000)⟩⟩, ⟨.polynomial 3,[188, 39, 17, 182, 136],⟨areaIndex (0,2,4),true,(441123/1000000)⟩⟩,
    ⟨.polynomial 69,[189, 38, 18, 14, 137],⟨areaIndex (0,2,5),true,(7631/31250)⟩⟩, ⟨.polynomial 70,[51, 41, 18, 184, 138],⟨areaIndex (0,3,4),true,(456037/1000000)⟩⟩,
    ⟨.polynomial 4,[57, 51, 185, 180, 141],⟨areaIndex (0,4,7),true,(21897/100000)⟩⟩, ⟨.polynomial 71,[0, 51, 43, 52, 143],⟨areaIndex (0,7,8),true,(199667/1000000)⟩⟩,
    ⟨.polynomial 5,[194, 167, 54, 178, 146],⟨areaIndex (2,3,1),true,(72527/500000)⟩⟩, ⟨.polynomial 47,[55, 12, 22, 13, 136],⟨areaIndex (0,3,5),true,(312493/1000000)⟩⟩,
    ⟨.polynomial 72,[1, 27, 179, 14, 12],⟨areaIndex (2,3,5),true,(146341/1000000)⟩⟩, ⟨.polynomial 73,[7, 10, 62, 19, 93],⟨areaIndex (2,4,5),true,(93449/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(93449/200000)⟩, ⟨areaIndex (2,3,5),true,(146341/1000000)⟩, ⟨areaIndex (0,3,5),true,(312493/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(72527/500000)⟩, ⟨areaIndex (0,7,8),true,(199667/1000000)⟩, ⟨areaIndex (0,4,7),true,(21897/100000)⟩,
    ⟨areaIndex (0,3,4),true,(456037/1000000)⟩, ⟨areaIndex (0,2,5),true,(7631/31250)⟩, ⟨areaIndex (0,2,4),true,(441123/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(361773/1000000)⟩, ⟨areaIndex (4,1,7),true,(285461/1000000)⟩, ⟨areaIndex (4,5,8),true,(9053/31250)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 8,[8, 10, 5, 180, 148],⟨areaIndex (2,4,7),true,(339523/1000000)⟩⟩, ⟨.polynomial 48,[9, 10, 192, 21, 145],⟨areaIndex (0,4,8),true,(41091/100000)⟩⟩,
    ⟨.polynomial 48,[10, 11, 193, 22, 96],⟨areaIndex (2,4,1),true,(35199/50000)⟩⟩, ⟨.polynomial 74,[9, 14, 66, 20, 97],⟨areaIndex (3,4,5),true,(87557/200000)⟩⟩,
    ⟨.polynomial 9,[10, 14, 9, 179, 152],⟨areaIndex (3,4,7),true,(13789/40000)⟩⟩, ⟨.polynomial 11,[196, 16, 3, 172, 32],⟨areaIndex (0,4,5),true,(426783/1000000)⟩⟩,
    ⟨.polynomial 12,[197, 164, 11, 168, 29],⟨areaIndex (0,4,6),true,(16811/100000)⟩⟩, ⟨.polynomial 49,[0, 16, 5, 169, 155],⟨areaIndex (4,6,8),true,(120997/1000000)⟩⟩,
    ⟨.polynomial 75,[13, 17, 6, 18, 156],⟨areaIndex (4,7,8),true,(240103/1000000)⟩⟩, ⟨.polynomial 13,[184, 167, 4, 171, 32],⟨areaIndex (3,4,6),true,(95633/500000)⟩⟩,
    ⟨.polynomial 76,[17, 175, 196, 10, 159],⟨areaIndex (2,5,7),true,(73701/500000)⟩⟩, ⟨.polynomial 50,[13, 176, 197, 7, 160],⟨areaIndex (3,5,7),true,(42239/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(42239/250000)⟩, ⟨areaIndex (2,5,7),true,(73701/500000)⟩, ⟨areaIndex (3,4,6),true,(95633/500000)⟩,
    ⟨areaIndex (4,7,8),true,(240103/1000000)⟩, ⟨areaIndex (4,6,8),true,(120997/1000000)⟩, ⟨areaIndex (0,4,6),true,(16811/100000)⟩,
    ⟨areaIndex (0,4,5),true,(426783/1000000)⟩, ⟨areaIndex (3,4,7),true,(13789/40000)⟩, ⟨areaIndex (3,4,5),true,(87557/200000)⟩,
    ⟨areaIndex (2,4,1),true,(35199/50000)⟩, ⟨areaIndex (0,4,8),true,(41091/100000)⟩, ⟨areaIndex (2,4,7),true,(339523/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 14,[209, 187, 203, 15, 156],⟨areaIndex (0,3,1),true,(83409/500000)⟩⟩, ⟨.polynomial 77,[210, 22, 204, 32, 157],⟨areaIndex (0,1,8),true,(567249/1000000)⟩⟩,
    ⟨.polynomial 15,[1, 24, 205, 186, 156],⟨areaIndex (0,1,7),true,(116181/1000000)⟩⟩, ⟨.polynomial 18,[37, 24, 1, 182, 163],⟨areaIndex (5,1,8),true,(216449/1000000)⟩⟩,
    ⟨.polynomial 51,[207, 61, 50, 25, 161],⟨areaIndex (4,1,9),true,(72559/200000)⟩⟩, ⟨.polynomial 78,[20, 68, 36, 189, 156],⟨areaIndex (2,1,7),true,(119041/1000000)⟩⟩,
    ⟨.polynomial 54,[190, 63, 189, 173, 32],⟨areaIndex (1,7,8),true,(33907/200000)⟩⟩, ⟨.polynomial 55,[181, 0, 29, 61, 46],⟨areaIndex (1,6,7),true,(56089/500000)⟩⟩,
    ⟨.polynomial 21,[206, 30, 5, 185, 44],⟨areaIndex (5,1,7),true,(69431/500000)⟩⟩, ⟨.polynomial 79,[10, 12, 39, 186, 42],⟨areaIndex (5,7,8),true,(61991/250000)⟩⟩,
    ⟨.polynomial 80,[26, 198, 206, 40, 173],⟨areaIndex (7,8,9),true,(19191/200000)⟩⟩, ⟨.polynomial 23,[48, 32, 9, 40, 162],⟨areaIndex (0,4,8),true,(418673/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(418673/1000000)⟩, ⟨areaIndex (7,8,9),true,(19191/200000)⟩, ⟨areaIndex (5,7,8),true,(61991/250000)⟩,
    ⟨areaIndex (5,1,7),true,(69431/500000)⟩, ⟨areaIndex (1,6,7),true,(56089/500000)⟩, ⟨areaIndex (1,7,8),true,(33907/200000)⟩,
    ⟨areaIndex (2,1,7),true,(119041/1000000)⟩, ⟨areaIndex (4,1,9),true,(72559/200000)⟩, ⟨areaIndex (5,1,8),true,(216449/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(116181/1000000)⟩, ⟨areaIndex (0,1,8),true,(567249/1000000)⟩, ⟨areaIndex (0,3,1),true,(83409/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 57,[49, 8, 10, 39, 163],⟨areaIndex (0,5,8),true,(478791/1000000)⟩⟩, ⟨.polynomial 81,[0, 193, 209, 40, 175],⟨areaIndex (5,8,9),true,(82813/500000)⟩⟩,
    ⟨.polynomial 82,[51, 68, 12, 39, 165],⟨areaIndex (0,6,8),true,(64129/200000)⟩⟩, ⟨.polynomial 24,[13, 195, 211, 198, 177],⟨areaIndex (1,8,9),true,(53177/250000)⟩⟩,
    ⟨.polynomial 83,[1, 196, 212, 41, 178],⟨areaIndex (6,8,9),true,(54111/500000)⟩⟩, ⟨.polynomial 84,[49, 3, 205, 40, 165],⟨areaIndex (2,5,8),true,(554681/1000000)⟩⟩,
    ⟨.polynomial 25,[170, 57, 47, 14, 201],⟨areaIndex (4,5,8),false,(513109/1000000)⟩⟩, ⟨.polynomial 26,[48, 3, 199, 40, 170],⟨areaIndex (4,8,9),true,(61293/500000)⟩⟩,
    ⟨.polynomial 27,[203, 188, 45, 16, 172],⟨areaIndex (1,6,8),true,(891/5000)⟩⟩, ⟨.polynomial 60,[67, 209, 217, 66, 61],⟨areaIndex (0,2,9),true,(149257/500000)⟩⟩,
    ⟨.polynomial 61,[68, 202, 218, 157, 62],⟨areaIndex (0,3,9),true,(271637/1000000)⟩⟩, ⟨.polynomial 62,[216, 18, 68, 208, 49],⟨areaIndex (2,4,9),true,(38411/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38411/250000)⟩, ⟨areaIndex (0,3,9),true,(271637/1000000)⟩, ⟨areaIndex (0,2,9),true,(149257/500000)⟩,
    ⟨areaIndex (1,6,8),true,(891/5000)⟩, ⟨areaIndex (4,8,9),true,(61293/500000)⟩, ⟨areaIndex (4,5,8),false,(513109/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(554681/1000000)⟩, ⟨areaIndex (6,8,9),true,(54111/500000)⟩, ⟨areaIndex (1,8,9),true,(53177/250000)⟩,
    ⟨areaIndex (0,6,8),true,(64129/200000)⟩, ⟨areaIndex (5,8,9),true,(82813/500000)⟩, ⟨areaIndex (0,5,8),true,(478791/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 63,[209, 10, 204, 134, 172],⟨areaIndex (3,5,9),true,(11031/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[24, 228, 23, 172, 171, 170, 169],⟨areaIndex (0,1,9),true,(419803/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[39, 38, 8, 173, 172, 171, 170],⟨areaIndex (2,5,9),true,(13809/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[42, 36, 58, 174, 173, 172, 171],⟨areaIndex (2,1,9),true,(465473/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[223, 39, 58, 175, 174, 173, 172],⟨areaIndex (2,7,9),true,(61563/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[31, 54, 176, 175, 174, 173],⟨areaIndex (3,6,9),true,(139723/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[37, 54, 177, 176, 175, 174],⟨areaIndex (3,7,9),true,(191633/1000000)⟩⟩, ⟨.polynomial 85,[54, 17],⟨areaIndex (3,5,8),true,(269097/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[183, 53, 179, 178, 177, 176],⟨areaIndex (1,8,9),false,(132517/500000)⟩⟩, ⟨.polynomial 34,[184, 17],⟨areaIndex (4,1,8),false,(17301/31250)⟩⟩,
    ⟨.polynomial 35,[12, 230, 222],⟨areaIndex (0,2,8),true,(242257/500000)⟩⟩, ⟨.polynomial 65,[12, 231, 215],⟨areaIndex (0,3,8),true,(457637/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(457637/1000000)⟩, ⟨areaIndex (0,2,8),true,(242257/500000)⟩, ⟨areaIndex (4,1,8),false,(17301/31250)⟩,
    ⟨areaIndex (1,8,9),false,(132517/500000)⟩, ⟨areaIndex (3,5,8),true,(269097/500000)⟩, ⟨areaIndex (3,7,9),true,(191633/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(139723/1000000)⟩, ⟨areaIndex (2,7,9),true,(61563/250000)⟩, ⟨areaIndex (2,1,9),true,(465473/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(13809/40000)⟩, ⟨areaIndex (0,1,9),true,(419803/1000000)⟩, ⟨areaIndex (3,5,9),true,(11031/40000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 0,[196, 33, 58],⟨areaIndex (0,4,7),false,(52103/125000)⟩⟩, ⟨.polynomial 0,[197, 54, 34],⟨areaIndex (4,1,7),false,(96663/200000)⟩⟩,
    ⟨.polynomial 66,[49, 32, 60],⟨areaIndex (2,4,1),true,(29761/40000)⟩⟩, ⟨.polynomial 66,[195, 33, 61],⟨areaIndex (2,4,7),false,(292927/500000)⟩⟩,
    ⟨.polynomial 37,[16, 228, 20],⟨areaIndex (2,4,8),true,(36923/100000)⟩⟩, ⟨.polynomial 86,[42, 35, 32],⟨areaIndex (2,5,1),true,(81061/200000)⟩⟩,
    ⟨.polynomial 87,[15, 230, 28],⟨areaIndex (2,5,8),true,(603851/1000000)⟩⟩, ⟨.polynomial 38,[15, 231, 27],⟨areaIndex (2,1,8),true,(771181/1000000)⟩⟩,
    ⟨.polynomial 39,[15, 232, 33],⟨areaIndex (2,7,8),true,(435207/1000000)⟩⟩, ⟨.polynomial 88,[52, 229, 67],⟨areaIndex (3,4,1),true,(361593/500000)⟩⟩,
    ⟨.polynomial 40,[231, 226, 26],⟨areaIndex (3,4,8),true,(154293/500000)⟩⟩, ⟨.polynomial 40,[200, 232, 27],⟨areaIndex (3,8,9),false,(62707/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(62707/500000)⟩, ⟨areaIndex (3,4,8),true,(154293/500000)⟩, ⟨areaIndex (3,4,1),true,(361593/500000)⟩,
    ⟨areaIndex (2,7,8),true,(435207/1000000)⟩, ⟨areaIndex (2,1,8),true,(771181/1000000)⟩, ⟨areaIndex (2,5,8),true,(603851/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(81061/200000)⟩, ⟨areaIndex (2,4,8),true,(36923/100000)⟩, ⟨areaIndex (2,4,7),false,(292927/500000)⟩,
    ⟨areaIndex (2,4,1),true,(29761/40000)⟩, ⟨areaIndex (4,1,7),false,(96663/200000)⟩, ⟨areaIndex (0,4,7),false,(52103/125000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 41,[48, 232, 39],⟨areaIndex (3,5,1),true,(200409/500000)⟩⟩, ⟨.polynomial 43,[200, 229, 33],⟨areaIndex (3,1,9),false,(494429/1000000)⟩⟩,
    ⟨.polynomial 44,[20, 230, 33],⟨areaIndex (3,6,8),true,(68189/200000)⟩⟩, ⟨.polynomial 45,[20, 231, 40],⟨areaIndex (3,7,8),true,(95147/250000)⟩⟩,
    ⟨.polynomial 67,[230, 56, 220],⟨areaIndex (4,5,8),true,(306997/1000000)⟩⟩, ⟨.polynomial 68,[227, 223, 45],⟨areaIndex (4,1,7),true,(149089/500000)⟩⟩,
    ⟨.polynomial 46,[228, 58, 33],⟨areaIndex (4,1,8),true,(392197/1000000)⟩⟩, ⟨.polynomial 3,[264, 43, 20, 258, 212],⟨areaIndex (0,2,4),true,(91681/200000)⟩⟩,
    ⟨.polynomial 4,[62, 53, 259, 254, 215],⟨areaIndex (0,4,7),true,(113181/500000)⟩⟩, ⟨.polynomial 71,[0, 55, 45, 54, 217],⟨areaIndex (0,7,8),true,(216313/1000000)⟩⟩,
    ⟨.polynomial 89,[267, 15, 23, 16, 213],⟨areaIndex (0,2,5),true,(133717/500000)⟩⟩, ⟨.polynomial 5,[269, 242, 58, 253, 221],⟨areaIndex (2,3,1),true,(18147/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(18147/125000)⟩, ⟨areaIndex (0,2,5),true,(133717/500000)⟩, ⟨areaIndex (0,7,8),true,(216313/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(113181/500000)⟩, ⟨areaIndex (0,2,4),true,(91681/200000)⟩, ⟨areaIndex (4,1,8),true,(392197/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(149089/500000)⟩, ⟨areaIndex (4,5,8),true,(306997/1000000)⟩, ⟨areaIndex (3,7,8),true,(95147/250000)⟩,
    ⟨areaIndex (3,6,8),true,(68189/200000)⟩, ⟨areaIndex (3,1,9),false,(494429/1000000)⟩, ⟨areaIndex (3,5,1),true,(200409/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 6,[59, 13, 24, 14, 211],⟨areaIndex (0,3,4),true,(477961/1000000)⟩⟩, ⟨.polynomial 47,[60, 29, 25, 12, 212],⟨areaIndex (0,3,5),true,(341453/1000000)⟩⟩,
    ⟨.polynomial 72,[2, 37, 255, 13, 12],⟨areaIndex (2,3,5),true,(78183/500000)⟩⟩, ⟨.polynomial 73,[7, 10, 69, 22, 169],⟨areaIndex (2,4,5),true,(516047/1000000)⟩⟩,
    ⟨.polynomial 8,[8, 10, 7, 25, 224],⟨areaIndex (2,4,7),true,(372777/1000000)⟩⟩, ⟨.polynomial 48,[9, 10, 268, 24, 221],⟨areaIndex (0,4,8),true,(110069/250000)⟩⟩,
    ⟨.polynomial 48,[10, 11, 269, 25, 172],⟨areaIndex (2,4,1),true,(75429/100000)⟩⟩, ⟨.polynomial 74,[6, 14, 73, 20, 173],⟨areaIndex (3,4,5),true,(24083/50000)⟩⟩,
    ⟨.polynomial 9,[7, 14, 11, 22, 228],⟨areaIndex (3,4,7),true,(187069/500000)⟩⟩, ⟨.polynomial 11,[272, 16, 3, 248, 35],⟨areaIndex (0,4,5),true,(458791/1000000)⟩⟩,
    ⟨.polynomial 12,[273, 240, 13, 244, 32],⟨areaIndex (0,4,6),true,(177097/1000000)⟩⟩, ⟨.polynomial 49,[0, 16, 5, 245, 231],⟨areaIndex (4,6,8),true,(134889/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(134889/1000000)⟩, ⟨areaIndex (0,4,6),true,(177097/1000000)⟩, ⟨areaIndex (0,4,5),true,(458791/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(187069/500000)⟩, ⟨areaIndex (3,4,5),true,(24083/50000)⟩, ⟨areaIndex (2,4,1),true,(75429/100000)⟩,
    ⟨areaIndex (0,4,8),true,(110069/250000)⟩, ⟨areaIndex (2,4,7),true,(372777/1000000)⟩, ⟨areaIndex (2,4,5),true,(516047/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(78183/500000)⟩, ⟨areaIndex (0,3,5),true,(341453/1000000)⟩, ⟨areaIndex (0,3,4),true,(477961/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 75,[15, 17, 6, 18, 232],⟨areaIndex (4,7,8),true,(268867/1000000)⟩⟩, ⟨.polynomial 13,[27, 243, 4, 247, 35],⟨areaIndex (3,4,6),true,(52787/250000)⟩⟩,
    ⟨.polynomial 76,[15, 251, 272, 10, 235],⟨areaIndex (2,5,7),true,(40491/250000)⟩⟩, ⟨.polynomial 50,[13, 252, 273, 7, 236],⟨areaIndex (3,5,7),true,(9251/50000)⟩⟩,
    ⟨.polynomial 90,[254, 66, 253, 244, 57],⟨areaIndex (5,6,7),true,(95511/1000000)⟩⟩, ⟨.polynomial 14,[286, 31, 280, 17, 233],⟨areaIndex (0,3,1),true,(42411/250000)⟩⟩,
    ⟨.polynomial 77,[287, 23, 281, 34, 234],⟨areaIndex (0,1,8),true,(14431/25000)⟩⟩, ⟨.polynomial 15,[1, 25, 282, 263, 233],⟨areaIndex (0,1,7),true,(119251/1000000)⟩⟩,
    ⟨.polynomial 78,[20, 73, 36, 264, 231],⟨areaIndex (2,1,7),true,(60197/500000)⟩⟩, ⟨.polynomial 91,[39, 26, 37, 260, 237],⟨areaIndex (5,1,8),true,(9317/40000)⟩⟩,
    ⟨.polynomial 54,[266, 66, 265, 249, 32],⟨areaIndex (1,7,8),true,(170547/1000000)⟩⟩, ⟨.polynomial 55,[257, 0, 29, 62, 49],⟨areaIndex (1,6,7),true,(7789/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(7789/62500)⟩, ⟨areaIndex (1,7,8),true,(170547/1000000)⟩, ⟨areaIndex (5,1,8),true,(9317/40000)⟩,
    ⟨areaIndex (2,1,7),true,(60197/500000)⟩, ⟨areaIndex (0,1,7),true,(119251/1000000)⟩, ⟨areaIndex (0,1,8),true,(14431/25000)⟩,
    ⟨areaIndex (0,3,1),true,(42411/250000)⟩, ⟨areaIndex (5,6,7),true,(95511/1000000)⟩, ⟨areaIndex (3,5,7),true,(9251/50000)⟩,
    ⟨areaIndex (2,5,7),true,(40491/250000)⟩, ⟨areaIndex (3,4,6),true,(52787/250000)⟩, ⟨areaIndex (4,7,8),true,(268867/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 21,[282, 30, 4, 261, 47],⟨areaIndex (5,1,7),true,(36587/250000)⟩⟩, ⟨.polynomial 79,[10, 12, 40, 262, 45],⟨areaIndex (5,7,8),true,(70397/250000)⟩⟩,
    ⟨.polynomial 80,[28, 274, 282, 41, 249],⟨areaIndex (7,8,9),true,(25703/250000)⟩⟩, ⟨.polynomial 23,[51, 32, 8, 40, 238],⟨areaIndex (0,4,8),true,(223469/500000)⟩⟩,
    ⟨.polynomial 57,[52, 6, 9, 56, 239],⟨areaIndex (0,5,8),true,(32593/62500)⟩⟩, ⟨.polynomial 81,[0, 269, 285, 57, 251],⟨areaIndex (5,8,9),true,(89357/500000)⟩⟩,
    ⟨.polynomial 82,[54, 69, 11, 39, 241],⟨areaIndex (0,6,8),true,(21743/62500)⟩⟩, ⟨.polynomial 24,[12, 271, 287, 274, 253],⟨areaIndex (1,8,9),true,(214393/1000000)⟩⟩,
    ⟨.polynomial 83,[1, 272, 288, 41, 254],⟨areaIndex (6,8,9),true,(116171/1000000)⟩⟩, ⟨.polynomial 84,[52, 3, 281, 40, 241],⟨areaIndex (2,5,8),true,(304959/500000)⟩⟩,
    ⟨.polynomial 25,[246, 60, 47, 12, 277],⟨areaIndex (4,5,8),false,(124113/250000)⟩⟩, ⟨.polynomial 26,[48, 3, 275, 40, 246],⟨areaIndex (4,8,9),true,(128269/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(128269/1000000)⟩, ⟨areaIndex (4,5,8),false,(124113/250000)⟩, ⟨areaIndex (2,5,8),true,(304959/500000)⟩,
    ⟨areaIndex (6,8,9),true,(116171/1000000)⟩, ⟨areaIndex (1,8,9),true,(214393/1000000)⟩, ⟨areaIndex (0,6,8),true,(21743/62500)⟩,
    ⟨areaIndex (5,8,9),true,(89357/500000)⟩, ⟨areaIndex (0,5,8),true,(32593/62500)⟩, ⟨areaIndex (0,4,8),true,(223469/500000)⟩,
    ⟨areaIndex (7,8,9),true,(25703/250000)⟩, ⟨areaIndex (5,7,8),true,(70397/250000)⟩, ⟨areaIndex (5,1,7),true,(36587/250000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 27,[279, 264, 45, 14, 248],⟨areaIndex (1,6,8),true,(191393/1000000)⟩⟩, ⟨.polynomial 60,[71, 285, 293, 69, 64],⟨areaIndex (0,2,9),true,(310641/1000000)⟩⟩,
    ⟨.polynomial 28,[291, 2, 286, 283, 50],⟨areaIndex (2,4,9),true,(2051/12500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[21, 302, 20, 246, 245, 244, 243],⟨areaIndex (0,1,9),true,(105953/250000)⟩⟩,
    ⟨.polynomial 32,[12, 296],⟨areaIndex (0,3,8),true,(236381/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[38, 37, 7, 248, 247, 246, 245],⟨areaIndex (2,5,9),true,(94539/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[42, 35, 58, 249, 248, 247, 246],⟨areaIndex (2,1,9),true,(241013/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[298, 38, 58, 250, 249, 248, 247],⟨areaIndex (2,7,9),true,(32829/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[30, 53, 251, 250, 249, 248],⟨areaIndex (3,6,9),true,(15057/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[36, 53, 252, 251, 250, 249],⟨areaIndex (3,7,9),true,(102917/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,1, true⟩,[260, 72, 253, 252, 251, 250],⟨areaIndex (4,1,9),false,(589811/1000000)⟩⟩, ⟨.polynomial 85,[54, 17],⟨areaIndex (3,5,8),true,(577369/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(577369/1000000)⟩, ⟨areaIndex (4,1,9),false,(589811/1000000)⟩, ⟨areaIndex (3,7,9),true,(102917/500000)⟩,
    ⟨areaIndex (3,6,9),true,(15057/100000)⟩, ⟨areaIndex (2,7,9),true,(32829/125000)⟩, ⟨areaIndex (2,1,9),true,(241013/500000)⟩,
    ⟨areaIndex (2,5,9),true,(94539/250000)⟩, ⟨areaIndex (0,3,8),true,(236381/500000)⟩, ⟨areaIndex (0,1,9),true,(105953/250000)⟩,
    ⟨areaIndex (2,4,9),true,(2051/12500)⟩, ⟨areaIndex (0,2,9),true,(310641/1000000)⟩, ⟨areaIndex (1,6,8),true,(191393/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[259, 53, 255, 254, 253, 252],⟨areaIndex (1,8,9),false,(8023/31250)⟩⟩, ⟨.polynomial 34,[54, 17],⟨areaIndex (3,1,8),true,(353491/500000)⟩⟩,
    ⟨.polynomial 34,[261, 18],⟨areaIndex (4,1,8),false,(273727/500000)⟩⟩, ⟨.polynomial 35,[13, 307, 299],⟨areaIndex (0,2,8),true,(496641/1000000)⟩⟩,
    ⟨.polynomial 0,[272, 32, 58],⟨areaIndex (0,4,7),false,(401037/1000000)⟩⟩, ⟨.polynomial 0,[273, 56, 33],⟨areaIndex (4,1,7),false,(472853/1000000)⟩⟩,
    ⟨.polynomial 66,[49, 33, 60],⟨areaIndex (2,4,1),true,(791349/1000000)⟩⟩, ⟨.polynomial 66,[271, 34, 61],⟨areaIndex (2,4,7),false,(71473/125000)⟩⟩,
    ⟨.polynomial 37,[17, 304, 20],⟨areaIndex (2,4,8),true,(385349/1000000)⟩⟩, ⟨.polynomial 86,[42, 36, 32],⟨areaIndex (2,5,1),true,(214353/500000)⟩⟩,
    ⟨.polynomial 87,[16, 306, 28],⟨areaIndex (2,5,8),true,(64987/100000)⟩⟩, ⟨.polynomial 38,[16, 307, 27],⟨areaIndex (2,1,8),true,(789419/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(789419/1000000)⟩, ⟨areaIndex (2,5,8),true,(64987/100000)⟩, ⟨areaIndex (2,5,1),true,(214353/500000)⟩,
    ⟨areaIndex (2,4,8),true,(385349/1000000)⟩, ⟨areaIndex (2,4,7),false,(71473/125000)⟩, ⟨areaIndex (2,4,1),true,(791349/1000000)⟩,
    ⟨areaIndex (4,1,7),false,(472853/1000000)⟩, ⟨areaIndex (0,4,7),false,(401037/1000000)⟩, ⟨areaIndex (0,2,8),true,(496641/1000000)⟩,
    ⟨areaIndex (4,1,8),false,(273727/500000)⟩, ⟨areaIndex (3,1,8),true,(353491/500000)⟩, ⟨areaIndex (1,8,9),false,(8023/31250)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 39,[16, 308, 33],⟨areaIndex (2,7,8),true,(114611/250000)⟩⟩, ⟨.polynomial 88,[52, 305, 67],⟨areaIndex (3,4,1),true,(191329/250000)⟩⟩,
    ⟨.polynomial 40,[307, 302, 26],⟨areaIndex (3,4,8),true,(314269/1000000)⟩⟩, ⟨.polynomial 41,[47, 307, 38],⟨areaIndex (3,5,1),true,(26523/62500)⟩⟩,
    ⟨.polynomial 43,[275, 304, 32],⟨areaIndex (3,1,9),false,(61593/125000)⟩⟩, ⟨.polynomial 44,[20, 305, 32],⟨areaIndex (3,6,8),true,(359741/1000000)⟩⟩,
    ⟨.polynomial 45,[20, 306, 39],⟨areaIndex (3,7,8),true,(200823/500000)⟩⟩, ⟨.polynomial 92,[305, 297, 50],⟨areaIndex (4,5,7),true,(281511/1000000)⟩⟩,
    ⟨.polynomial 67,[306, 56, 296],⟨areaIndex (4,5,8),true,(320889/1000000)⟩⟩, ⟨.polynomial 68,[303, 299, 45],⟨areaIndex (4,1,7),true,(9707/31250)⟩⟩,
    ⟨.polynomial 46,[304, 58, 33],⟨areaIndex (4,1,8),true,(209641/500000)⟩⟩, ⟨.polynomial 3,[340, 43, 19, 334, 288],⟨areaIndex (0,2,4),true,(4719/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(4719/10000)⟩, ⟨areaIndex (4,1,8),true,(209641/500000)⟩, ⟨areaIndex (4,1,7),true,(9707/31250)⟩,
    ⟨areaIndex (4,5,8),true,(320889/1000000)⟩, ⟨areaIndex (4,5,7),true,(281511/1000000)⟩, ⟨areaIndex (3,7,8),true,(200823/500000)⟩,
    ⟨areaIndex (3,6,8),true,(359741/1000000)⟩, ⟨areaIndex (3,1,9),false,(61593/125000)⟩, ⟨areaIndex (3,5,1),true,(26523/62500)⟩,
    ⟨areaIndex (3,4,8),true,(314269/1000000)⟩, ⟨areaIndex (3,4,1),true,(191329/250000)⟩, ⟨areaIndex (2,7,8),true,(114611/250000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 4,[62, 52, 335, 330, 291],⟨areaIndex (0,4,7),true,(236531/1000000)⟩⟩, ⟨.polynomial 89,[342, 14, 21, 15, 288],⟨areaIndex (0,2,5),true,(289479/1000000)⟩⟩,
    ⟨.polynomial 93,[343, 13, 22, 53, 289],⟨areaIndex (0,2,7),true,(108471/1000000)⟩⟩, ⟨.polynomial 5,[345, 25, 57, 329, 297],⟨areaIndex (2,3,1),true,(73921/500000)⟩⟩,
    ⟨.polynomial 6,[58, 13, 35, 14, 287],⟨areaIndex (0,3,4),true,(518819/1000000)⟩⟩, ⟨.polynomial 47,[59, 29, 36, 13, 288],⟨areaIndex (0,3,5),true,(373151/1000000)⟩⟩,
    ⟨.polynomial 7,[16, 318, 323, 28, 291],⟨areaIndex (3,1,9),true,(80307/200000)⟩⟩, ⟨.polynomial 73,[7, 10, 69, 22, 245],⟨areaIndex (2,4,5),true,(35487/62500)⟩⟩,
    ⟨.polynomial 8,[8, 10, 7, 25, 300],⟨areaIndex (2,4,7),true,(407789/1000000)⟩⟩, ⟨.polynomial 48,[9, 10, 344, 24, 297],⟨areaIndex (0,4,8),true,(234911/500000)⟩⟩,
    ⟨.polynomial 48,[10, 11, 345, 25, 248],⟨areaIndex (2,4,1),true,(804909/1000000)⟩⟩, ⟨.polynomial 74,[6, 14, 73, 20, 249],⟨areaIndex (3,4,5),true,(33589/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(33589/62500)⟩, ⟨areaIndex (2,4,1),true,(804909/1000000)⟩, ⟨areaIndex (0,4,8),true,(234911/500000)⟩,
    ⟨areaIndex (2,4,7),true,(407789/1000000)⟩, ⟨areaIndex (2,4,5),true,(35487/62500)⟩, ⟨areaIndex (3,1,9),true,(80307/200000)⟩,
    ⟨areaIndex (0,3,5),true,(373151/1000000)⟩, ⟨areaIndex (0,3,4),true,(518819/1000000)⟩, ⟨areaIndex (2,3,1),true,(73921/500000)⟩,
    ⟨areaIndex (0,2,7),true,(108471/1000000)⟩, ⟨areaIndex (0,2,5),true,(289479/1000000)⟩, ⟨areaIndex (0,4,7),true,(236531/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 9,[7, 14, 11, 22, 304],⟨areaIndex (3,4,7),true,(418073/1000000)⟩⟩, ⟨.polynomial 11,[348, 16, 3, 324, 34],⟨areaIndex (0,4,5),true,(243299/500000)⟩⟩,
    ⟨.polynomial 12,[349, 316, 13, 320, 32],⟨areaIndex (0,4,6),true,(36603/200000)⟩⟩, ⟨.polynomial 49,[0, 16, 5, 321, 307],⟨areaIndex (4,6,8),true,(147139/1000000)⟩⟩,
    ⟨.polynomial 75,[15, 17, 6, 18, 308],⟨areaIndex (4,7,8),true,(74869/250000)⟩⟩, ⟨.polynomial 76,[15, 21, 347, 9, 310],⟨areaIndex (2,5,7),true,(88703/500000)⟩⟩,
    ⟨.polynomial 50,[12, 22, 348, 6, 311],⟨areaIndex (3,5,7),true,(204791/1000000)⟩⟩, ⟨.polynomial 90,[329, 65, 23, 319, 56],⟨areaIndex (5,6,7),true,(26371/250000)⟩⟩,
    ⟨.polynomial 14,[361, 30, 355, 16, 308],⟨areaIndex (0,3,1),true,(43867/250000)⟩⟩, ⟨.polynomial 77,[362, 22, 356, 33, 309],⟨areaIndex (0,1,8),true,(148141/250000)⟩⟩,
    ⟨.polynomial 15,[1, 24, 357, 338, 308],⟨areaIndex (0,1,7),true,(7707/62500)⟩⟩, ⟨.polynomial 94,[19, 25, 12, 339, 309],⟨areaIndex (2,1,7),true,(31277/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(31277/250000)⟩, ⟨areaIndex (0,1,7),true,(7707/62500)⟩, ⟨areaIndex (0,1,8),true,(148141/250000)⟩,
    ⟨areaIndex (0,3,1),true,(43867/250000)⟩, ⟨areaIndex (5,6,7),true,(26371/250000)⟩, ⟨areaIndex (3,5,7),true,(204791/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(88703/500000)⟩, ⟨areaIndex (4,7,8),true,(74869/250000)⟩, ⟨areaIndex (4,6,8),true,(147139/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(36603/200000)⟩, ⟨areaIndex (0,4,5),true,(243299/500000)⟩, ⟨areaIndex (3,4,7),true,(418073/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 91,[38, 25, 36, 335, 312],⟨areaIndex (5,1,8),true,(255629/1000000)⟩⟩, ⟨.polynomial 95,[35, 65, 18, 26, 308],⟨areaIndex (4,1,9),true,(25967/62500)⟩⟩,
    ⟨.polynomial 54,[342, 66, 48, 325, 33],⟨areaIndex (1,7,8),true,(173899/1000000)⟩⟩, ⟨.polynomial 55,[333, 0, 29, 62, 48],⟨areaIndex (1,6,7),true,(138137/1000000)⟩⟩,
    ⟨.polynomial 96,[30, 68, 29, 327, 53],⟨areaIndex (1,7,8),true,(179021/1000000)⟩⟩, ⟨.polynomial 97,[26, 12, 28, 40, 45],⟨areaIndex (0,7,8),true,(246457/1000000)⟩⟩,
    ⟨.polynomial 21,[360, 32, 7, 34, 49],⟨areaIndex (5,1,7),true,(158593/1000000)⟩⟩, ⟨.polynomial 79,[13, 14, 42, 35, 47],⟨areaIndex (5,7,8),true,(318627/1000000)⟩⟩,
    ⟨.polynomial 22,[22, 352, 360, 47, 327],⟨areaIndex (4,8,9),true,(134949/1000000)⟩⟩, ⟨.polynomial 80,[3, 353, 361, 44, 328],⟨areaIndex (7,8,9),true,(27809/250000)⟩⟩,
    ⟨.polynomial 23,[65, 35, 12, 43, 317],⟨areaIndex (0,4,8),true,(240237/500000)⟩⟩, ⟨.polynomial 56,[0, 347, 363, 44, 315],⟨areaIndex (0,3,8),true,(95369/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(95369/200000)⟩, ⟨areaIndex (0,4,8),true,(240237/500000)⟩, ⟨areaIndex (7,8,9),true,(27809/250000)⟩,
    ⟨areaIndex (4,8,9),true,(134949/1000000)⟩, ⟨areaIndex (5,7,8),true,(318627/1000000)⟩, ⟨areaIndex (5,1,7),true,(158593/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(246457/1000000)⟩, ⟨areaIndex (1,7,8),true,(179021/1000000)⟩, ⟨areaIndex (1,6,7),true,(138137/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173899/1000000)⟩, ⟨areaIndex (4,1,9),true,(25967/62500)⟩, ⟨areaIndex (5,1,8),true,(255629/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 56,[330, 316, 364, 45, 1],⟨areaIndex (3,8,9),false,(14633/125000)⟩⟩, ⟨.polynomial 57,[1, 12, 15, 61, 320],⟨areaIndex (0,5,8),true,(57993/100000)⟩⟩,
    ⟨.polynomial 81,[0, 350, 366, 62, 332],⟨areaIndex (5,8,9),true,(195177/1000000)⟩⟩, ⟨.polynomial 24,[17, 351, 367, 61, 333],⟨areaIndex (1,8,9),true,(219167/1000000)⟩⟩,
    ⟨.polynomial 98,[49, 8, 45, 43, 324],⟨areaIndex (4,7,8),true,(76121/250000)⟩⟩, ⟨.polynomial 99,[50, 7, 353, 0, 321],⟨areaIndex (3,7,8),true,(204113/500000)⟩⟩,
    ⟨.polynomial 27,[64, 342, 48, 17, 326],⟨areaIndex (1,6,8),true,(104839/500000)⟩⟩, ⟨.polynomial 60,[75, 363, 371, 72, 66],⟨areaIndex (0,2,9),true,(32813/100000)⟩⟩,
    ⟨.polynomial 100,[76, 11, 372, 18, 67],⟨areaIndex (0,4,9),true,(37327/100000)⟩⟩, ⟨.polynomial 28,[370, 12, 365, 362, 8],⟨areaIndex (2,4,9),true,(181091/1000000)⟩⟩,
    ⟨.polynomial 101,[0, 6, 366, 20, 326],⟨areaIndex (2,1,9),true,(252671/500000)⟩⟩, ⟨.polynomial 32,[12, 375],⟨areaIndex (0,3,8),true,(123221/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(123221/250000)⟩, ⟨areaIndex (2,1,9),true,(252671/500000)⟩, ⟨areaIndex (2,4,9),true,(181091/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(37327/100000)⟩, ⟨areaIndex (0,2,9),true,(32813/100000)⟩, ⟨areaIndex (1,6,8),true,(104839/500000)⟩,
    ⟨areaIndex (3,7,8),true,(204113/500000)⟩, ⟨areaIndex (4,7,8),true,(76121/250000)⟩, ⟨areaIndex (1,8,9),true,(219167/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(195177/1000000)⟩, ⟨areaIndex (0,5,8),true,(57993/100000)⟩, ⟨areaIndex (3,8,9),false,(14633/125000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[375, 39, 59, 327, 326, 325, 324],⟨areaIndex (2,7,9),true,(139259/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[36, 7, 328, 327, 326, 325],⟨areaIndex (3,7,9),true,(112677/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[334, 53, 329, 328, 327, 326],⟨areaIndex (5,8,9),false,(63593/250000)⟩⟩, ⟨.polynomial 85,[54, 12],⟨areaIndex (3,5,8),true,(310961/500000)⟩⟩,
    ⟨.polynomial 34,[53, 12],⟨areaIndex (3,1,8),true,(91717/125000)⟩⟩, ⟨.polynomial 35,[9, 381, 373],⟨areaIndex (0,2,8),true,(51413/100000)⟩⟩,
    ⟨.polynomial 66,[45, 30, 56],⟨areaIndex (2,4,1),true,(843521/1000000)⟩⟩, ⟨.polynomial 66,[343, 31, 57],⟨areaIndex (2,4,7),false,(8666/15625)⟩⟩,
    ⟨.polynomial 37,[10, 376, 23],⟨areaIndex (2,4,8),true,(5113/12500)⟩⟩, ⟨.polynomial 102,[344, 33, 28],⟨areaIndex (2,7,8),false,(640157/1000000)⟩⟩,
    ⟨.polynomial 38,[11, 378, 18],⟨areaIndex (2,1,8),true,(817509/1000000)⟩⟩, ⟨.polynomial 38,[346, 379, 19],⟨areaIndex (2,1,9),false,(632119/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,1,9),false,(632119/1000000)⟩, ⟨areaIndex (2,1,8),true,(817509/1000000)⟩, ⟨areaIndex (2,7,8),false,(640157/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(5113/12500)⟩, ⟨areaIndex (2,4,7),false,(8666/15625)⟩, ⟨areaIndex (2,4,1),true,(843521/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(51413/100000)⟩, ⟨areaIndex (3,1,8),true,(91717/125000)⟩, ⟨areaIndex (3,5,8),true,(310961/500000)⟩,
    ⟨areaIndex (5,8,9),false,(63593/250000)⟩, ⟨areaIndex (3,7,9),true,(112677/500000)⟩, ⟨areaIndex (2,7,9),true,(139259/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 39,[11, 380, 26],⟨areaIndex (2,7,8),true,(241377/500000)⟩⟩, ⟨.polynomial 88,[48, 377, 63],⟨areaIndex (3,4,1),true,(821697/1000000)⟩⟩,
    ⟨.polynomial 88,[348, 378, 64],⟨areaIndex (3,4,7),false,(28089/50000)⟩⟩, ⟨.polynomial 40,[380, 375, 30],⟨areaIndex (3,4,8),true,(320949/1000000)⟩⟩,
    ⟨.polynomial 41,[45, 380, 33],⟨areaIndex (3,5,1),true,(7131/15625)⟩⟩, ⟨.polynomial 103,[348, 381, 36],⟨areaIndex (3,7,8),false,(132029/250000)⟩⟩,
    ⟨.polynomial 43,[349, 378, 26],⟨areaIndex (3,1,9),false,(48797/100000)⟩⟩, ⟨.polynomial 104,[0, 383, 366],⟨areaIndex (3,7,9),false,(30197/100000)⟩⟩,
    ⟨.polynomial 45,[18, 380, 34],⟨areaIndex (3,7,8),true,(42959/100000)⟩⟩, ⟨.polynomial 92,[379, 371, 49],⟨areaIndex (4,5,7),true,(72871/250000)⟩⟩,
    ⟨.polynomial 67,[380, 54, 370],⟨areaIndex (4,5,8),true,(333139/1000000)⟩⟩, ⟨.polynomial 68,[377, 373, 43],⟨areaIndex (4,1,7),true,(324137/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(324137/1000000)⟩, ⟨areaIndex (4,5,8),true,(333139/1000000)⟩, ⟨areaIndex (4,5,7),true,(72871/250000)⟩,
    ⟨areaIndex (3,7,8),true,(42959/100000)⟩, ⟨areaIndex (3,7,9),false,(30197/100000)⟩, ⟨areaIndex (3,1,9),false,(48797/100000)⟩,
    ⟨areaIndex (3,7,8),false,(132029/250000)⟩, ⟨areaIndex (3,5,1),true,(7131/15625)⟩, ⟨areaIndex (3,4,8),true,(320949/1000000)⟩,
    ⟨areaIndex (3,4,7),false,(28089/50000)⟩, ⟨areaIndex (3,4,1),true,(821697/1000000)⟩, ⟨areaIndex (2,7,8),true,(241377/500000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 46,[378, 56, 29],⟨areaIndex (4,1,8),true,(449817/1000000)⟩⟩, ⟨.polynomial 4,[59, 50, 408, 403, 364],⟨areaIndex (0,4,7),true,(61757/250000)⟩⟩,
    ⟨.polynomial 105,[415, 17, 20, 19, 361],⟨areaIndex (0,2,4),true,(15611/31250)⟩⟩, ⟨.polynomial 93,[416, 14, 21, 51, 362],⟨areaIndex (0,2,7),true,(115661/1000000)⟩⟩,
    ⟨.polynomial 6,[55, 12, 28, 14, 359],⟨areaIndex (0,3,4),true,(144137/250000)⟩⟩, ⟨.polynomial 47,[56, 25, 29, 12, 360],⟨areaIndex (0,3,5),true,(208759/500000)⟩⟩,
    ⟨.polynomial 106,[57, 9, 30, 394, 361],⟨areaIndex (0,3,7),true,(18937/125000)⟩⟩, ⟨.polynomial 107,[365, 363, 15, 14, 26],⟨areaIndex (3,4,5),false,(197501/250000)⟩⟩,
    ⟨.polynomial 7,[18, 392, 397, 27, 365],⟨areaIndex (3,1,9),true,(424209/1000000)⟩⟩, ⟨.polynomial 8,[6, 9, 7, 26, 373],⟨areaIndex (2,4,7),true,(452427/1000000)⟩⟩,
    ⟨.polynomial 48,[7, 9, 417, 25, 370],⟨areaIndex (0,4,8),true,(513533/1000000)⟩⟩, ⟨.polynomial 9,[6, 11, 9, 21, 375],⟨areaIndex (3,4,7),true,(476333/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(476333/1000000)⟩, ⟨areaIndex (0,4,8),true,(513533/1000000)⟩, ⟨areaIndex (2,4,7),true,(452427/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(424209/1000000)⟩, ⟨areaIndex (3,4,5),false,(197501/250000)⟩, ⟨areaIndex (0,3,7),true,(18937/125000)⟩,
    ⟨areaIndex (0,3,5),true,(208759/500000)⟩, ⟨areaIndex (0,3,4),true,(144137/250000)⟩, ⟨areaIndex (0,2,7),true,(115661/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(15611/31250)⟩, ⟨areaIndex (0,4,7),true,(61757/250000)⟩, ⟨areaIndex (4,1,8),true,(449817/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 9,[376, 21, 7, 12, 22],⟨areaIndex (0,4,7),false,(332139/1000000)⟩⟩, ⟨.polynomial 108,[323, 22, 11, 21, 8],⟨areaIndex (4,7,8),false,(425747/1000000)⟩⟩,
    ⟨.polynomial 109,[12, 15, 3, 16, 0],⟨areaIndex (0,4,5),true,(6811/12500)⟩⟩, ⟨.polynomial 110,[0, 54, 42, 16, 325],⟨areaIndex (4,5,9),true,(85579/250000)⟩⟩,
    ⟨.polynomial 111,[6, 15, 31, 16, 376],⟨areaIndex (4,7,8),true,(339367/1000000)⟩⟩, ⟨.polynomial 112,[11, 18, 2, 37, 9],⟨areaIndex (0,5,8),true,(121003/200000)⟩⟩,
    ⟨.polynomial 77,[431, 17, 425, 31, 378],⟨areaIndex (0,1,8),true,(153779/250000)⟩⟩, ⟨.polynomial 113,[15, 21, 421, 9, 6],⟨areaIndex (2,5,7),true,(28523/125000)⟩⟩,
    ⟨.polynomial 97,[16, 3, 18, 31, 36],⟨areaIndex (0,7,8),true,(71447/250000)⟩⟩, ⟨.polynomial 20,[14, 23, 423, 9, 8],⟨areaIndex (3,5,7),true,(266327/1000000)⟩⟩,
    ⟨.polynomial 79,[2, 5, 33, 24, 38],⟨areaIndex (5,7,8),true,(78667/200000)⟩⟩, ⟨.polynomial 114,[41, 24, 5, 38, 333],⟨areaIndex (2,5,8),true,(1811/2500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1811/2500)⟩, ⟨areaIndex (5,7,8),true,(78667/200000)⟩, ⟨areaIndex (3,5,7),true,(266327/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(71447/250000)⟩, ⟨areaIndex (2,5,7),true,(28523/125000)⟩, ⟨areaIndex (0,1,8),true,(153779/250000)⟩,
    ⟨areaIndex (0,5,8),true,(121003/200000)⟩, ⟨areaIndex (4,7,8),true,(339367/1000000)⟩, ⟨areaIndex (4,5,9),true,(85579/250000)⟩,
    ⟨areaIndex (0,4,5),true,(6811/12500)⟩, ⟨areaIndex (4,7,8),false,(425747/1000000)⟩, ⟨areaIndex (0,4,7),false,(332139/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 22,[13, 416, 424, 39, 376],⟨areaIndex (0,2,8),true,(553543/1000000)⟩⟩, ⟨.polynomial 22,[14, 417, 425, 40, 392],⟨areaIndex (4,8,9),true,(29117/200000)⟩⟩,
    ⟨.polynomial 22,[393, 378, 426, 41, 418],⟨areaIndex (0,4,8),false,(57319/100000)⟩⟩, ⟨.polynomial 115,[2, 4, 6, 3, 41],⟨areaIndex (0,5,8),true,(663513/1000000)⟩⟩,
    ⟨.polynomial 116,[52, 29, 0, 36, 1],⟨areaIndex (3,5,8),true,(657989/1000000)⟩⟩, ⟨.polynomial 23,[53, 28, 10, 37, 384],⟨areaIndex (0,4,8),true,(523821/1000000)⟩⟩,
    ⟨.polynomial 56,[0, 414, 430, 38, 382],⟨areaIndex (0,3,8),true,(253431/500000)⟩⟩, ⟨.polynomial 117,[0, 8, 10, 2, 37],⟨areaIndex (0,5,8),true,(733573/1000000)⟩⟩,
    ⟨.polynomial 117,[1, 9, 11, 3, 394],⟨areaIndex (3,7,8),true,(473339/1000000)⟩⟩, ⟨.polynomial 118,[1, 7, 433, 34, 6],⟨areaIndex (5,8,9),true,(60093/250000)⟩⟩,
    ⟨.polynomial 118,[7, 55, 434, 35, 8],⟨areaIndex (0,5,8),false,(788691/1000000)⟩⟩, ⟨.polynomial 119,[16, 9, 435, 34, 8],⟨areaIndex (1,8,9),true,(7163/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(7163/31250)⟩, ⟨areaIndex (0,5,8),false,(788691/1000000)⟩, ⟨areaIndex (5,8,9),true,(60093/250000)⟩,
    ⟨areaIndex (3,7,8),true,(473339/1000000)⟩, ⟨areaIndex (0,5,8),true,(733573/1000000)⟩, ⟨areaIndex (0,3,8),true,(253431/500000)⟩,
    ⟨areaIndex (0,4,8),true,(523821/1000000)⟩, ⟨areaIndex (3,5,8),true,(657989/1000000)⟩, ⟨areaIndex (0,5,8),true,(663513/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(57319/100000)⟩, ⟨areaIndex (4,8,9),true,(29117/200000)⟩, ⟨areaIndex (0,2,8),true,(553543/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 120,[15, 2, 436, 13, 1],⟨areaIndex (7,8,9),true,(133481/1000000)⟩⟩, ⟨.polynomial 121,[435, 1, 429, 56, 396],⟨areaIndex (3,8,9),true,(47419/500000)⟩⟩,
    ⟨.polynomial 98,[46, 15, 5, 39, 394],⟨areaIndex (4,7,8),true,(23593/62500)⟩⟩, ⟨.polynomial 99,[47, 2, 1, 0, 45],⟨areaIndex (4,8,9),true,(37227/250000)⟩⟩,
    ⟨.polynomial 99,[46, 392, 48, 3, 2],⟨areaIndex (4,7,8),false,(411411/1000000)⟩⟩, ⟨.polynomial 122,[42, 4, 1, 18, 0],⟨areaIndex (5,8,9),true,(250451/1000000)⟩⟩,
    ⟨.polynomial 122,[1, 63, 43, 5, 19],⟨areaIndex (4,8,9),false,(153009/1000000)⟩⟩, ⟨.polynomial 123,[440, 7, 435, 34, 55],⟨areaIndex (3,8,9),true,(48067/500000)⟩⟩,
    ⟨.polynomial 63,[433, 2, 0, 28, 1],⟨areaIndex (3,5,9),true,(367299/1000000)⟩⟩, ⟨.polynomial 124,[49, 66, 0, 8, 1],⟨areaIndex (5,7,9),false,(289027/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[24, 48, 23, 397, 396, 395, 394],⟨areaIndex (5,7,9),true,(153913/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(153913/500000)⟩, ⟨areaIndex (5,7,9),false,(289027/1000000)⟩, ⟨areaIndex (3,5,9),true,(367299/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(48067/500000)⟩, ⟨areaIndex (4,8,9),false,(153009/1000000)⟩, ⟨areaIndex (5,8,9),true,(250451/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(411411/1000000)⟩, ⟨areaIndex (4,8,9),true,(37227/250000)⟩, ⟨areaIndex (4,7,8),true,(23593/62500)⟩,
    ⟨areaIndex (3,8,9),true,(47419/500000)⟩, ⟨areaIndex (7,8,9),true,(133481/1000000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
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
  have hb32 := replay_sound hs hx hrel hb31 areaSteps32_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (5,7,9)) (low := (153913/500000)) (high := (289027/1000000)) hb32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmpmmppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
