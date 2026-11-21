module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpppm

/-! Scalar-area row `rmmpmpmmpppm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpppm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩,
    ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,1,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,3,1,6,7⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.quad (4,7,9,8) [6] false)

def clause27 : Clause := [(rel27.index facts true).getD []]

def terms28 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply signed_clause hs terms28 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms29 : SignedPoly := [(-5,[(1,8,3)]), (-3,[(1,8,4)]), (11,[(1,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply signed_clause hs terms29 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).1
  change min (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + min (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + min (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) ≤ 11*sarea (W 1) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms30 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply signed_clause hs terms30 _ (by decide +kernel)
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
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel31 : Relation := (.fan (0,2,8) 9)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.fan (2,4,8) 9)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.fan (2,1,8) 9)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.fan (3,4,8) 9)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.fan (3,1,9) 7)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.fan (3,6,8) 9)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.fan (3,7,8) 9)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.fan (4,1,8) 6)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.fan (4,7,8) 6)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨0,4,1,7,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨4,0,3,1,6⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨1,0,3,7,9⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨1,0,4,6,8⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨1,2,3,7,9⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨6,0,4,1,7⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨8,0,3,1,6⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨8,0,3,6,9⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (0,4,7) 6)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.fan (0,5,1) 7)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.fan (2,1,9) 7)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.fan (3,4,1) 7)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨1,2,4,6,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨1,2,6,8,9⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨1,3,4,6,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨1,3,6,7,9⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨8,2,3,1,9⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def terms71 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply signed_clause hs terms71 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel72 : Relation := (.plucker ⟨3,4,7,8,9⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause28_holds p hs,
    clause29_holds p hs,
    clause30_holds p hs,
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    clause71_holds p hs,
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[15, 47, 34],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[14, 49, 32],⟨areaIndex (0,4,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[8, 36, 21],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 3,[62, 57, 61, 59, 19],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 4,[62, 55, 61, 58, 16],⟨areaIndex (0,2,4),true,(247139/1000000)⟩⟩, ⟨.polynomial 5,[64, 41, 1, 51, 20],⟨areaIndex (2,3,1),true,(5413/40000)⟩⟩,
    ⟨.polynomial 6,[2, 45, 61, 46, 12],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩, ⟨.polynomial 7,[0, 37, 61, 46, 16],⟨areaIndex (0,4,8),true,(281423/1000000)⟩⟩,
    ⟨.polynomial 8,[62, 40, 0, 41, 22],⟨areaIndex (4,1,8),true,(58071/200000)⟩⟩, ⟨.polynomial 9,[63, 37, 62, 40, 7],⟨areaIndex (4,1,6),true,(115723/1000000)⟩⟩,
    ⟨.polynomial 10,[68, 50, 64, 4, 21],⟨areaIndex (0,3,1),true,(4/25)⟩⟩, ⟨.polynomial 11,[0, 2, 65, 47, 20],⟨areaIndex (0,1,8),true,(547017/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(547017/1000000)⟩, ⟨areaIndex (0,3,1),true,(4/25)⟩, ⟨areaIndex (4,1,6),true,(115723/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(58071/200000)⟩, ⟨areaIndex (0,4,8),true,(281423/1000000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(5413/40000)⟩, ⟨areaIndex (0,2,4),true,(247139/1000000)⟩, ⟨areaIndex (0,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (0,4,7),false,(316233/500000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[62, 3, 0, 45, 25],⟨areaIndex (5,1,8),true,(40283/250000)⟩⟩, ⟨.polynomial 13,[53, 33, 50, 42, 10],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩,
    ⟨.polynomial 14,[51, 33, 50, 34, 11],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩, ⟨.polynomial 15,[7, 56, 62, 58, 19],⟨areaIndex (0,2,8),true,(336253/1000000)⟩⟩,
    ⟨.polynomial 16,[71, 7, 4, 55, 22],⟨areaIndex (0,4,8),true,(291983/1000000)⟩⟩, ⟨.polynomial 17,[5, 51, 64, 53, 32],⟨areaIndex (1,8,9),true,(13081/62500)⟩⟩,
    ⟨.polynomial 18,[57, 5, 54, 50, 25],⟨areaIndex (4,1,8),true,(317199/1000000)⟩⟩, ⟨.polynomial 19,[58, 1, 53, 0, 25],⟨areaIndex (4,8,9),true,(109847/1000000)⟩⟩,
    ⟨.polynomial 20,[59, 37, 54, 45, 24],⟨areaIndex (3,7,8),true,(837/2500)⟩⟩, ⟨.polynomial 21,[57, 43, 56, 8, 28],⟨areaIndex (1,6,8),true,(145579/1000000)⟩⟩,
    ⟨.polynomial 22,[57, 7, 1, 0, 28],⟨areaIndex (6,7,8),true,(102469/1000000)⟩⟩, ⟨.polynomial 23,[68, 3, 64, 61, 28],⟨areaIndex (2,4,9),true,(30427/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(30427/250000)⟩, ⟨areaIndex (6,7,8),true,(102469/1000000)⟩, ⟨areaIndex (1,6,8),true,(145579/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(837/2500)⟩, ⟨areaIndex (4,8,9),true,(109847/1000000)⟩, ⟨areaIndex (4,1,8),true,(317199/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(13081/62500)⟩, ⟨areaIndex (0,4,8),true,(291983/1000000)⟩, ⟨areaIndex (0,2,8),true,(336253/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (5,1,8),true,(40283/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[0, 41, 65, 48, 28],⟨areaIndex (2,7,9),true,(30053/125000)⟩⟩, ⟨.polynomial 25,[63, 43, 59, 51, 29],⟨areaIndex (3,6,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 26,[34],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 27,[31],⟨areaIndex (4,7,9),true,(147/500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[87, 23, 12, 31, 30, 29, 28],⟨areaIndex (0,2,9),true,(201379/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[18, 83, 17, 32, 31, 30, 29],⟨areaIndex (0,1,9),true,(205593/500000)⟩⟩,
    ⟨.polynomial 28,[13, 77],⟨areaIndex (0,3,8),true,(379789/1000000)⟩⟩, ⟨.polynomial 28,[46, 78],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[26, 76, 74, 35, 34, 33, 32],⟨areaIndex (2,1,9),true,(55007/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[39, 14, 36, 35, 34, 33],⟨areaIndex (1,8,9),false,(27719/100000)⟩⟩,
    ⟨.polynomial 29,[40, 16],⟨areaIndex (4,1,8),false,(566143/1000000)⟩⟩, ⟨.polynomial 30,[7, 52],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (4,1,8),false,(566143/1000000)⟩, ⟨areaIndex (1,8,9),false,(27719/100000)⟩,
    ⟨areaIndex (2,1,9),true,(55007/125000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩, ⟨areaIndex (0,3,8),true,(379789/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(205593/500000)⟩, ⟨areaIndex (0,2,9),true,(201379/1000000)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩,
    ⟨areaIndex (3,4,7),true,(403/1000)⟩, ⟨areaIndex (3,6,9),true,(279/2500)⟩, ⟨areaIndex (2,7,9),true,(30053/125000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 31,[7, 83, 77],⟨areaIndex (0,2,8),true,(387379/1000000)⟩⟩, ⟨.polynomial 1,[50, 85, 23],⟨areaIndex (0,4,7),false,(578123/1000000)⟩⟩,
    ⟨.polynomial 32,[14, 79, 18],⟨areaIndex (2,4,8),true,(64911/200000)⟩⟩, ⟨.polynomial 33,[6, 80, 21],⟨areaIndex (2,1,8),true,(46397/62500)⟩⟩,
    ⟨.polynomial 34,[78, 74, 20],⟨areaIndex (3,4,8),true,(295847/1000000)⟩⟩, ⟨.polynomial 2,[47, 75, 23],⟨areaIndex (3,1,9),false,(497841/1000000)⟩⟩,
    ⟨.polynomial 35,[79, 6, 62],⟨areaIndex (3,1,9),true,(2091/5000)⟩⟩, ⟨.polynomial 35,[1, 80, 63],⟨areaIndex (3,7,9),false,(311841/1000000)⟩⟩,
    ⟨.polynomial 36,[18, 78, 62],⟨areaIndex (3,6,8),true,(186/625)⟩⟩, ⟨.polynomial 37,[9, 79, 62],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 38,[36, 73, 24],⟨areaIndex (4,1,8),true,(177151/500000)⟩⟩, ⟨.polynomial 38,[12, 74, 25],⟨areaIndex (4,1,6),false,(81891/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,1,6),false,(81891/250000)⟩, ⟨areaIndex (4,1,8),true,(177151/500000)⟩, ⟨areaIndex (3,7,8),true,(2091/5000)⟩,
    ⟨areaIndex (3,6,8),true,(186/625)⟩, ⟨areaIndex (3,7,9),false,(311841/1000000)⟩, ⟨areaIndex (3,1,9),true,(2091/5000)⟩,
    ⟨areaIndex (3,1,9),false,(497841/1000000)⟩, ⟨areaIndex (3,4,8),true,(295847/1000000)⟩, ⟨areaIndex (2,1,8),true,(46397/62500)⟩,
    ⟨areaIndex (2,4,8),true,(64911/200000)⟩, ⟨areaIndex (0,4,7),false,(578123/1000000)⟩, ⟨areaIndex (0,2,8),true,(387379/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 39,[76, 75, 25],⟨areaIndex (4,7,8),true,(288469/1000000)⟩⟩, ⟨.polynomial 4,[107, 32, 12, 103, 61],⟨areaIndex (0,2,4),true,(180823/500000)⟩⟩,
    ⟨.polynomial 40,[102, 38, 33, 98, 63],⟨areaIndex (0,7,8),true,(43929/200000)⟩⟩, ⟨.polynomial 41,[110, 8, 40, 96, 50],⟨areaIndex (2,3,1),true,(18393/125000)⟩⟩,
    ⟨.polynomial 6,[41, 11, 21, 92, 58],⟨areaIndex (0,3,4),true,(38857/100000)⟩⟩, ⟨.polynomial 42,[3, 6, 107, 14, 64],⟨areaIndex (0,4,8),true,(178407/500000)⟩⟩,
    ⟨.polynomial 43,[1, 44, 107, 94, 67],⟨areaIndex (3,4,6),true,(133797/1000000)⟩⟩, ⟨.polynomial 9,[109, 83, 108, 41, 17],⟨areaIndex (4,1,6),true,(67671/500000)⟩⟩,
    ⟨.polynomial 44,[109, 7, 2, 84, 18],⟨areaIndex (4,6,8),true,(103803/1000000)⟩⟩, ⟨.polynomial 10,[115, 97, 111, 5, 68],⟨areaIndex (0,3,1),true,(84141/500000)⟩⟩,
    ⟨.polynomial 11,[0, 11, 112, 94, 67],⟨areaIndex (0,1,8),true,(112131/200000)⟩⟩, ⟨.polynomial 45,[1, 79, 29, 96, 17],⟨areaIndex (0,1,7),true,(13531/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(13531/125000)⟩, ⟨areaIndex (0,1,8),true,(112131/200000)⟩, ⟨areaIndex (0,3,1),true,(84141/500000)⟩,
    ⟨areaIndex (4,6,8),true,(103803/1000000)⟩, ⟨areaIndex (4,1,6),true,(67671/500000)⟩, ⟨areaIndex (3,4,6),true,(133797/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(178407/500000)⟩, ⟨areaIndex (0,3,4),true,(38857/100000)⟩, ⟨areaIndex (2,3,1),true,(18393/125000)⟩,
    ⟨areaIndex (0,7,8),true,(43929/200000)⟩, ⟨areaIndex (0,2,4),true,(180823/500000)⟩, ⟨areaIndex (4,7,8),true,(288469/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 12,[110, 13, 1, 93, 73],⟨areaIndex (5,1,8),true,(1153/6250)⟩⟩, ⟨.polynomial 46,[115, 39, 2, 5, 26],⟨areaIndex (0,1,6),true,(156243/500000)⟩⟩,
    ⟨.polynomial 47,[10, 82, 29, 99, 20],⟨areaIndex (2,1,7),true,(27423/250000)⟩⟩, ⟨.polynomial 14,[100, 45, 99, 83, 21],⟨areaIndex (1,7,8),true,(168741/1000000)⟩⟩,
    ⟨.polynomial 48,[117, 85, 2, 92, 16],⟨areaIndex (0,6,7),true,(115123/1000000)⟩⟩, ⟨.polynomial 49,[38, 85, 102, 37, 21],⟨areaIndex (4,1,7),true,(41573/200000)⟩⟩,
    ⟨.polynomial 16,[35, 19, 7, 25, 72],⟨areaIndex (0,4,8),true,(375471/1000000)⟩⟩, ⟨.polynomial 50,[0, 101, 114, 26, 71],⟨areaIndex (0,3,8),true,(40279/100000)⟩⟩,
    ⟨.polynomial 51,[0, 46, 9, 23, 74],⟨areaIndex (0,6,8),true,(70453/250000)⟩⟩, ⟨.polynomial 17,[10, 103, 116, 105, 84],⟨areaIndex (1,8,9),true,(52899/250000)⟩⟩,
    ⟨.polynomial 52,[1, 104, 117, 25, 85],⟨areaIndex (6,8,9),true,(97717/1000000)⟩⟩, ⟨.polynomial 53,[20, 105, 118, 25, 86],⟨areaIndex (7,8,9),true,(26893/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(26893/250000)⟩, ⟨areaIndex (6,8,9),true,(97717/1000000)⟩, ⟨areaIndex (1,8,9),true,(52899/250000)⟩,
    ⟨areaIndex (0,6,8),true,(70453/250000)⟩, ⟨areaIndex (0,3,8),true,(40279/100000)⟩, ⟨areaIndex (0,4,8),true,(375471/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(41573/200000)⟩, ⟨areaIndex (0,6,7),true,(115123/1000000)⟩, ⟨areaIndex (1,7,8),true,(168741/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(27423/250000)⟩, ⟨areaIndex (0,1,6),true,(156243/500000)⟩, ⟨areaIndex (5,1,8),true,(1153/6250)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 21,[108, 94, 27, 11, 79],⟨areaIndex (1,6,8),true,(79401/500000)⟩⟩, ⟨.polynomial 22,[28, 9, 27, 0, 79],⟨areaIndex (6,7,8),true,(911/6250)⟩⟩,
    ⟨.polynomial 54,[44, 115, 121, 41, 40],⟨areaIndex (0,2,9),true,(357/1250)⟩⟩, ⟨.polynomial 55,[45, 109, 122, 32, 41],⟨areaIndex (0,3,9),true,(278267/1000000)⟩⟩,
    ⟨.polynomial 56,[121, 48, 51, 114, 32],⟨areaIndex (2,4,9),true,(7969/50000)⟩⟩, ⟨.polynomial 24,[0, 5, 118, 49, 81],⟨areaIndex (2,7,9),true,(287011/1000000)⟩⟩,
    ⟨.polynomial 57,[116, 6, 112, 50, 82],⟨areaIndex (3,7,9),true,(240943/1000000)⟩⟩, ⟨.polynomial 57,[117, 7, 113, 51, 35],⟨areaIndex (4,8,9),true,(1497/12500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[22, 134, 21, 83, 82, 81, 80],⟨areaIndex (0,1,9),true,(41867/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[29, 125, 41, 84, 83, 82, 81],⟨areaIndex (2,1,9),true,(57327/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[27, 37, 85, 84, 83, 82],⟨areaIndex (3,6,9),true,(117653/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[89, 36, 86, 85, 84, 83],⟨areaIndex (1,8,9),false,(267071/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(267071/1000000)⟩, ⟨areaIndex (3,6,9),true,(117653/1000000)⟩, ⟨areaIndex (2,1,9),true,(57327/125000)⟩,
    ⟨areaIndex (0,1,9),true,(41867/100000)⟩, ⟨areaIndex (4,8,9),true,(1497/12500)⟩, ⟨areaIndex (3,7,9),true,(240943/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(287011/1000000)⟩, ⟨areaIndex (2,4,9),true,(7969/50000)⟩, ⟨areaIndex (0,3,9),true,(278267/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(357/1250)⟩, ⟨areaIndex (6,7,8),true,(911/6250)⟩, ⟨areaIndex (1,6,8),true,(79401/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 29,[90, 14],⟨areaIndex (4,1,8),false,(557709/1000000)⟩⟩, ⟨.polynomial 31,[10, 132, 126],⟨areaIndex (0,2,8),true,(1179/2500)⟩⟩,
    ⟨.polynomial 0,[10, 133, 120],⟨areaIndex (0,3,8),true,(464267/1000000)⟩⟩, ⟨.polynomial 1,[100, 27, 21],⟨areaIndex (0,4,7),false,(502353/1000000)⟩⟩,
    ⟨.polynomial 58,[141, 23, 116],⟨areaIndex (0,4,7),true,(301123/1000000)⟩⟩, ⟨.polynomial 59,[138, 29, 112],⟨areaIndex (0,5,1),true,(36781/125000)⟩⟩,
    ⟨.polynomial 32,[13, 131, 10],⟨areaIndex (2,4,8),true,(18607/50000)⟩⟩, ⟨.polynomial 33,[9, 132, 21],⟨areaIndex (2,1,8),true,(190803/250000)⟩⟩,
    ⟨.polynomial 33,[102, 133, 22],⟨areaIndex (2,1,9),false,(63969/100000)⟩⟩, ⟨.polynomial 60,[30, 15, 113],⟨areaIndex (2,1,9),true,(489703/1000000)⟩⟩,
    ⟨.polynomial 61,[67, 131, 28],⟨areaIndex (3,4,1),true,(140773/200000)⟩⟩, ⟨.polynomial 61,[104, 132, 29],⟨areaIndex (3,4,7),false,(664539/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(664539/1000000)⟩, ⟨areaIndex (3,4,1),true,(140773/200000)⟩, ⟨areaIndex (2,1,9),true,(489703/1000000)⟩,
    ⟨areaIndex (2,1,9),false,(63969/100000)⟩, ⟨areaIndex (2,1,8),true,(190803/250000)⟩, ⟨areaIndex (2,4,8),true,(18607/50000)⟩,
    ⟨areaIndex (0,5,1),true,(36781/125000)⟩, ⟨areaIndex (0,4,7),true,(301123/1000000)⟩, ⟨areaIndex (0,4,7),false,(502353/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(464267/1000000)⟩, ⟨areaIndex (0,2,8),true,(1179/2500)⟩, ⟨areaIndex (4,1,8),false,(557709/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 34,[134, 130, 16],⟨areaIndex (3,4,8),true,(1911/6250)⟩⟩, ⟨.polynomial 2,[54, 131, 27],⟨areaIndex (3,1,8),true,(180699/250000)⟩⟩,
    ⟨.polynomial 2,[104, 132, 28],⟨areaIndex (3,1,9),false,(495541/1000000)⟩⟩, ⟨.polynomial 35,[136, 20, 119],⟨areaIndex (3,1,9),true,(426943/1000000)⟩⟩,
    ⟨.polynomial 35,[1, 137, 120],⟨areaIndex (3,7,9),false,(309541/1000000)⟩⟩, ⟨.polynomial 36,[18, 135, 30],⟨areaIndex (3,6,8),true,(30837/100000)⟩⟩,
    ⟨.polynomial 37,[23, 136, 30],⟨areaIndex (3,7,8),true,(88303/200000)⟩⟩, ⟨.polynomial 38,[47, 46, 30],⟨areaIndex (4,1,8),true,(397947/1000000)⟩⟩,
    ⟨.polynomial 38,[19, 47, 31],⟨areaIndex (4,1,6),false,(4611/15625)⟩⟩, ⟨.polynomial 39,[133, 48, 31],⟨areaIndex (4,7,8),true,(342563/1000000)⟩⟩,
    ⟨.polynomial 4,[164, 39, 20, 160, 118],⟨areaIndex (0,2,4),true,(221273/500000)⟩⟩, ⟨.polynomial 41,[166, 7, 49, 152, 106],⟨areaIndex (2,3,1),true,(151477/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(151477/1000000)⟩, ⟨areaIndex (0,2,4),true,(221273/500000)⟩, ⟨areaIndex (4,7,8),true,(342563/1000000)⟩,
    ⟨areaIndex (4,1,6),false,(4611/15625)⟩, ⟨areaIndex (4,1,8),true,(397947/1000000)⟩, ⟨areaIndex (3,7,8),true,(88303/200000)⟩,
    ⟨areaIndex (3,6,8),true,(30837/100000)⟩, ⟨areaIndex (3,7,9),false,(309541/1000000)⟩, ⟨areaIndex (3,1,9),true,(426943/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(495541/1000000)⟩, ⟨areaIndex (3,1,8),true,(180699/250000)⟩, ⟨areaIndex (3,4,8),true,(1911/6250)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 6,[50, 11, 21, 13, 114],⟨areaIndex (0,3,4),true,(472713/1000000)⟩⟩, ⟨.polynomial 62,[51, 6, 22, 146, 115],⟨areaIndex (0,3,7),true,(146819/1000000)⟩⟩,
    ⟨.polynomial 42,[3, 6, 164, 19, 121],⟨areaIndex (0,4,8),true,(109651/250000)⟩⟩, ⟨.polynomial 42,[4, 7, 165, 20, 79],⟨areaIndex (2,4,1),true,(375713/500000)⟩⟩,
    ⟨.polynomial 63,[3, 6, 23, 15, 80],⟨areaIndex (3,4,7),true,(109851/250000)⟩⟩, ⟨.polynomial 9,[167, 141, 166, 47, 25],⟨areaIndex (4,1,6),true,(166961/1000000)⟩⟩,
    ⟨.polynomial 44,[167, 8, 3, 142, 26],⟨areaIndex (4,6,8),true,(18077/125000)⟩⟩, ⟨.polynomial 10,[173, 20, 169, 7, 126],⟨areaIndex (0,3,1),true,(34449/200000)⟩⟩,
    ⟨.polynomial 11,[0, 12, 170, 18, 125],⟨areaIndex (0,1,8),true,(590597/1000000)⟩⟩, ⟨.polynomial 12,[27, 13, 0, 150, 130],⟨areaIndex (5,1,8),true,(105087/500000)⟩⟩,
    ⟨.polynomial 46,[172, 45, 1, 4, 33],⟨areaIndex (0,1,6),true,(23401/62500)⟩⟩, ⟨.polynomial 64,[7, 46, 27, 5, 34],⟨areaIndex (2,1,6),true,(442443/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(442443/1000000)⟩, ⟨areaIndex (0,1,6),true,(23401/62500)⟩, ⟨areaIndex (5,1,8),true,(105087/500000)⟩,
    ⟨areaIndex (0,1,8),true,(590597/1000000)⟩, ⟨areaIndex (0,3,1),true,(34449/200000)⟩, ⟨areaIndex (4,6,8),true,(18077/125000)⟩,
    ⟨areaIndex (4,1,6),true,(166961/1000000)⟩, ⟨areaIndex (3,4,7),true,(109851/250000)⟩, ⟨areaIndex (2,4,1),true,(375713/500000)⟩,
    ⟨areaIndex (0,4,8),true,(109651/250000)⟩, ⟨areaIndex (0,3,7),true,(146819/1000000)⟩, ⟨areaIndex (0,3,4),true,(472713/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 65,[0, 50, 26, 47, 130],⟨areaIndex (1,6,9),true,(181497/1000000)⟩⟩, ⟨.polynomial 66,[26, 48, 23, 7, 36],⟨areaIndex (3,1,6),true,(416801/1000000)⟩⟩,
    ⟨.polynomial 67,[0, 142, 159, 1, 23],⟨areaIndex (1,6,7),true,(28071/250000)⟩⟩, ⟨.polynomial 14,[160, 53, 25, 143, 24],⟨areaIndex (1,7,8),true,(548/3125)⟩⟩,
    ⟨.polynomial 48,[177, 1, 5, 152, 19],⟨areaIndex (0,6,7),true,(7669/50000)⟩⟩, ⟨.polynomial 68,[15, 19, 36, 22, 29],⟨areaIndex (0,7,8),true,(275747/1000000)⟩⟩,
    ⟨.polynomial 49,[13, 146, 163, 98, 25],⟨areaIndex (4,1,7),true,(220347/1000000)⟩⟩, ⟨.polynomial 17,[10, 161, 174, 29, 142],⟨areaIndex (1,8,9),true,(221503/1000000)⟩⟩,
    ⟨.polynomial 53,[2, 162, 175, 25, 143],⟨areaIndex (7,8,9),true,(24193/200000)⟩⟩, ⟨.polynomial 69,[175, 1, 170, 31, 139],⟨areaIndex (3,8,9),true,(93001/1000000)⟩⟩,
    ⟨.polynomial 19,[33, 2, 0, 26, 136],⟨areaIndex (4,8,9),true,(130897/1000000)⟩⟩, ⟨.polynomial 20,[34, 2, 1, 25, 135],⟨areaIndex (3,7,8),true,(444161/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(444161/1000000)⟩, ⟨areaIndex (4,8,9),true,(130897/1000000)⟩, ⟨areaIndex (3,8,9),true,(93001/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(24193/200000)⟩, ⟨areaIndex (1,8,9),true,(221503/1000000)⟩, ⟨areaIndex (4,1,7),true,(220347/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(275747/1000000)⟩, ⟨areaIndex (0,6,7),true,(7669/50000)⟩, ⟨areaIndex (1,7,8),true,(548/3125)⟩,
    ⟨areaIndex (1,6,7),true,(28071/250000)⟩, ⟨areaIndex (3,1,6),true,(416801/1000000)⟩, ⟨areaIndex (1,6,9),true,(181497/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 21,[34, 154, 30, 14, 139],⟨areaIndex (1,6,8),true,(87769/500000)⟩⟩, ⟨.polynomial 22,[31, 9, 1, 0, 139],⟨areaIndex (6,7,8),true,(6601/40000)⟩⟩,
    ⟨.polynomial 55,[53, 4, 181, 34, 50],⟨areaIndex (0,3,9),true,(147231/500000)⟩⟩, ⟨.polynomial 70,[180, 7, 176, 35, 42],⟨areaIndex (3,8,9),true,(1473/15625)⟩⟩,
    ⟨.polynomial 29,[142, 8],⟨areaIndex (4,1,8),false,(65173/125000)⟩⟩, ⟨.polynomial 71,[31, 8],⟨areaIndex (3,7,8),true,(23583/50000)⟩⟩,
    ⟨.polynomial 0,[3, 185, 2],⟨areaIndex (0,3,8),true,(240867/500000)⟩⟩, ⟨.polynomial 58,[192, 14, 167],⟨areaIndex (0,4,7),true,(16969/50000)⟩⟩,
    ⟨.polynomial 61,[27, 177, 13],⟨areaIndex (3,4,1),true,(752751/1000000)⟩⟩, ⟨.polynomial 34,[179, 5, 10],⟨areaIndex (3,4,8),true,(318169/1000000)⟩⟩,
    ⟨.polynomial 2,[148, 6, 14],⟨areaIndex (3,1,9),false,(242181/500000)⟩⟩, ⟨.polynomial 35,[0, 180, 163],⟨areaIndex (3,7,9),false,(149181/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(149181/500000)⟩, ⟨areaIndex (3,1,9),false,(242181/500000)⟩, ⟨areaIndex (3,4,8),true,(318169/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(752751/1000000)⟩, ⟨areaIndex (0,4,7),true,(16969/50000)⟩, ⟨areaIndex (0,3,8),true,(240867/500000)⟩,
    ⟨areaIndex (3,7,8),true,(23583/50000)⟩, ⟨areaIndex (4,1,8),false,(65173/125000)⟩, ⟨areaIndex (3,8,9),true,(1473/15625)⟩,
    ⟨areaIndex (0,3,9),true,(147231/500000)⟩, ⟨areaIndex (6,7,8),true,(6601/40000)⟩, ⟨areaIndex (1,6,8),true,(87769/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 38,[30, 29, 11],⟨areaIndex (4,1,8),true,(97423/200000)⟩⟩, ⟨.polynomial 38,[8, 30, 12],⟨areaIndex (4,1,6),false,(20123/100000)⟩⟩,
    ⟨.polynomial 38,[9, 32, 13],⟨areaIndex (4,6,8),false,(35777/200000)⟩⟩, ⟨.polynomial 39,[175, 32, 13],⟨areaIndex (4,7,8),true,(402641/1000000)⟩⟩,
    ⟨.polynomial 6,[32, 6, 9, 7, 154],⟨areaIndex (0,3,4),true,(16303/31250)⟩⟩, ⟨.polynomial 72,[157, 5, 187, 11, 13],⟨areaIndex (3,4,7),false,(613937/1000000)⟩⟩,
    ⟨.polynomial 63,[1, 2, 10, 8, 0],⟨areaIndex (0,4,8),true,(518027/1000000)⟩⟩, ⟨.polynomial 63,[119, 1, 2, 3, 9],⟨areaIndex (0,4,7),false,(7113/15625)⟩⟩,
    ⟨.polynomial 9,[206, 180, 205, 25, 0],⟨areaIndex (4,1,6),true,(186793/1000000)⟩⟩, ⟨.polynomial 9,[1, 7, 206, 26, 181],⟨areaIndex (0,4,1),false,(191167/250000)⟩⟩,
    ⟨.polynomial 73,[207, 9, 3, 1, 7],⟨areaIndex (0,4,1),true,(198543/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(198543/250000)⟩, ⟨areaIndex (0,4,1),false,(191167/250000)⟩, ⟨areaIndex (4,1,6),true,(186793/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(7113/15625)⟩, ⟨areaIndex (0,4,8),true,(518027/1000000)⟩, ⟨areaIndex (3,4,7),false,(613937/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(16303/31250)⟩, ⟨areaIndex (4,7,8),true,(402641/1000000)⟩, ⟨areaIndex (4,6,8),false,(35777/200000)⟩,
    ⟨areaIndex (4,1,6),false,(20123/100000)⟩, ⟨areaIndex (4,1,8),true,(97423/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,4,1)) (low := (198543/250000)) (high := (191167/250000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpppm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
