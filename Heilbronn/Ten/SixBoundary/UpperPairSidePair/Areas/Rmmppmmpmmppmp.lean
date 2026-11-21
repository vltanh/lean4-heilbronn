module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpmmppmp

/-! Scalar-area row `rmmppmmpmmppmp` of the six-contact IIRR proof. -/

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


namespace rmmppmmpmmppmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩,
    ⟨areaIndex (2,1,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,4) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,2,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,2,8) 9)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,3,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (0,5,8) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,1,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨2,4,5,1,7⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨7,0,2,4,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨7,0,4,5,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.quad (0,9,8,4) [7] true)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause22 : Clause := [(rel22.index facts true).getD []]

def terms23 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply signed_clause hs terms23 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms24 : SignedPoly := [(-5,[(0,9,3)]), (-3,[(0,9,4)]), (-3,[(0,9,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply signed_clause hs terms24 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).1
  change min (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + min (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + min (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) ≤ 11*sarea (W 0) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 0) (W 9) (W 8) ≤ 5*sarea (W 0) (W 9) (W 8) := by
    have hd : 0 < sarea (W 0) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel25 : Relation := (.fan (0,4,9) 7)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (0,5,9) 7)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (2,4,5) 6)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (2,7,8) 9)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.fan (3,4,8) 9)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.fan (3,5,8) 9)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.fan (3,7,8) 9)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (0,3,4) 7)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.fan (0,3,5) 7)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨3,0,2,5,9⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨5,0,2,3,7⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (0,4,8) 7)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (2,4,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨7,0,2,5,9⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨7,0,4,5,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    clause23_holds p hs,
    clause24_holds p hs,
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[15, 50, 48],⟨areaIndex (2,4,7),false,(244573/500000)⟩⟩, ⟨.polynomial 1,[15, 47, 35],⟨areaIndex (0,2,7),false,(17441/62500)⟩⟩,
    ⟨.polynomial 1,[16, 52, 36],⟨areaIndex (0,5,7),false,(17441/62500)⟩⟩, ⟨.polynomial 2,[16, 45, 34],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩,
    ⟨.polynomial 3,[16, 46, 28],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 4,[15, 51, 49],⟨areaIndex (5,7,8),false,(316233/500000)⟩⟩,
    ⟨.polynomial 5,[11, 30, 23],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 6,[60, 44, 58, 48, 22],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 7,[46, 41, 45, 42, 17],⟨areaIndex (2,4,7),true,(146897/1000000)⟩⟩, ⟨.polynomial 8,[1, 37, 48, 38, 2],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩,
    ⟨.polynomial 9,[40, 34, 38, 36, 17],⟨areaIndex (3,5,9),true,(152181/1000000)⟩⟩, ⟨.polynomial 10,[63, 32, 60, 48, 22],⟨areaIndex (2,4,6),true,(110559/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(110559/1000000)⟩, ⟨areaIndex (3,5,9),true,(152181/1000000)⟩, ⟨areaIndex (2,3,4),true,(12151/100000)⟩,
    ⟨areaIndex (2,4,7),true,(146897/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(316233/500000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩,
    ⟨areaIndex (0,5,7),false,(17441/62500)⟩, ⟨areaIndex (0,2,7),false,(17441/62500)⟩, ⟨areaIndex (2,4,7),false,(244573/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[2, 31, 48, 40, 19],⟨areaIndex (2,4,9),true,(10923/100000)⟩⟩, ⟨.polynomial 12,[5, 33, 50, 38, 21],⟨areaIndex (2,1,7),true,(12273/125000)⟩⟩,
    ⟨.polynomial 13,[62, 46, 58, 5, 12],⟨areaIndex (4,7,8),true,(141937/1000000)⟩⟩, ⟨.polynomial 14,[63, 33, 58, 37, 12],⟨areaIndex (4,7,9),true,(4959/40000)⟩⟩,
    ⟨.polynomial 15,[50, 1, 48, 38, 15],⟨areaIndex (5,7,8),true,(93061/500000)⟩⟩, ⟨.polynomial 16,[64, 48, 59, 4, 21],⟨areaIndex (0,2,9),true,(116469/500000)⟩⟩,
    ⟨.polynomial 17,[65, 42, 60, 46, 13],⟨areaIndex (4,8,9),true,(94669/1000000)⟩⟩, ⟨.polynomial 17,[14, 23, 61, 47, 43],⟨areaIndex (0,4,9),false,(516067/1000000)⟩⟩,
    ⟨.polynomial 18,[65, 44, 62, 9, 15],⟨areaIndex (5,8,9),true,(10973/100000)⟩⟩, ⟨.polynomial 19,[49, 37, 45, 5, 25],⟨areaIndex (3,7,9),true,(26037/200000)⟩⟩,
    ⟨.polynomial 20,[29],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩, ⟨.polynomial 21,[27],⟨areaIndex (0,4,9),true,(147/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(147/500)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩, ⟨areaIndex (3,7,9),true,(26037/200000)⟩,
    ⟨areaIndex (5,8,9),true,(10973/100000)⟩, ⟨areaIndex (0,4,9),false,(516067/1000000)⟩, ⟨areaIndex (4,8,9),true,(94669/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(116469/500000)⟩, ⟨areaIndex (5,7,8),true,(93061/500000)⟩, ⟨areaIndex (4,7,9),true,(4959/40000)⟩,
    ⟨areaIndex (4,7,8),true,(141937/1000000)⟩, ⟨areaIndex (2,1,7),true,(12273/125000)⟩, ⟨areaIndex (2,4,9),true,(10923/100000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[31],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 23,[37, 67],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.polynomial 24,[2, 68],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[67, 18, 59, 30, 29, 28, 27],⟨areaIndex (2,7,9),true,(79213/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[3, 54, 31, 30, 29, 28],⟨areaIndex (3,5,9),true,(93/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[56, 51, 12, 32, 31, 30, 29],⟨areaIndex (5,7,9),true,(42281/250000)⟩⟩,
    ⟨.polynomial 0,[80, 78, 21],⟨areaIndex (0,2,4),true,(332897/1000000)⟩⟩, ⟨.polynomial 2,[13, 73, 62],⟨areaIndex (0,2,8),true,(209469/500000)⟩⟩,
    ⟨.polynomial 3,[5, 74, 56],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩, ⟨.polynomial 25,[81, 76, 17],⟨areaIndex (0,4,9),true,(12399/40000)⟩⟩,
    ⟨.polynomial 25,[14, 82, 77],⟨areaIndex (4,7,9),false,(330067/1000000)⟩⟩, ⟨.polynomial 26,[81, 78, 5],⟨areaIndex (0,5,9),true,(88781/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(88781/250000)⟩, ⟨areaIndex (4,7,9),false,(330067/1000000)⟩, ⟨areaIndex (0,4,9),true,(12399/40000)⟩,
    ⟨areaIndex (0,3,8),true,(2091/5000)⟩, ⟨areaIndex (0,2,8),true,(209469/500000)⟩, ⟨areaIndex (0,2,4),true,(332897/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(42281/250000)⟩, ⟨areaIndex (3,5,9),true,(93/500)⟩, ⟨areaIndex (2,7,9),true,(79213/500000)⟩,
    ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 27,[24, 71, 59],⟨areaIndex (2,4,5),true,(296559/1000000)⟩⟩, ⟨.polynomial 28,[9, 68, 53],⟨areaIndex (2,7,8),true,(172213/500000)⟩⟩,
    ⟨.polynomial 29,[66, 62, 19],⟨areaIndex (3,4,8),true,(280669/1000000)⟩⟩, ⟨.polynomial 30,[10, 63, 18],⟨areaIndex (3,5,8),true,(38873/100000)⟩⟩,
    ⟨.polynomial 31,[18, 64, 56],⟨areaIndex (3,7,8),true,(63237/200000)⟩⟩, ⟨.polynomial 32,[10, 85, 9, 89, 15],⟨areaIndex (0,2,7),true,(24191/200000)⟩⟩,
    ⟨.polynomial 33,[19, 86, 9, 90, 16],⟨areaIndex (0,3,7),true,(26423/200000)⟩⟩, ⟨.polynomial 7,[6, 29, 80, 77, 52],⟨areaIndex (2,4,7),true,(38011/250000)⟩⟩,
    ⟨.polynomial 34,[19, 3, 5, 71, 50],⟨areaIndex (3,4,7),true,(102057/500000)⟩⟩, ⟨.polynomial 9,[20, 69, 73, 5, 52],⟨areaIndex (3,5,9),true,(107963/500000)⟩⟩,
    ⟨.polynomial 13,[94, 8, 90, 2, 44],⟨areaIndex (4,7,8),true,(10341/62500)⟩⟩, ⟨.polynomial 14,[95, 17, 90, 69, 12],⟨areaIndex (0,5,7),true,(126263/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(126263/1000000)⟩, ⟨areaIndex (4,7,8),true,(10341/62500)⟩, ⟨areaIndex (3,5,9),true,(107963/500000)⟩,
    ⟨areaIndex (3,4,7),true,(102057/500000)⟩, ⟨areaIndex (2,4,7),true,(38011/250000)⟩, ⟨areaIndex (0,3,7),true,(26423/200000)⟩,
    ⟨areaIndex (0,2,7),true,(24191/200000)⟩, ⟨areaIndex (3,7,8),true,(63237/200000)⟩, ⟨areaIndex (3,5,8),true,(38873/100000)⟩,
    ⟨areaIndex (3,4,8),true,(280669/1000000)⟩, ⟨areaIndex (2,7,8),true,(172213/500000)⟩, ⟨areaIndex (2,4,5),true,(296559/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 14,[96, 18, 91, 70, 45],⟨areaIndex (4,7,9),true,(4667/31250)⟩⟩, ⟨.polynomial 15,[83, 2, 11, 71, 43],⟨areaIndex (2,4,7),true,(88133/500000)⟩⟩,
    ⟨.polynomial 15,[84, 3, 12, 72, 49],⟨areaIndex (5,7,8),true,(28489/125000)⟩⟩, ⟨.polynomial 35,[33, 79, 17, 90, 46],⟨areaIndex (2,4,9),true,(34541/250000)⟩⟩,
    ⟨.polynomial 16,[18, 83, 94, 0, 56],⟨areaIndex (0,2,9),true,(268883/1000000)⟩⟩, ⟨.polynomial 16,[19, 84, 95, 1, 49],⟨areaIndex (4,8,9),true,(10333/100000)⟩⟩,
    ⟨.polynomial 17,[20, 78, 96, 82, 58],⟨areaIndex (0,3,9),true,(48357/200000)⟩⟩, ⟨.polynomial 18,[19, 79, 97, 9, 50],⟨areaIndex (5,8,9),true,(5813/40000)⟩⟩,
    ⟨.polynomial 19,[84, 72, 80, 7, 60],⟨areaIndex (3,7,9),true,(72703/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[97, 7, 19, 60, 59, 58, 57],⟨areaIndex (2,7,9),true,(184279/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[85, 80, 7, 61, 60, 59, 58],⟨areaIndex (5,7,9),true,(180521/1000000)⟩⟩, ⟨.polynomial 0,[17, 107, 9],⟨areaIndex (0,2,4),true,(390221/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(390221/1000000)⟩, ⟨areaIndex (5,7,9),true,(180521/1000000)⟩, ⟨areaIndex (2,7,9),true,(184279/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(72703/500000)⟩, ⟨areaIndex (5,8,9),true,(5813/40000)⟩, ⟨areaIndex (0,3,9),true,(48357/200000)⟩,
    ⟨areaIndex (4,8,9),true,(10333/100000)⟩, ⟨areaIndex (0,2,9),true,(268883/1000000)⟩, ⟨areaIndex (2,4,9),true,(34541/250000)⟩,
    ⟨areaIndex (5,7,8),true,(28489/125000)⟩, ⟨areaIndex (2,4,7),true,(88133/500000)⟩, ⟨areaIndex (4,7,9),true,(4667/31250)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 0,[75, 18, 108],⟨areaIndex (2,4,7),false,(461191/1000000)⟩⟩, ⟨.polynomial 1,[75, 13, 95],⟨areaIndex (0,2,7),false,(245793/1000000)⟩⟩,
    ⟨.polynomial 1,[76, 20, 96],⟨areaIndex (0,5,7),false,(251101/1000000)⟩⟩, ⟨.polynomial 2,[10, 105, 94],⟨areaIndex (0,2,8),true,(454883/1000000)⟩⟩,
    ⟨.polynomial 36,[21, 112, 19],⟨areaIndex (0,3,4),true,(429229/1000000)⟩⟩, ⟨.polynomial 37,[22, 17, 92],⟨areaIndex (0,3,5),true,(175689/500000)⟩⟩,
    ⟨.polynomial 3,[11, 108, 90],⟨areaIndex (0,3,8),true,(85557/200000)⟩⟩, ⟨.polynomial 25,[115, 110, 18],⟨areaIndex (0,4,9),true,(20959/62500)⟩⟩,
    ⟨.polynomial 4,[78, 20, 112],⟨areaIndex (5,7,8),false,(599203/1000000)⟩⟩, ⟨.polynomial 26,[21, 112, 10],⟨areaIndex (0,5,9),true,(49973/125000)⟩⟩,
    ⟨.polynomial 28,[12, 101, 86],⟨areaIndex (2,7,8),true,(370279/1000000)⟩⟩, ⟨.polynomial 29,[99, 95, 17],⟨areaIndex (3,4,8),true,(28933/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(28933/100000)⟩, ⟨areaIndex (2,7,8),true,(370279/1000000)⟩, ⟨areaIndex (0,5,9),true,(49973/125000)⟩,
    ⟨areaIndex (5,7,8),false,(599203/1000000)⟩, ⟨areaIndex (0,4,9),true,(20959/62500)⟩, ⟨areaIndex (0,3,8),true,(85557/200000)⟩,
    ⟨areaIndex (0,3,5),true,(175689/500000)⟩, ⟨areaIndex (0,3,4),true,(429229/1000000)⟩, ⟨areaIndex (0,2,8),true,(454883/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(251101/1000000)⟩, ⟨areaIndex (0,2,7),false,(245793/1000000)⟩, ⟨areaIndex (2,4,7),false,(461191/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 30,[26, 96, 16],⟨areaIndex (3,5,8),true,(454251/1000000)⟩⟩, ⟨.polynomial 31,[16, 97, 89],⟨areaIndex (3,7,8),true,(165703/500000)⟩⟩,
    ⟨.polynomial 32,[14, 118, 10, 122, 48],⟨areaIndex (0,2,7),true,(135961/1000000)⟩⟩, ⟨.polynomial 33,[10, 119, 8, 123, 49],⟨areaIndex (0,3,7),true,(137877/1000000)⟩⟩,
    ⟨.polynomial 38,[129, 30, 10, 115, 71],⟨areaIndex (2,3,5),true,(144371/1000000)⟩⟩, ⟨.polynomial 34,[52, 3, 5, 104, 83],⟨areaIndex (3,4,7),true,(10667/50000)⟩⟩,
    ⟨.polynomial 9,[53, 102, 106, 5, 85],⟨areaIndex (3,5,9),true,(46759/200000)⟩⟩, ⟨.polynomial 39,[13, 113, 31, 2, 93],⟨areaIndex (3,5,7),true,(13683/125000)⟩⟩,
    ⟨.polynomial 40,[5, 102, 128, 114, 17],⟨areaIndex (2,4,7),true,(185511/1000000)⟩⟩, ⟨.polynomial 13,[129, 10, 125, 0, 19],⟨areaIndex (4,7,8),true,(52573/250000)⟩⟩,
    ⟨.polynomial 14,[130, 23, 125, 104, 47],⟨areaIndex (0,5,7),true,(5179/40000)⟩⟩, ⟨.polynomial 14,[131, 24, 126, 105, 20],⟨areaIndex (4,7,9),true,(10637/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(10637/62500)⟩, ⟨areaIndex (0,5,7),true,(5179/40000)⟩, ⟨areaIndex (4,7,8),true,(52573/250000)⟩,
    ⟨areaIndex (2,4,7),true,(185511/1000000)⟩, ⟨areaIndex (3,5,7),true,(13683/125000)⟩, ⟨areaIndex (3,5,9),true,(46759/200000)⟩,
    ⟨areaIndex (3,4,7),true,(10667/50000)⟩, ⟨areaIndex (2,3,5),true,(144371/1000000)⟩, ⟨areaIndex (0,3,7),true,(137877/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(135961/1000000)⟩, ⟨areaIndex (3,7,8),true,(165703/500000)⟩, ⟨areaIndex (3,5,8),true,(454251/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 15,[118, 2, 13, 106, 15],⟨areaIndex (2,4,7),true,(205047/1000000)⟩⟩, ⟨.polynomial 15,[119, 3, 14, 107, 24],⟨areaIndex (5,7,8),true,(33301/125000)⟩⟩,
    ⟨.polynomial 35,[33, 114, 18, 125, 81],⟨areaIndex (2,4,9),true,(19221/125000)⟩⟩, ⟨.polynomial 16,[19, 118, 129, 0, 91],⟨areaIndex (0,2,9),true,(293467/1000000)⟩⟩,
    ⟨.polynomial 16,[20, 119, 130, 1, 84],⟨areaIndex (4,8,9),true,(112777/1000000)⟩⟩, ⟨.polynomial 17,[21, 113, 131, 117, 93],⟨areaIndex (0,3,9),true,(128503/500000)⟩⟩,
    ⟨.polynomial 18,[20, 114, 132, 11, 85],⟨areaIndex (5,8,9),true,(80619/500000)⟩⟩, ⟨.polynomial 19,[119, 107, 115, 7, 95],⟨areaIndex (3,7,9),true,(31583/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[132, 7, 21, 95, 94, 93, 92],⟨areaIndex (2,7,9),true,(199179/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[13, 115, 7, 96, 95, 94, 93],⟨areaIndex (5,7,9),true,(24813/125000)⟩⟩,
    ⟨.polynomial 0,[19, 142, 9],⟨areaIndex (0,2,4),true,(54251/125000)⟩⟩, ⟨.polynomial 0,[110, 20, 143],⟨areaIndex (2,4,7),false,(89237/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(89237/200000)⟩, ⟨areaIndex (0,2,4),true,(54251/125000)⟩, ⟨areaIndex (5,7,9),true,(24813/125000)⟩,
    ⟨areaIndex (2,7,9),true,(199179/1000000)⟩, ⟨areaIndex (3,7,9),true,(31583/200000)⟩, ⟨areaIndex (5,8,9),true,(80619/500000)⟩,
    ⟨areaIndex (0,3,9),true,(128503/500000)⟩, ⟨areaIndex (4,8,9),true,(112777/1000000)⟩, ⟨areaIndex (0,2,9),true,(293467/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(19221/125000)⟩, ⟨areaIndex (5,7,8),true,(33301/125000)⟩, ⟨areaIndex (2,4,7),true,(205047/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 1,[110, 13, 130],⟨areaIndex (0,2,7),false,(242581/1000000)⟩⟩, ⟨.polynomial 1,[111, 22, 131],⟨areaIndex (0,5,7),false,(47219/200000)⟩⟩,
    ⟨.polynomial 2,[10, 140, 129],⟨areaIndex (0,2,8),true,(479467/1000000)⟩⟩, ⟨.polynomial 36,[23, 147, 21],⟨areaIndex (0,3,4),true,(444217/1000000)⟩⟩,
    ⟨.polynomial 37,[24, 17, 20],⟨areaIndex (0,3,5),true,(23551/62500)⟩⟩, ⟨.polynomial 3,[11, 143, 125],⟨areaIndex (0,3,8),true,(221503/500000)⟩⟩,
    ⟨.polynomial 25,[150, 145, 18],⟨areaIndex (0,4,9),true,(11131/31250)⟩⟩, ⟨.polynomial 4,[113, 20, 147],⟨areaIndex (5,7,8),false,(595991/1000000)⟩⟩,
    ⟨.polynomial 26,[21, 147, 10],⟨areaIndex (0,5,9),true,(420979/1000000)⟩⟩, ⟨.polynomial 28,[12, 136, 121],⟨areaIndex (2,7,8),true,(385179/1000000)⟩⟩,
    ⟨.polynomial 29,[134, 130, 17],⟨areaIndex (3,4,8),true,(298777/1000000)⟩⟩, ⟨.polynomial 30,[28, 131, 16],⟨areaIndex (3,5,8),true,(488033/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(488033/1000000)⟩, ⟨areaIndex (3,4,8),true,(298777/1000000)⟩, ⟨areaIndex (2,7,8),true,(385179/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(420979/1000000)⟩, ⟨areaIndex (5,7,8),false,(595991/1000000)⟩, ⟨areaIndex (0,4,9),true,(11131/31250)⟩,
    ⟨areaIndex (0,3,8),true,(221503/500000)⟩, ⟨areaIndex (0,3,5),true,(23551/62500)⟩, ⟨areaIndex (0,3,4),true,(444217/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(479467/1000000)⟩, ⟨areaIndex (0,5,7),false,(47219/200000)⟩, ⟨areaIndex (0,2,7),false,(242581/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 31,[16, 132, 124],⟨areaIndex (3,7,8),true,(68783/200000)⟩⟩, ⟨.polynomial 32,[14, 153, 10, 157, 83],⟨areaIndex (0,2,7),true,(1837/12500)⟩⟩,
    ⟨.polynomial 33,[10, 154, 8, 158, 84],⟨areaIndex (0,3,7),true,(142737/1000000)⟩⟩, ⟨.polynomial 38,[164, 32, 10, 150, 106],⟨areaIndex (2,3,5),true,(155393/1000000)⟩⟩,
    ⟨.polynomial 34,[87, 3, 5, 32, 118],⟨areaIndex (3,4,7),true,(911/4000)⟩⟩, ⟨.polynomial 9,[88, 137, 141, 5, 120],⟨areaIndex (3,5,9),true,(243009/1000000)⟩⟩,
    ⟨.polynomial 39,[13, 148, 31, 2, 128],⟨areaIndex (3,5,7),true,(14827/125000)⟩⟩, ⟨.polynomial 40,[5, 137, 163, 149, 17],⟨areaIndex (2,4,7),true,(2103/10000)⟩⟩,
    ⟨.polynomial 13,[164, 10, 160, 0, 19],⟨areaIndex (4,7,8),true,(228293/1000000)⟩⟩, ⟨.polynomial 14,[165, 23, 160, 139, 82],⟨areaIndex (0,5,7),true,(134541/1000000)⟩⟩,
    ⟨.polynomial 14,[166, 24, 161, 140, 20],⟨areaIndex (4,7,9),true,(188093/1000000)⟩⟩, ⟨.polynomial 15,[153, 2, 13, 141, 15],⟨areaIndex (2,4,7),true,(3374/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(3374/15625)⟩, ⟨areaIndex (4,7,9),true,(188093/1000000)⟩, ⟨areaIndex (0,5,7),true,(134541/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(228293/1000000)⟩, ⟨areaIndex (2,4,7),true,(2103/10000)⟩, ⟨areaIndex (3,5,7),true,(14827/125000)⟩,
    ⟨areaIndex (3,5,9),true,(243009/1000000)⟩, ⟨areaIndex (3,4,7),true,(911/4000)⟩, ⟨areaIndex (2,3,5),true,(155393/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(142737/1000000)⟩, ⟨areaIndex (0,2,7),true,(1837/12500)⟩, ⟨areaIndex (3,7,8),true,(68783/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 15,[154, 3, 14, 142, 24],⟨areaIndex (5,7,8),true,(72109/250000)⟩⟩, ⟨.polynomial 35,[33, 149, 18, 160, 116],⟨areaIndex (2,4,9),true,(16533/100000)⟩⟩,
    ⟨.polynomial 16,[19, 153, 164, 0, 126],⟨areaIndex (0,2,9),true,(312913/1000000)⟩⟩, ⟨.polynomial 16,[20, 154, 165, 1, 119],⟨areaIndex (4,8,9),true,(481/4000)⟩⟩,
    ⟨.polynomial 16,[120, 128, 166, 2, 155],⟨areaIndex (0,4,9),false,(5069/10000)⟩⟩, ⟨.polynomial 17,[22, 149, 167, 153, 129],⟨areaIndex (0,3,9),true,(53903/200000)⟩⟩,
    ⟨.polynomial 18,[21, 150, 168, 12, 121],⟨areaIndex (5,8,9),true,(10561/62500)⟩⟩, ⟨.polynomial 41,[5, 143, 158, 8, 131],⟨areaIndex (2,7,9),true,(212053/1000000)⟩⟩,
    ⟨.polynomial 19,[156, 144, 152, 9, 132],⟨areaIndex (3,7,9),true,(33731/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[14, 151, 8, 132, 131, 130, 129],⟨areaIndex (5,7,9),true,(208671/1000000)⟩⟩,
    ⟨.polynomial 0,[20, 178, 10],⟨areaIndex (0,2,4),true,(56987/125000)⟩⟩, ⟨.polynomial 0,[146, 21, 179],⟨areaIndex (2,4,7),false,(217593/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(217593/500000)⟩, ⟨areaIndex (0,2,4),true,(56987/125000)⟩, ⟨areaIndex (5,7,9),true,(208671/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(33731/200000)⟩, ⟨areaIndex (2,7,9),true,(212053/1000000)⟩, ⟨areaIndex (5,8,9),true,(10561/62500)⟩,
    ⟨areaIndex (0,3,9),true,(53903/200000)⟩, ⟨areaIndex (0,4,9),false,(5069/10000)⟩, ⟨areaIndex (4,8,9),true,(481/4000)⟩,
    ⟨areaIndex (0,2,9),true,(312913/1000000)⟩, ⟨areaIndex (2,4,9),true,(16533/100000)⟩, ⟨areaIndex (5,7,8),true,(72109/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 1,[146, 14, 166],⟨areaIndex (0,2,7),false,(47503/200000)⟩⟩, ⟨.polynomial 1,[147, 23, 167],⟨areaIndex (0,5,7),false,(28137/125000)⟩⟩,
    ⟨.polynomial 2,[11, 176, 165],⟨areaIndex (0,2,8),true,(498913/1000000)⟩⟩, ⟨.polynomial 36,[24, 183, 22],⟨areaIndex (0,3,4),true,(463487/1000000)⟩⟩,
    ⟨.polynomial 37,[25, 18, 21],⟨areaIndex (0,3,5),true,(197947/500000)⟩⟩, ⟨.polynomial 3,[11, 179, 161],⟨areaIndex (0,3,8),true,(91103/200000)⟩⟩,
    ⟨.polynomial 25,[186, 181, 19],⟨areaIndex (0,4,9),true,(374093/1000000)⟩⟩, ⟨.polynomial 25,[14, 187, 182],⟨areaIndex (4,7,9),false,(3209/10000)⟩⟩,
    ⟨.polynomial 26,[22, 183, 10],⟨areaIndex (0,5,9),true,(109053/250000)⟩⟩, ⟨.polynomial 28,[13, 172, 157],⟨areaIndex (2,7,8),true,(398053/1000000)⟩⟩,
    ⟨.polynomial 29,[170, 166, 18],⟨areaIndex (3,4,8),true,(49/160)⟩⟩, ⟨.polynomial 30,[29, 167, 16],⟨areaIndex (3,5,8),true,(100997/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(100997/200000)⟩, ⟨areaIndex (3,4,8),true,(49/160)⟩, ⟨areaIndex (2,7,8),true,(398053/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(109053/250000)⟩, ⟨areaIndex (4,7,9),false,(3209/10000)⟩, ⟨areaIndex (0,4,9),true,(374093/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(91103/200000)⟩, ⟨areaIndex (0,3,5),true,(197947/500000)⟩, ⟨areaIndex (0,3,4),true,(463487/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(498913/1000000)⟩, ⟨areaIndex (0,5,7),false,(28137/125000)⟩, ⟨areaIndex (0,2,7),false,(47503/200000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 31,[15, 168, 160],⟨areaIndex (3,7,8),true,(70931/200000)⟩⟩, ⟨.polynomial 32,[14, 189, 10, 193, 119],⟨areaIndex (0,2,7),true,(15361/100000)⟩⟩,
    ⟨.polynomial 33,[10, 190, 8, 194, 120],⟨areaIndex (0,3,7),true,(147849/1000000)⟩⟩, ⟨.polynomial 38,[200, 33, 10, 186, 142],⟨areaIndex (2,3,5),true,(5081/31250)⟩⟩,
    ⟨.polynomial 34,[123, 3, 5, 33, 154],⟨areaIndex (3,4,7),true,(238319/1000000)⟩⟩, ⟨.polynomial 9,[124, 173, 177, 5, 156],⟨areaIndex (3,5,9),true,(15477/62500)⟩⟩,
    ⟨.polynomial 39,[13, 184, 32, 2, 164],⟨areaIndex (3,5,7),true,(126207/1000000)⟩⟩, ⟨.polynomial 40,[5, 173, 199, 185, 17],⟨areaIndex (2,4,7),true,(114409/500000)⟩⟩,
    ⟨.polynomial 13,[200, 10, 196, 0, 19],⟨areaIndex (4,7,8),true,(245453/1000000)⟩⟩, ⟨.polynomial 14,[201, 23, 196, 175, 13],⟨areaIndex (0,5,7),true,(141331/1000000)⟩⟩,
    ⟨.polynomial 14,[202, 24, 197, 176, 20],⟨areaIndex (4,7,9),true,(50371/250000)⟩⟩, ⟨.polynomial 15,[189, 2, 13, 177, 23],⟨areaIndex (5,7,8),true,(307647/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(307647/1000000)⟩, ⟨areaIndex (4,7,9),true,(50371/250000)⟩, ⟨areaIndex (0,5,7),true,(141331/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(245453/1000000)⟩, ⟨areaIndex (2,4,7),true,(114409/500000)⟩, ⟨areaIndex (3,5,7),true,(126207/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(15477/62500)⟩, ⟨areaIndex (3,4,7),true,(238319/1000000)⟩, ⟨areaIndex (2,3,5),true,(5081/31250)⟩,
    ⟨areaIndex (0,3,7),true,(147849/1000000)⟩, ⟨areaIndex (0,2,7),true,(15361/100000)⟩, ⟨areaIndex (3,7,8),true,(70931/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 35,[33, 184, 17, 195, 151],⟨areaIndex (2,4,9),true,(87417/500000)⟩⟩, ⟨.polynomial 42,[34, 7, 16, 196, 152],⟨areaIndex (2,5,9),true,(40381/125000)⟩⟩,
    ⟨.polynomial 16,[19, 189, 200, 1, 162],⟨areaIndex (0,2,9),true,(82339/250000)⟩⟩, ⟨.polynomial 16,[155, 163, 201, 2, 190],⟨areaIndex (0,4,9),false,(124349/250000)⟩⟩,
    ⟨.polynomial 43,[19, 191, 202, 2, 156],⟨areaIndex (5,8,9),true,(175067/1000000)⟩⟩, ⟨.polynomial 17,[22, 185, 203, 189, 165],⟨areaIndex (0,3,9),true,(56051/200000)⟩⟩,
    ⟨.polynomial 41,[5, 178, 193, 7, 166],⟨areaIndex (2,7,9),true,(22579/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[12, 185, 7, 166, 165, 164, 163],⟨areaIndex (5,7,9),true,(217361/1000000)⟩⟩,
    ⟨.polynomial 0,[18, 212, 12],⟨areaIndex (0,2,4),true,(118857/250000)⟩⟩, ⟨.polynomial 0,[180, 19, 213],⟨areaIndex (2,4,7),false,(53567/125000)⟩⟩,
    ⟨.polynomial 1,[180, 12, 200],⟨areaIndex (0,2,7),false,(9229/40000)⟩⟩, ⟨.polynomial 1,[181, 21, 201],⟨areaIndex (0,5,7),false,(109223/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(109223/500000)⟩, ⟨areaIndex (0,2,7),false,(9229/40000)⟩, ⟨areaIndex (2,4,7),false,(53567/125000)⟩,
    ⟨areaIndex (0,2,4),true,(118857/250000)⟩, ⟨areaIndex (5,7,9),true,(217361/1000000)⟩, ⟨areaIndex (2,7,9),true,(22579/100000)⟩,
    ⟨areaIndex (0,3,9),true,(56051/200000)⟩, ⟨areaIndex (5,8,9),true,(175067/1000000)⟩, ⟨areaIndex (0,4,9),false,(124349/250000)⟩,
    ⟨areaIndex (0,2,9),true,(82339/250000)⟩, ⟨areaIndex (2,5,9),true,(40381/125000)⟩, ⟨areaIndex (2,4,9),true,(87417/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 2,[9, 210, 199],⟨areaIndex (0,2,8),true,(128839/250000)⟩⟩, ⟨.polynomial 36,[22, 217, 20],⟨areaIndex (0,3,4),true,(7487/15625)⟩⟩,
    ⟨.polynomial 37,[23, 16, 19],⟨areaIndex (0,3,5),true,(415387/1000000)⟩⟩, ⟨.polynomial 3,[9, 213, 195],⟨areaIndex (0,3,8),true,(93251/200000)⟩⟩,
    ⟨.polynomial 25,[220, 215, 17],⟨areaIndex (0,4,9),true,(96871/250000)⟩⟩, ⟨.polynomial 25,[13, 221, 216],⟨areaIndex (4,7,9),false,(77849/250000)⟩⟩,
    ⟨.polynomial 26,[20, 217, 10],⟨areaIndex (0,5,9),true,(112923/250000)⟩⟩, ⟨.polynomial 28,[12, 206, 191],⟨areaIndex (2,7,8),true,(41179/100000)⟩⟩,
    ⟨.polynomial 30,[26, 200, 15],⟨areaIndex (3,5,8),true,(515699/1000000)⟩⟩, ⟨.polynomial 32,[12, 221, 8, 225, 151],⟨areaIndex (0,2,7),true,(79699/500000)⟩⟩,
    ⟨.polynomial 33,[8, 222, 6, 226, 152],⟨areaIndex (0,3,7),true,(1521/10000)⟩⟩, ⟨.polynomial 38,[232, 29, 8, 218, 174],⟨areaIndex (2,3,5),true,(16873/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(16873/100000)⟩, ⟨areaIndex (0,3,7),true,(1521/10000)⟩, ⟨areaIndex (0,2,7),true,(79699/500000)⟩,
    ⟨areaIndex (3,5,8),true,(515699/1000000)⟩, ⟨areaIndex (2,7,8),true,(41179/100000)⟩, ⟨areaIndex (0,5,9),true,(112923/250000)⟩,
    ⟨areaIndex (4,7,9),false,(77849/250000)⟩, ⟨areaIndex (0,4,9),true,(96871/250000)⟩, ⟨areaIndex (0,3,8),true,(93251/200000)⟩,
    ⟨areaIndex (0,3,5),true,(415387/1000000)⟩, ⟨areaIndex (0,3,4),true,(7487/15625)⟩, ⟨areaIndex (0,2,8),true,(128839/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 9,[155, 204, 208, 3, 187],⟨areaIndex (3,5,9),true,(125277/500000)⟩⟩, ⟨.polynomial 39,[10, 215, 27, 1, 195],⟨areaIndex (3,5,7),true,(16793/125000)⟩⟩,
    ⟨.polynomial 40,[4, 204, 230, 216, 14],⟨areaIndex (2,4,7),true,(30397/125000)⟩⟩, ⟨.polynomial 13,[231, 7, 227, 0, 16],⟨areaIndex (4,7,8),true,(264001/1000000)⟩⟩,
    ⟨.polynomial 44,[5, 206, 232, 2, 16],⟨areaIndex (3,4,7),true,(251457/1000000)⟩⟩, ⟨.polynomial 14,[233, 21, 228, 207, 11],⟨areaIndex (0,5,7),true,(1853/12500)⟩⟩,
    ⟨.polynomial 14,[234, 22, 229, 208, 18],⟨areaIndex (4,7,9),true,(105659/500000)⟩⟩, ⟨.polynomial 15,[221, 3, 11, 209, 21],⟨areaIndex (5,7,8),true,(32539/100000)⟩⟩,
    ⟨.polynomial 35,[29, 216, 15, 227, 183],⟨areaIndex (2,4,9),true,(91213/500000)⟩⟩, ⟨.polynomial 42,[30, 8, 14, 228, 184],⟨areaIndex (2,5,9),true,(85191/250000)⟩⟩,
    ⟨.polynomial 16,[17, 221, 232, 1, 194],⟨areaIndex (0,2,9),true,(170973/500000)⟩⟩, ⟨.polynomial 16,[18, 222, 233, 2, 187],⟨areaIndex (4,8,9),true,(131407/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(131407/1000000)⟩, ⟨areaIndex (0,2,9),true,(170973/500000)⟩, ⟨areaIndex (2,5,9),true,(85191/250000)⟩,
    ⟨areaIndex (2,4,9),true,(91213/500000)⟩, ⟨areaIndex (5,7,8),true,(32539/100000)⟩, ⟨areaIndex (4,7,9),true,(105659/500000)⟩,
    ⟨areaIndex (0,5,7),true,(1853/12500)⟩, ⟨areaIndex (3,4,7),true,(251457/1000000)⟩, ⟨areaIndex (4,7,8),true,(264001/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(30397/125000)⟩, ⟨areaIndex (3,5,7),true,(16793/125000)⟩, ⟨areaIndex (3,5,9),true,(125277/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 16,[188, 196, 234, 3, 223],⟨areaIndex (0,4,9),false,(122451/250000)⟩⟩, ⟨.polynomial 43,[18, 224, 235, 3, 189],⟨areaIndex (5,8,9),true,(182721/1000000)⟩⟩,
    ⟨.polynomial 17,[21, 218, 236, 222, 198],⟨areaIndex (0,3,9),true,(28829/100000)⟩⟩, ⟨.polynomial 41,[6, 211, 226, 8, 199],⟨areaIndex (2,7,9),true,(118123/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[14, 218, 8, 199, 198, 197, 196],⟨areaIndex (5,7,9),true,(225899/1000000)⟩⟩, ⟨.polynomial 0,[19, 245, 14],⟨areaIndex (0,2,4),true,(247787/500000)⟩⟩,
    ⟨.polynomial 0,[213, 20, 246],⟨areaIndex (2,4,7),false,(105687/250000)⟩⟩, ⟨.polynomial 1,[213, 13, 233],⟨areaIndex (0,2,7),false,(27977/125000)⟩⟩,
    ⟨.polynomial 1,[214, 22, 234],⟨areaIndex (0,5,7),false,(106329/500000)⟩⟩, ⟨.polynomial 2,[10, 243, 232],⟨areaIndex (0,2,8),true,(263973/500000)⟩⟩,
    ⟨.polynomial 36,[23, 250, 17],⟨areaIndex (0,3,4),true,(496557/1000000)⟩⟩, ⟨.polynomial 37,[24, 17, 21],⟨areaIndex (0,3,5),true,(108671/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(108671/250000)⟩, ⟨areaIndex (0,3,4),true,(496557/1000000)⟩, ⟨areaIndex (0,2,8),true,(263973/500000)⟩,
    ⟨areaIndex (0,5,7),false,(106329/500000)⟩, ⟨areaIndex (0,2,7),false,(27977/125000)⟩, ⟨areaIndex (2,4,7),false,(105687/250000)⟩,
    ⟨areaIndex (0,2,4),true,(247787/500000)⟩, ⟨areaIndex (5,7,9),true,(225899/1000000)⟩, ⟨areaIndex (2,7,9),true,(118123/500000)⟩,
    ⟨areaIndex (0,3,9),true,(28829/100000)⟩, ⟨areaIndex (5,8,9),true,(182721/1000000)⟩, ⟨areaIndex (0,4,9),false,(122451/250000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 3,[9, 246, 228],⟨areaIndex (0,3,8),true,(47429/100000)⟩⟩, ⟨.polynomial 45,[253, 249, 21],⟨areaIndex (0,4,8),true,(450001/1000000)⟩⟩,
    ⟨.polynomial 25,[254, 249, 19],⟨areaIndex (0,4,9),true,(198659/500000)⟩⟩, ⟨.polynomial 25,[14, 255, 250],⟨areaIndex (4,7,9),false,(75951/250000)⟩⟩,
    ⟨.polynomial 46,[19, 239, 16],⟨areaIndex (2,4,8),true,(406833/1000000)⟩⟩, ⟨.polynomial 28,[13, 240, 225],⟨areaIndex (2,7,8),true,(211123/500000)⟩⟩,
    ⟨.polynomial 30,[29, 234, 16],⟨areaIndex (3,5,8),true,(21051/40000)⟩⟩, ⟨.polynomial 32,[13, 255, 9, 259, 185],⟨areaIndex (0,2,7),true,(20583/125000)⟩⟩,
    ⟨.polynomial 33,[9, 256, 7, 260, 186],⟨areaIndex (0,3,7),true,(15619/100000)⟩⟩, ⟨.polynomial 38,[266, 32, 9, 252, 208],⟨areaIndex (2,3,5),true,(10899/62500)⟩⟩,
    ⟨.polynomial 9,[189, 238, 242, 3, 221],⟨areaIndex (3,5,9),true,(126719/500000)⟩⟩, ⟨.polynomial 39,[11, 249, 29, 1, 229],⟨areaIndex (3,5,7),true,(8907/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8907/62500)⟩, ⟨areaIndex (3,5,9),true,(126719/500000)⟩, ⟨areaIndex (2,3,5),true,(10899/62500)⟩,
    ⟨areaIndex (0,3,7),true,(15619/100000)⟩, ⟨areaIndex (0,2,7),true,(20583/125000)⟩, ⟨areaIndex (3,5,8),true,(21051/40000)⟩,
    ⟨areaIndex (2,7,8),true,(211123/500000)⟩, ⟨areaIndex (2,4,8),true,(406833/1000000)⟩, ⟨areaIndex (4,7,9),false,(75951/250000)⟩,
    ⟨areaIndex (0,4,9),true,(198659/500000)⟩, ⟨areaIndex (0,4,8),true,(450001/1000000)⟩, ⟨areaIndex (0,3,8),true,(47429/100000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 40,[4, 238, 264, 250, 15],⟨areaIndex (2,4,7),true,(4011/15625)⟩⟩, ⟨.polynomial 13,[265, 7, 261, 0, 17],⟨areaIndex (4,7,8),true,(282117/1000000)⟩⟩,
    ⟨.polynomial 14,[266, 21, 261, 240, 10],⟨areaIndex (0,5,7),true,(77279/500000)⟩⟩, ⟨.polynomial 14,[267, 22, 262, 241, 18],⟨areaIndex (4,7,9),true,(220803/1000000)⟩⟩,
    ⟨.polynomial 15,[254, 2, 10, 242, 21],⟨areaIndex (5,7,8),true,(340731/1000000)⟩⟩, ⟨.polynomial 47,[15, 252, 263, 12, 234],⟨areaIndex (4,8,9),true,(33803/250000)⟩⟩,
    ⟨.polynomial 47,[235, 226, 264, 13, 253],⟨areaIndex (0,4,8),false,(575397/1000000)⟩⟩, ⟨.polynomial 35,[32, 251, 16, 262, 218],⟨areaIndex (2,4,9),true,(188133/1000000)⟩⟩,
    ⟨.polynomial 16,[17, 255, 266, 0, 228],⟨areaIndex (0,2,9),true,(35127/100000)⟩⟩, ⟨.polynomial 16,[221, 229, 267, 1, 256],⟨areaIndex (0,4,9),false,(484097/1000000)⟩⟩,
    ⟨.polynomial 41,[2, 242, 257, 6, 230],⟨areaIndex (2,7,9),true,(245361/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[11, 249, 6, 230, 229, 228, 227],⟨areaIndex (5,7,9),true,(46759/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(46759/200000)⟩, ⟨areaIndex (2,7,9),true,(245361/1000000)⟩, ⟨areaIndex (0,4,9),false,(484097/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(35127/100000)⟩, ⟨areaIndex (2,4,9),true,(188133/1000000)⟩, ⟨areaIndex (0,4,8),false,(575397/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(33803/250000)⟩, ⟨areaIndex (5,7,8),true,(340731/1000000)⟩, ⟨areaIndex (4,7,9),true,(220803/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(77279/500000)⟩, ⟨areaIndex (4,7,8),true,(282117/1000000)⟩, ⟨areaIndex (2,4,7),true,(4011/15625)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 0,[16, 276, 11],⟨areaIndex (0,2,4),true,(8037/15625)⟩⟩, ⟨.polynomial 0,[244, 17, 277],⟨areaIndex (2,4,7),false,(208741/500000)⟩⟩,
    ⟨.polynomial 1,[244, 11, 264],⟨areaIndex (0,2,7),false,(108749/500000)⟩⟩, ⟨.polynomial 1,[245, 19, 265],⟨areaIndex (0,5,7),false,(6481/31250)⟩⟩,
    ⟨.polynomial 2,[7, 274, 263],⟨areaIndex (0,2,8),true,(53727/100000)⟩⟩, ⟨.polynomial 37,[20, 14, 17],⟨areaIndex (0,3,5),true,(22663/50000)⟩⟩,
    ⟨.polynomial 45,[282, 278, 16],⟨areaIndex (0,4,8),true,(468117/1000000)⟩⟩, ⟨.polynomial 25,[283, 278, 15],⟨areaIndex (0,4,9),true,(406803/1000000)⟩⟩,
    ⟨.polynomial 25,[10, 284, 279],⟨areaIndex (4,7,9),false,(298097/1000000)⟩⟩, ⟨.polynomial 46,[13, 268, 15],⟨areaIndex (2,4,8),true,(83269/200000)⟩⟩,
    ⟨.polynomial 28,[11, 269, 254],⟨areaIndex (2,7,8),true,(431361/1000000)⟩⟩, ⟨.polynomial 32,[10, 283, 6, 287, 16],⟨areaIndex (0,2,7),true,(169973/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(169973/1000000)⟩, ⟨areaIndex (2,7,8),true,(431361/1000000)⟩, ⟨areaIndex (2,4,8),true,(83269/200000)⟩,
    ⟨areaIndex (4,7,9),false,(298097/1000000)⟩, ⟨areaIndex (0,4,9),true,(406803/1000000)⟩, ⟨areaIndex (0,4,8),true,(468117/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(22663/50000)⟩, ⟨areaIndex (0,2,8),true,(53727/100000)⟩, ⟨areaIndex (0,5,7),false,(6481/31250)⟩,
    ⟨areaIndex (0,2,7),false,(108749/500000)⟩, ⟨areaIndex (2,4,7),false,(208741/500000)⟩, ⟨areaIndex (0,2,4),true,(8037/15625)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 38,[293, 25, 6, 279, 235],⟨areaIndex (2,3,5),true,(35969/200000)⟩⟩, ⟨.polynomial 39,[7, 275, 22, 0, 255],⟨areaIndex (3,5,7),true,(150411/1000000)⟩⟩,
    ⟨.polynomial 40,[2, 264, 290, 276, 10],⟨areaIndex (2,4,7),true,(67591/250000)⟩⟩, ⟨.polynomial 13,[291, 4, 287, 0, 12],⟨areaIndex (4,7,8),true,(6001/20000)⟩⟩,
    ⟨.polynomial 14,[292, 16, 287, 266, 7],⟨areaIndex (0,5,7),true,(159981/1000000)⟩⟩, ⟨.polynomial 14,[293, 17, 288, 267, 13],⟨areaIndex (4,7,9),true,(4599/20000)⟩⟩,
    ⟨.polynomial 15,[280, 2, 7, 268, 16],⟨areaIndex (5,7,8),true,(71023/200000)⟩⟩, ⟨.polynomial 47,[12, 278, 289, 9, 260],⟨areaIndex (4,8,9),true,(139571/1000000)⟩⟩,
    ⟨.polynomial 47,[261, 252, 290, 10, 279],⟨areaIndex (0,4,8),false,(113177/200000)⟩⟩, ⟨.polynomial 35,[24, 277, 13, 288, 244],⟨areaIndex (2,4,9),true,(4823/25000)⟩⟩,
    ⟨.polynomial 16,[14, 281, 292, 0, 254],⟨areaIndex (0,2,9),true,(359833/1000000)⟩⟩, ⟨.polynomial 16,[247, 255, 293, 1, 282],⟨areaIndex (0,4,9),false,(47931/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(47931/100000)⟩, ⟨areaIndex (0,2,9),true,(359833/1000000)⟩, ⟨areaIndex (2,4,9),true,(4823/25000)⟩,
    ⟨areaIndex (0,4,8),false,(113177/200000)⟩, ⟨areaIndex (4,8,9),true,(139571/1000000)⟩, ⟨areaIndex (5,7,8),true,(71023/200000)⟩,
    ⟨areaIndex (4,7,9),true,(4599/20000)⟩, ⟨areaIndex (0,5,7),true,(159981/1000000)⟩, ⟨areaIndex (4,7,8),true,(6001/20000)⟩,
    ⟨areaIndex (2,4,7),true,(67591/250000)⟩, ⟨areaIndex (3,5,7),true,(150411/1000000)⟩, ⟨areaIndex (2,3,5),true,(35969/200000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 41,[2, 268, 283, 6, 256],⟨areaIndex (2,7,9),true,(126861/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[11, 275, 6, 256, 255, 254, 253],⟨areaIndex (5,7,9),true,(241309/1000000)⟩⟩,
    ⟨.polynomial 0,[14, 302, 11],⟨areaIndex (0,2,4),true,(533337/1000000)⟩⟩, ⟨.polynomial 1,[269, 10, 289],⟨areaIndex (0,2,7),false,(8483/40000)⟩⟩,
    ⟨.polynomial 1,[270, 16, 290],⟨areaIndex (0,5,7),false,(202083/1000000)⟩⟩, ⟨.polynomial 2,[6, 299, 288],⟨areaIndex (0,2,8),true,(545833/1000000)⟩⟩,
    ⟨.polynomial 45,[306, 302, 14],⟨areaIndex (0,4,8),true,(9721/20000)⟩⟩, ⟨.polynomial 45,[10, 307, 303],⟨areaIndex (4,7,8),false,(75977/200000)⟩⟩,
    ⟨.polynomial 25,[308, 303, 14],⟨areaIndex (0,4,9),true,(8319/20000)⟩⟩, ⟨.polynomial 25,[9, 309, 304],⟨areaIndex (4,7,9),false,(29331/100000)⟩⟩,
    ⟨.polynomial 46,[12, 293, 14],⟨areaIndex (2,4,8),true,(425491/1000000)⟩⟩, ⟨.polynomial 28,[10, 294, 279],⟨areaIndex (2,7,8),true,(219861/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(219861/500000)⟩, ⟨areaIndex (2,4,8),true,(425491/1000000)⟩, ⟨areaIndex (4,7,9),false,(29331/100000)⟩,
    ⟨areaIndex (0,4,9),true,(8319/20000)⟩, ⟨areaIndex (4,7,8),false,(75977/200000)⟩, ⟨areaIndex (0,4,8),true,(9721/20000)⟩,
    ⟨areaIndex (0,2,8),true,(545833/1000000)⟩, ⟨areaIndex (0,5,7),false,(202083/1000000)⟩, ⟨areaIndex (0,2,7),false,(8483/40000)⟩,
    ⟨areaIndex (0,2,4),true,(533337/1000000)⟩, ⟨areaIndex (5,7,9),true,(241309/1000000)⟩, ⟨areaIndex (2,7,9),true,(126861/500000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 29,[271, 292, 16],⟨areaIndex (3,8,9),false,(108429/1000000)⟩⟩, ⟨.polynomial 32,[10, 309, 7, 313, 16],⟨areaIndex (0,2,7),true,(35471/200000)⟩⟩,
    ⟨.polynomial 40,[0, 288, 314, 300, 9],⟨areaIndex (2,4,7),true,(287659/1000000)⟩⟩, ⟨.polynomial 13,[315, 3, 311, 0, 7],⟨areaIndex (0,2,7),true,(17807/100000)⟩⟩,
    ⟨.polynomial 13,[316, 4, 312, 1, 12],⟨areaIndex (4,7,8),true,(159487/500000)⟩⟩, ⟨.polynomial 14,[317, 15, 312, 291, 7],⟨areaIndex (0,5,7),true,(82487/500000)⟩⟩,
    ⟨.polynomial 14,[318, 16, 313, 292, 13],⟨areaIndex (4,7,9),true,(239449/1000000)⟩⟩, ⟨.polynomial 47,[12, 302, 313, 8, 284],⟨areaIndex (4,8,9),true,(35961/250000)⟩⟩,
    ⟨.polynomial 47,[285, 276, 314, 9, 303],⟨areaIndex (0,4,8),false,(556739/1000000)⟩⟩, ⟨.polynomial 35,[22, 301, 12, 312, 268],⟨areaIndex (2,4,9),true,(197427/1000000)⟩⟩,
    ⟨.polynomial 16,[13, 305, 316, 0, 278],⟨areaIndex (0,2,9),true,(184013/500000)⟩⟩, ⟨.polynomial 16,[271, 279, 317, 1, 306],⟨areaIndex (0,4,9),false,(474803/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(474803/1000000)⟩, ⟨areaIndex (0,2,9),true,(184013/500000)⟩, ⟨areaIndex (2,4,9),true,(197427/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(556739/1000000)⟩, ⟨areaIndex (4,8,9),true,(35961/250000)⟩, ⟨areaIndex (4,7,9),true,(239449/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(82487/500000)⟩, ⟨areaIndex (4,7,8),true,(159487/500000)⟩, ⟨areaIndex (0,2,7),true,(17807/100000)⟩,
    ⟨areaIndex (2,4,7),true,(287659/1000000)⟩, ⟨areaIndex (0,2,7),true,(35471/200000)⟩, ⟨areaIndex (3,8,9),false,(108429/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 48,[315, 4, 307, 304, 11],⟨areaIndex (2,4,9),true,(101571/500000)⟩⟩, ⟨.polynomial 41,[0, 293, 308, 6, 281],⟨areaIndex (2,7,9),true,(132777/500000)⟩⟩,
    ⟨.polynomial 0,[10, 326, 11],⟨areaIndex (0,2,4),true,(558729/1000000)⟩⟩, ⟨.polynomial 1,[293, 9, 313],⟨areaIndex (0,2,7),false,(103541/500000)⟩⟩,
    ⟨.polynomial 1,[294, 12, 314],⟨areaIndex (0,5,7),false,(96993/500000)⟩⟩, ⟨.polynomial 2,[6, 323, 312],⟨areaIndex (0,2,8),true,(277013/500000)⟩⟩,
    ⟨.polynomial 45,[330, 326, 13],⟨areaIndex (0,4,8),true,(252487/500000)⟩⟩, ⟨.polynomial 45,[10, 331, 327],⟨areaIndex (4,7,8),false,(370739/1000000)⟩⟩,
    ⟨.polynomial 25,[8, 332, 327],⟨areaIndex (4,7,9),false,(288803/1000000)⟩⟩, ⟨.polynomial 46,[8, 316, 13],⟨areaIndex (2,4,8),true,(219993/500000)⟩⟩,
    ⟨.polynomial 28,[8, 317, 302],⟨areaIndex (2,7,8),true,(225777/500000)⟩⟩, ⟨.polynomial 32,[8, 331, 5, 335, 14],⟨areaIndex (0,2,7),true,(185879/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(185879/1000000)⟩, ⟨areaIndex (2,7,8),true,(225777/500000)⟩, ⟨areaIndex (2,4,8),true,(219993/500000)⟩,
    ⟨areaIndex (4,7,9),false,(288803/1000000)⟩, ⟨areaIndex (4,7,8),false,(370739/1000000)⟩, ⟨areaIndex (0,4,8),true,(252487/500000)⟩,
    ⟨areaIndex (0,2,8),true,(277013/500000)⟩, ⟨areaIndex (0,5,7),false,(96993/500000)⟩, ⟨areaIndex (0,2,7),false,(103541/500000)⟩,
    ⟨areaIndex (0,2,4),true,(558729/1000000)⟩, ⟨areaIndex (2,7,9),true,(132777/500000)⟩, ⟨areaIndex (2,4,9),true,(101571/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 40,[0, 310, 336, 322, 7],⟨areaIndex (2,4,7),true,(12477/40000)⟩⟩, ⟨.polynomial 13,[337, 2, 333, 0, 5],⟨areaIndex (0,2,7),true,(95759/500000)⟩⟩,
    ⟨.polynomial 13,[338, 3, 334, 1, 10],⟨areaIndex (4,7,8),true,(85719/250000)⟩⟩, ⟨.polynomial 49,[21, 13, 334, 325, 11],⟨areaIndex (5,7,9),true,(126661/500000)⟩⟩,
    ⟨.polynomial 50,[11, 8, 336, 314, 340],⟨areaIndex (5,7,8),false,(247157/500000)⟩⟩, ⟨.polynomial 14,[341, 1, 336, 315, 8],⟨areaIndex (0,5,7),true,(171417/1000000)⟩⟩,
    ⟨.polynomial 15,[328, 3, 7, 316, 1],⟨areaIndex (2,4,7),true,(319373/1000000)⟩⟩, ⟨.polynomial 47,[12, 326, 337, 9, 299],⟨areaIndex (0,2,8),true,(8859/15625)⟩⟩,
    ⟨.polynomial 47,[309, 300, 338, 10, 327],⟨areaIndex (0,4,8),false,(135561/250000)⟩⟩, ⟨.polynomial 0,[7, 345, 2],⟨areaIndex (0,2,4),true,(603891/1000000)⟩⟩,
    ⟨.polynomial 1,[312, 4, 332],⟨areaIndex (0,2,7),false,(200639/1000000)⟩⟩, ⟨.polynomial 32,[1, 343, 3, 347, 2],⟨areaIndex (0,2,7),true,(100407/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100407/500000)⟩, ⟨areaIndex (0,2,7),false,(200639/1000000)⟩, ⟨areaIndex (0,2,4),true,(603891/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(135561/250000)⟩, ⟨areaIndex (0,2,8),true,(8859/15625)⟩, ⟨areaIndex (2,4,7),true,(319373/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(171417/1000000)⟩, ⟨areaIndex (5,7,8),false,(247157/500000)⟩, ⟨areaIndex (5,7,9),true,(126661/500000)⟩,
    ⟨areaIndex (4,7,8),true,(85719/250000)⟩, ⟨areaIndex (0,2,7),true,(95759/500000)⟩, ⟨areaIndex (2,4,7),true,(12477/40000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,2,7)) (low := (100407/500000)) (high := (200639/1000000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpmmppmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
