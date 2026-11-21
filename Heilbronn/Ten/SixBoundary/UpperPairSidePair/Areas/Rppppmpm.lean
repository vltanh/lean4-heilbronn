module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmpm

/-! Scalar-area row `rppppmpm` of the six-contact IIRR proof. -/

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


namespace rppppmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,7,8),false,(24560301609177923/33724760230000000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩,
    ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(347/500)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,7,8) true ((24560301609177923/33724760230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC040 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,4,1) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (5,7,8) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (5,7,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,4,1,6,7⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨7,5,6,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨8,5,6,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨9,3,5,6,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.quad (0,8,5,1) [6, 7, 9] false)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.quad (0,8,5,1) [6, 7, 9] true)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.quad (3,8,5,1) [6, 7, 9] false)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.quad (3,8,5,1) [6, 7, 9] true)

def clause23 : Clause := [(rel23.index facts true).getD []]

def terms24 : SignedPoly := [(3,[(7,8,3)]), (5,[(7,8,4)]), (-11,[(7,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply signed_clause hs terms24 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).2
  change 11*sarea (W 7) (W 8) (W 9) ≤ max (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + max (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + max (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel25 : Relation := (.fan (0,4,8) 9)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (0,1,6) 7)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (4,6,8) 9)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (5,6,8) 9)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.fan (5,7,9) 6)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨0,4,1,6,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨0,4,1,7,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨6,0,4,7,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨6,4,5,7,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨7,0,4,6,8⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,0,5,6,9⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨8,3,5,6,7⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨8,3,5,6,9⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨8,3,5,7,9⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨9,5,6,7,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (3,4,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (4,5,7) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨4,3,5,1,7⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def terms47 : SignedPoly := [(3,[(6,8,3)]), (5,[(6,8,4)]), (-11,[(6,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply signed_clause hs terms47 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).2
  change 11*sarea (W 6) (W 8) (W 9) ≤ max (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + max (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + max (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel48 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨6,3,7,8,9⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨6,5,7,8,9⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (3,5,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨3,4,6,8,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨4,3,5,1,6⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨5,4,6,7,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨5,6,7,8,9⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨6,4,5,8,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,5,1) [6, 7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,5,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,5,1) [6, 7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,5,1) [6, 7, 9] true (by decide +kernel),
    clause24_holds p hs,
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    clause47_holds p hs,
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 50, 31],⟨areaIndex (0,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[18, 50, 48],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩,
    ⟨.polynomial 2,[14, 38, 32],⟨areaIndex (3,4,7),false,(148351/250000)⟩⟩, ⟨.polynomial 3,[7, 30, 26],⟨areaIndex (5,6,8),false,(271129/500000)⟩⟩,
    ⟨.polynomial 4,[8, 29, 24],⟨areaIndex (5,7,9),false,(271129/500000)⟩⟩, ⟨.polynomial 5,[60, 56, 59, 58, 23],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[57, 52, 56, 53, 5],⟨areaIndex (0,4,7),true,(115723/1000000)⟩⟩, ⟨.polynomial 7,[62, 48, 61, 50, 26],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 47, 50, 48, 17],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩, ⟨.polynomial 9,[3, 49, 60, 0, 22],⟨areaIndex (0,3,4),true,(92371/500000)⟩⟩,
    ⟨.polynomial 10,[0, 38, 58, 48, 21],⟨areaIndex (0,4,9),true,(5059/40000)⟩⟩, ⟨.polynomial 11,[62, 40, 4, 42, 9],⟨areaIndex (0,4,6),true,(14883/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(14883/125000)⟩, ⟨areaIndex (0,4,9),true,(5059/40000)⟩, ⟨areaIndex (0,3,4),true,(92371/500000)⟩,
    ⟨areaIndex (2,3,4),true,(1851/15625)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,4,7),true,(115723/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (5,7,9),false,(271129/500000)⟩, ⟨areaIndex (5,6,8),false,(271129/500000)⟩,
    ⟨areaIndex (3,4,7),false,(148351/250000)⟩, ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,1,6),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[66, 52, 63, 4, 25],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 13,[0, 43, 64, 49, 25],⟨areaIndex (0,1,7),true,(107643/1000000)⟩⟩,
    ⟨.polynomial 14,[41, 34, 40, 36, 9],⟨areaIndex (6,7,8),true,(67487/500000)⟩⟩, ⟨.polynomial 15,[67, 41, 60, 52, 30],⟨areaIndex (3,7,8),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 16,[42, 37, 41, 1, 12],⟨areaIndex (7,8,9),true,(142173/1000000)⟩⟩, ⟨.polynomial 17,[55, 42, 50, 49, 23],⟨areaIndex (3,5,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 18,[56, 39, 52, 46, 26],⟨areaIndex (4,6,9),true,(279/2500)⟩⟩, ⟨.polynomial 19,[1, 40, 53, 44, 27],⟨areaIndex (5,6,9),true,(3069/25000)⟩⟩,
    ⟨.polynomial 20,[36],⟨areaIndex (0,5,8),true,(517803/1000000)⟩⟩, ⟨.polynomial 21,[26],⟨areaIndex (0,1,8),true,(107783/250000)⟩⟩,
    ⟨.polynomial 22,[32],⟨areaIndex (3,5,8),true,(202989/500000)⟩⟩, ⟨.polynomial 23,[28],⟨areaIndex (3,1,8),true,(107783/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(107783/250000)⟩, ⟨areaIndex (3,5,8),true,(202989/500000)⟩, ⟨areaIndex (0,1,8),true,(107783/250000)⟩,
    ⟨areaIndex (0,5,8),true,(517803/1000000)⟩, ⟨areaIndex (5,6,9),true,(3069/25000)⟩, ⟨areaIndex (4,6,9),true,(279/2500)⟩,
    ⟨areaIndex (3,5,9),true,(279/2500)⟩, ⟨areaIndex (7,8,9),true,(142173/1000000)⟩, ⟨areaIndex (3,7,8),true,(110559/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(67487/500000)⟩, ⟨areaIndex (0,1,7),true,(107643/1000000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[59, 53, 9, 27, 26, 25, 24],⟨areaIndex (6,7,9),true,(104447/1000000)⟩⟩, ⟨.polynomial 24,[9, 8],⟨areaIndex (4,7,8),true,(94779/250000)⟩⟩,
    ⟨.polynomial 0,[43, 14, 57],⟨areaIndex (0,1,6),false,(303201/500000)⟩⟩, ⟨.polynomial 1,[44, 20, 13],⟨areaIndex (4,1,7),false,(5951/10000)⟩⟩,
    ⟨.polynomial 25,[17, 72, 56],⟨areaIndex (0,4,8),true,(12499/40000)⟩⟩, ⟨.polynomial 26,[15, 75, 53],⟨areaIndex (0,1,6),true,(293643/1000000)⟩⟩,
    ⟨.polynomial 27,[11, 58, 51],⟨areaIndex (4,6,8),true,(186/625)⟩⟩, ⟨.polynomial 28,[11, 56, 52],⟨areaIndex (5,6,8),true,(7719/25000)⟩⟩,
    ⟨.polynomial 3,[36, 59, 17],⟨areaIndex (5,6,8),false,(125071/250000)⟩⟩, ⟨.polynomial 3,[37, 60, 1],⟨areaIndex (6,7,8),false,(163249/500000)⟩⟩,
    ⟨.polynomial 4,[38, 59, 17],⟨areaIndex (5,7,9),false,(98617/200000)⟩⟩, ⟨.polynomial 29,[62, 15, 10],⟨areaIndex (5,7,9),true,(320207/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(320207/1000000)⟩, ⟨areaIndex (5,7,9),false,(98617/200000)⟩, ⟨areaIndex (6,7,8),false,(163249/500000)⟩,
    ⟨areaIndex (5,6,8),false,(125071/250000)⟩, ⟨areaIndex (5,6,8),true,(7719/25000)⟩, ⟨areaIndex (4,6,8),true,(186/625)⟩,
    ⟨areaIndex (0,1,6),true,(293643/1000000)⟩, ⟨areaIndex (0,4,8),true,(12499/40000)⟩, ⟨areaIndex (4,1,7),false,(5951/10000)⟩,
    ⟨areaIndex (0,1,6),false,(303201/500000)⟩, ⟨areaIndex (4,7,8),true,(94779/250000)⟩, ⟨areaIndex (6,7,9),true,(104447/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 5,[91, 87, 90, 26, 54],⟨areaIndex (0,2,4),true,(40523/250000)⟩⟩, ⟨.polynomial 6,[88, 83, 25, 23, 10],⟨areaIndex (0,4,7),true,(127569/1000000)⟩⟩,
    ⟨.polynomial 30,[26, 16, 9, 8, 55],⟨areaIndex (0,6,8),true,(6993/40000)⟩⟩, ⟨.polynomial 31,[1, 17, 10, 25, 56],⟨areaIndex (0,7,8),true,(108293/1000000)⟩⟩,
    ⟨.polynomial 7,[95, 81, 94, 31, 59],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩, ⟨.polynomial 32,[96, 17, 28, 83, 55],⟨areaIndex (0,3,8),true,(51943/500000)⟩⟩,
    ⟨.polynomial 8,[1, 81, 84, 82, 51],⟨areaIndex (2,3,4),true,(119687/1000000)⟩⟩, ⟨.polynomial 9,[6, 83, 94, 0, 56],⟨areaIndex (0,3,4),true,(98729/500000)⟩⟩,
    ⟨.polynomial 33,[0, 74, 6, 84, 61],⟨areaIndex (3,4,7),true,(175479/1000000)⟩⟩, ⟨.polynomial 10,[1, 73, 16, 83, 56],⟨areaIndex (0,4,9),true,(2173/15625)⟩⟩,
    ⟨.polynomial 34,[86, 75, 1, 77, 18],⟨areaIndex (3,4,6),true,(67939/500000)⟩⟩, ⟨.polynomial 35,[0, 75, 85, 16, 58],⟨areaIndex (4,6,9),true,(118221/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(118221/1000000)⟩, ⟨areaIndex (3,4,6),true,(67939/500000)⟩, ⟨areaIndex (0,4,9),true,(2173/15625)⟩,
    ⟨areaIndex (3,4,7),true,(175479/1000000)⟩, ⟨areaIndex (0,3,4),true,(98729/500000)⟩, ⟨areaIndex (2,3,4),true,(119687/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(51943/500000)⟩, ⟨areaIndex (2,3,1),true,(22383/200000)⟩, ⟨areaIndex (0,7,8),true,(108293/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(6993/40000)⟩, ⟨areaIndex (0,4,7),true,(127569/1000000)⟩, ⟨areaIndex (0,2,4),true,(40523/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 12,[102, 88, 99, 7, 61],⟨areaIndex (0,3,1),true,(28719/200000)⟩⟩, ⟨.polynomial 13,[0, 79, 100, 85, 61],⟨areaIndex (0,1,7),true,(108353/1000000)⟩⟩,
    ⟨.polynomial 36,[96, 19, 11, 79, 16],⟨areaIndex (0,4,6),true,(26913/200000)⟩⟩, ⟨.polynomial 37,[80, 19, 20, 78, 17],⟨areaIndex (4,5,6),true,(43179/250000)⟩⟩,
    ⟨.polynomial 38,[98, 26, 12, 81, 18],⟨areaIndex (0,4,7),true,(69417/500000)⟩⟩, ⟨.polynomial 14,[80, 36, 79, 28, 18],⟨areaIndex (6,7,8),true,(8691/50000)⟩⟩,
    ⟨.polynomial 15,[12, 80, 14, 31, 69],⟨areaIndex (3,7,8),true,(141803/1000000)⟩⟩, ⟨.polynomial 39,[34, 76, 16, 80, 22],⟨areaIndex (0,8,9),true,(25751/200000)⟩⟩,
    ⟨.polynomial 40,[33, 2, 1, 24, 60],⟨areaIndex (3,6,8),true,(78509/500000)⟩⟩, ⟨.polynomial 41,[34, 78, 0, 82, 24],⟨areaIndex (3,8,9),true,(104657/1000000)⟩⟩,
    ⟨.polynomial 42,[66, 62, 3, 83, 35],⟨areaIndex (7,8,9),false,(245561/1000000)⟩⟩, ⟨.polynomial 16,[85, 80, 84, 5, 26],⟨areaIndex (7,8,9),true,(80661/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(80661/500000)⟩, ⟨areaIndex (7,8,9),false,(245561/1000000)⟩, ⟨areaIndex (3,8,9),true,(104657/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(78509/500000)⟩, ⟨areaIndex (0,8,9),true,(25751/200000)⟩, ⟨areaIndex (3,7,8),true,(141803/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(8691/50000)⟩, ⟨areaIndex (0,4,7),true,(69417/500000)⟩, ⟨areaIndex (4,5,6),true,(43179/250000)⟩,
    ⟨areaIndex (0,4,6),true,(26913/200000)⟩, ⟨areaIndex (0,1,7),true,(108353/1000000)⟩, ⟨areaIndex (0,3,1),true,(28719/200000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 43,[24, 81, 85, 35, 1],⟨areaIndex (5,6,9),true,(80413/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[96, 90, 7, 64, 63, 62, 61],⟨areaIndex (6,7,9),true,(115041/1000000)⟩⟩,
    ⟨.polynomial 24,[7, 2],⟨areaIndex (4,7,8),true,(43999/100000)⟩⟩, ⟨.polynomial 1,[80, 10, 13],⟨areaIndex (4,1,7),false,(571279/1000000)⟩⟩,
    ⟨.polynomial 25,[18, 8, 92],⟨areaIndex (0,4,8),true,(360827/1000000)⟩⟩, ⟨.polynomial 26,[15, 111, 89],⟨areaIndex (0,1,6),true,(294353/1000000)⟩⟩,
    ⟨.polynomial 44,[104, 8, 94],⟨areaIndex (3,4,8),true,(290657/1000000)⟩⟩, ⟨.polynomial 45,[15, 96, 94],⟨areaIndex (4,5,7),true,(89679/250000)⟩⟩,
    ⟨.polynomial 27,[20, 96, 89],⟨areaIndex (4,6,8),true,(304221/1000000)⟩⟩, ⟨.polynomial 28,[8, 94, 90],⟨areaIndex (5,6,8),true,(173413/500000)⟩⟩,
    ⟨.polynomial 3,[74, 97, 16],⟨areaIndex (5,6,8),false,(230719/500000)⟩⟩, ⟨.polynomial 3,[75, 98, 1],⟨areaIndex (6,7,8),false,(18027/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (6,7,8),false,(18027/62500)⟩, ⟨areaIndex (5,6,8),false,(230719/500000)⟩, ⟨areaIndex (5,6,8),true,(173413/500000)⟩,
    ⟨areaIndex (4,6,8),true,(304221/1000000)⟩, ⟨areaIndex (4,5,7),true,(89679/250000)⟩, ⟨areaIndex (3,4,8),true,(290657/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(294353/1000000)⟩, ⟨areaIndex (0,4,8),true,(360827/1000000)⟩, ⟨areaIndex (4,1,7),false,(571279/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(43999/100000)⟩, ⟨areaIndex (6,7,9),true,(115041/1000000)⟩, ⟨areaIndex (5,6,9),true,(80413/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 4,[76, 97, 12],⟨areaIndex (5,7,9),false,(29621/62500)⟩⟩, ⟨.polynomial 29,[100, 12, 11],⟨areaIndex (5,7,9),true,(368867/1000000)⟩⟩,
    ⟨.polynomial 5,[129, 125, 128, 30, 92],⟨areaIndex (0,2,4),true,(82219/500000)⟩⟩, ⟨.polynomial 30,[24, 53, 10, 9, 92],⟨areaIndex (0,6,8),true,(4013/20000)⟩⟩,
    ⟨.polynomial 31,[23, 54, 11, 26, 93],⟨areaIndex (0,7,8),true,(120899/1000000)⟩⟩, ⟨.polynomial 7,[132, 118, 131, 34, 96],⟨areaIndex (2,3,1),true,(112083/1000000)⟩⟩,
    ⟨.polynomial 32,[133, 54, 29, 120, 92],⟨areaIndex (0,3,8),true,(26083/250000)⟩⟩, ⟨.polynomial 8,[1, 12, 121, 119, 88],⟨areaIndex (2,3,4),true,(60689/500000)⟩⟩,
    ⟨.polynomial 9,[5, 120, 131, 0, 93],⟨areaIndex (0,3,4),true,(200287/1000000)⟩⟩, ⟨.polynomial 10,[0, 109, 16, 119, 92],⟨areaIndex (0,4,9),true,(153031/1000000)⟩⟩,
    ⟨.polynomial 46,[122, 14, 79, 89, 18],⟨areaIndex (3,4,5),true,(201327/1000000)⟩⟩, ⟨.polynomial 12,[137, 123, 134, 5, 96],⟨areaIndex (0,3,1),true,(143713/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(143713/1000000)⟩, ⟨areaIndex (3,4,5),true,(201327/1000000)⟩, ⟨areaIndex (0,4,9),true,(153031/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(200287/1000000)⟩, ⟨areaIndex (2,3,4),true,(60689/500000)⟩, ⟨areaIndex (0,3,8),true,(26083/250000)⟩,
    ⟨areaIndex (2,3,1),true,(112083/1000000)⟩, ⟨areaIndex (0,7,8),true,(120899/1000000)⟩, ⟨areaIndex (0,6,8),true,(4013/20000)⟩,
    ⟨areaIndex (0,2,4),true,(82219/500000)⟩, ⟨areaIndex (5,7,9),true,(368867/1000000)⟩, ⟨areaIndex (5,7,9),false,(29621/62500)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 13,[0, 114, 135, 120, 96],⟨areaIndex (0,1,7),true,(108387/1000000)⟩⟩, ⟨.polynomial 37,[114, 15, 16, 112, 13],⟨areaIndex (4,5,6),true,(209919/1000000)⟩⟩,
    ⟨.polynomial 38,[132, 23, 9, 115, 14],⟨areaIndex (0,4,7),true,(180849/1000000)⟩⟩, ⟨.polynomial 14,[114, 27, 113, 25, 14],⟨areaIndex (6,7,8),true,(100057/500000)⟩⟩,
    ⟨.polynomial 15,[9, 114, 11, 65, 103],⟨areaIndex (3,7,8),true,(74217/500000)⟩⟩, ⟨.polynomial 39,[68, 110, 13, 114, 18],⟨areaIndex (0,8,9),true,(144799/1000000)⟩⟩,
    ⟨.polynomial 40,[67, 2, 1, 20, 94],⟨areaIndex (3,6,8),true,(91123/500000)⟩⟩, ⟨.polynomial 41,[68, 112, 0, 116, 20],⟨areaIndex (3,8,9),true,(14819/125000)⟩⟩,
    ⟨.polynomial 42,[100, 96, 3, 117, 69],⟨areaIndex (7,8,9),false,(122021/500000)⟩⟩, ⟨.polynomial 16,[119, 114, 118, 5, 22],⟨areaIndex (7,8,9),true,(180203/1000000)⟩⟩,
    ⟨.polynomial 43,[20, 115, 119, 32, 1],⟨areaIndex (5,6,9),true,(23051/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[130, 124, 7, 98, 97, 96, 95],⟨areaIndex (6,7,9),true,(30553/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(30553/250000)⟩, ⟨areaIndex (5,6,9),true,(23051/125000)⟩, ⟨areaIndex (7,8,9),true,(180203/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(122021/500000)⟩, ⟨areaIndex (3,8,9),true,(14819/125000)⟩, ⟨areaIndex (3,6,8),true,(91123/500000)⟩,
    ⟨areaIndex (0,8,9),true,(144799/1000000)⟩, ⟨areaIndex (3,7,8),true,(74217/500000)⟩, ⟨areaIndex (6,7,8),true,(100057/500000)⟩,
    ⟨areaIndex (0,4,7),true,(180849/1000000)⟩, ⟨areaIndex (4,5,6),true,(209919/1000000)⟩, ⟨areaIndex (0,1,7),true,(108387/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 47,[5, 117],⟨areaIndex (4,6,8),true,(313947/1000000)⟩⟩, ⟨.polynomial 24,[8, 3],⟨areaIndex (4,7,8),true,(485507/1000000)⟩⟩,
    ⟨.polynomial 1,[115, 11, 13],⟨areaIndex (4,1,7),false,(52923/100000)⟩⟩, ⟨.polynomial 25,[17, 9, 127],⟨areaIndex (0,4,8),true,(39083/100000)⟩⟩,
    ⟨.polynomial 44,[138, 8, 128],⟨areaIndex (3,4,8),true,(38069/125000)⟩⟩, ⟨.polynomial 44,[112, 139, 9],⟨areaIndex (4,8,9),false,(16181/125000)⟩⟩,
    ⟨.polynomial 45,[16, 131, 129],⟨areaIndex (4,5,7),true,(395919/1000000)⟩⟩, ⟨.polynomial 28,[8, 128, 124],⟨areaIndex (5,6,8),true,(46301/125000)⟩⟩,
    ⟨.polynomial 3,[108, 131, 16],⟨areaIndex (5,6,8),false,(54393/125000)⟩⟩, ⟨.polynomial 3,[109, 132, 1],⟨areaIndex (6,7,8),false,(5297/20000)⟩⟩,
    ⟨.polynomial 4,[110, 131, 12],⟨areaIndex (5,7,9),false,(91011/200000)⟩⟩, ⟨.polynomial 29,[134, 12, 11],⟨areaIndex (5,7,9),true,(19981/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(19981/50000)⟩, ⟨areaIndex (5,7,9),false,(91011/200000)⟩, ⟨areaIndex (6,7,8),false,(5297/20000)⟩,
    ⟨areaIndex (5,6,8),false,(54393/125000)⟩, ⟨areaIndex (5,6,8),true,(46301/125000)⟩, ⟨areaIndex (4,5,7),true,(395919/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(16181/125000)⟩, ⟨areaIndex (3,4,8),true,(38069/125000)⟩, ⟨areaIndex (0,4,8),true,(39083/100000)⟩,
    ⟨areaIndex (4,1,7),false,(52923/100000)⟩, ⟨areaIndex (4,7,8),true,(485507/1000000)⟩, ⟨areaIndex (4,6,8),true,(313947/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 29,[1, 135, 12],⟨areaIndex (5,6,9),false,(239843/1000000)⟩⟩, ⟨.polynomial 5,[164, 160, 163, 28, 127],⟨areaIndex (0,2,4),true,(164959/1000000)⟩⟩,
    ⟨.polynomial 31,[23, 88, 10, 25, 127],⟨areaIndex (0,7,8),true,(147019/1000000)⟩⟩, ⟨.polynomial 7,[166, 152, 165, 31, 130],⟨areaIndex (2,3,1),true,(28079/250000)⟩⟩,
    ⟨.polynomial 32,[167, 88, 28, 154, 126],⟨areaIndex (0,3,8),true,(52177/500000)⟩⟩, ⟨.polynomial 8,[1, 12, 155, 153, 122],⟨areaIndex (2,3,4),true,(61707/500000)⟩⟩,
    ⟨.polynomial 48,[31, 22, 152, 91, 125],⟨areaIndex (3,5,9),true,(90357/500000)⟩⟩, ⟨.polynomial 9,[5, 155, 166, 1, 128],⟨areaIndex (0,3,4),true,(202079/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 146, 29, 156, 133],⟨areaIndex (3,4,7),true,(222231/1000000)⟩⟩, ⟨.polynomial 46,[157, 14, 114, 124, 18],⟨areaIndex (3,4,5),true,(266109/1000000)⟩⟩,
    ⟨.polynomial 34,[158, 147, 1, 149, 19],⟨areaIndex (3,4,6),true,(80503/500000)⟩⟩, ⟨.polynomial 35,[0, 147, 157, 22, 130],⟨areaIndex (4,6,9),true,(32383/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(32383/250000)⟩, ⟨areaIndex (3,4,6),true,(80503/500000)⟩, ⟨areaIndex (3,4,5),true,(266109/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(222231/1000000)⟩, ⟨areaIndex (0,3,4),true,(202079/1000000)⟩, ⟨areaIndex (3,5,9),true,(90357/500000)⟩,
    ⟨areaIndex (2,3,4),true,(61707/500000)⟩, ⟨areaIndex (0,3,8),true,(52177/500000)⟩, ⟨areaIndex (2,3,1),true,(28079/250000)⟩,
    ⟨areaIndex (0,7,8),true,(147019/1000000)⟩, ⟨areaIndex (0,2,4),true,(164959/1000000)⟩, ⟨areaIndex (5,6,9),false,(239843/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 12,[174, 160, 171, 8, 133],⟨areaIndex (0,3,1),true,(35969/250000)⟩⟩, ⟨.polynomial 13,[0, 151, 172, 157, 133],⟨areaIndex (0,1,7),true,(54217/500000)⟩⟩,
    ⟨.polynomial 49,[157, 143, 31, 26, 16],⟨areaIndex (3,6,9),true,(116751/1000000)⟩⟩, ⟨.polynomial 37,[152, 19, 26, 150, 17],⟨areaIndex (4,5,6),true,(48061/200000)⟩⟩,
    ⟨.polynomial 50,[151, 145, 20, 28, 18],⟨areaIndex (5,6,9),true,(25447/125000)⟩⟩, ⟨.polynomial 50,[152, 146, 21, 29, 16],⟨areaIndex (6,7,8),true,(112401/500000)⟩⟩,
    ⟨.polynomial 38,[172, 28, 15, 155, 20],⟨areaIndex (0,4,7),true,(111053/500000)⟩⟩, ⟨.polynomial 15,[14, 153, 16, 104, 142],⟨areaIndex (3,7,8),true,(161409/1000000)⟩⟩,
    ⟨.polynomial 40,[105, 2, 0, 24, 132],⟨areaIndex (3,6,8),true,(41483/200000)⟩⟩, ⟨.polynomial 41,[106, 150, 0, 154, 24],⟨areaIndex (3,8,9),true,(26219/200000)⟩⟩,
    ⟨.polynomial 19,[138, 21, 7, 155, 151],⟨areaIndex (3,5,9),false,(70747/250000)⟩⟩, ⟨.polynomial 19,[139, 22, 16, 152, 156],⟨areaIndex (3,6,9),false,(8761/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(8761/40000)⟩, ⟨areaIndex (3,5,9),false,(70747/250000)⟩, ⟨areaIndex (3,8,9),true,(26219/200000)⟩,
    ⟨areaIndex (3,6,8),true,(41483/200000)⟩, ⟨areaIndex (3,7,8),true,(161409/1000000)⟩, ⟨areaIndex (0,4,7),true,(111053/500000)⟩,
    ⟨areaIndex (6,7,8),true,(112401/500000)⟩, ⟨areaIndex (5,6,9),true,(25447/125000)⟩, ⟨areaIndex (4,5,6),true,(48061/200000)⟩,
    ⟨areaIndex (3,6,9),true,(116751/1000000)⟩, ⟨areaIndex (0,1,7),true,(54217/500000)⟩, ⟨areaIndex (0,3,1),true,(35969/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 51,[30, 23, 12, 157, 153],⟨areaIndex (4,5,9),false,(204309/1000000)⟩⟩, ⟨.polynomial 43,[25, 154, 158, 37, 24],⟨areaIndex (7,8,9),true,(101171/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[16, 111, 137, 136, 135, 134],⟨areaIndex (3,5,9),true,(2864/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[170, 164, 9, 138, 137, 136, 135],⟨areaIndex (6,7,9),true,(64473/500000)⟩⟩,
    ⟨.polynomial 47,[7, 157],⟨areaIndex (4,6,8),true,(329049/1000000)⟩⟩, ⟨.polynomial 1,[154, 10, 15],⟨areaIndex (4,1,7),false,(243963/500000)⟩⟩,
    ⟨.polynomial 52,[3, 8, 163],⟨areaIndex (3,5,8),true,(407391/1000000)⟩⟩, ⟨.polynomial 45,[15, 168, 166],⟨areaIndex (4,5,7),true,(85261/200000)⟩⟩,
    ⟨.polynomial 28,[15, 165, 161],⟨areaIndex (5,6,8),true,(48697/125000)⟩⟩, ⟨.polynomial 3,[145, 168, 0],⟨areaIndex (6,7,8),false,(122841/500000)⟩⟩,
    ⟨.polynomial 4,[146, 167, 8],⟨areaIndex (5,7,9),false,(108229/250000)⟩⟩, ⟨.polynomial 4,[147, 35, 9],⟨areaIndex (5,8,9),false,(15787/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(15787/125000)⟩, ⟨areaIndex (5,7,9),false,(108229/250000)⟩, ⟨areaIndex (6,7,8),false,(122841/500000)⟩,
    ⟨areaIndex (5,6,8),true,(48697/125000)⟩, ⟨areaIndex (4,5,7),true,(85261/200000)⟩, ⟨areaIndex (3,5,8),true,(407391/1000000)⟩,
    ⟨areaIndex (4,1,7),false,(243963/500000)⟩, ⟨areaIndex (4,6,8),true,(329049/1000000)⟩, ⟨areaIndex (6,7,9),true,(64473/500000)⟩,
    ⟨areaIndex (3,5,9),true,(2864/15625)⟩, ⟨areaIndex (7,8,9),true,(101171/500000)⟩, ⟨areaIndex (4,5,9),false,(204309/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 29,[171, 19, 8],⟨areaIndex (5,7,9),true,(212761/500000)⟩⟩, ⟨.polynomial 29,[2, 20, 9],⟨areaIndex (5,6,7),false,(50197/500000)⟩⟩,
    ⟨.polynomial 29,[3, 173, 10],⟨areaIndex (5,6,9),false,(21097/100000)⟩⟩, ⟨.polynomial 48,[158, 16, 185, 8, 17],⟨areaIndex (3,4,5),false,(447093/1000000)⟩⟩,
    ⟨.polynomial 53,[159, 16, 186, 19, 18],⟨areaIndex (3,4,6),false,(422579/1000000)⟩⟩, ⟨.polynomial 54,[189, 25, 0, 156, 1],⟨areaIndex (4,1,6),true,(159683/1000000)⟩⟩,
    ⟨.polynomial 46,[2, 12, 147, 157, 190],⟨areaIndex (4,5,7),false,(20293/40000)⟩⟩, ⟨.polynomial 46,[191, 11, 3, 13, 158],⟨areaIndex (3,4,7),true,(172143/500000)⟩⟩,
    ⟨.polynomial 34,[192, 181, 0, 2, 14],⟨areaIndex (3,4,6),true,(30619/125000)⟩⟩, ⟨.polynomial 35,[0, 181, 191, 16, 164],⟨areaIndex (4,6,9),true,(31309/200000)⟩⟩,
    ⟨.polynomial 55,[3, 7, 21, 8, 9],⟨areaIndex (4,5,6),false,(299731/1000000)⟩⟩, ⟨.polynomial 56,[14, 10, 8, 159, 11],⟨areaIndex (5,6,7),true,(19213/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(19213/200000)⟩, ⟨areaIndex (4,5,6),false,(299731/1000000)⟩, ⟨areaIndex (4,6,9),true,(31309/200000)⟩,
    ⟨areaIndex (3,4,6),true,(30619/125000)⟩, ⟨areaIndex (3,4,7),true,(172143/500000)⟩, ⟨areaIndex (4,5,7),false,(20293/40000)⟩,
    ⟨areaIndex (4,1,6),true,(159683/1000000)⟩, ⟨areaIndex (3,4,6),false,(422579/1000000)⟩, ⟨areaIndex (3,4,5),false,(447093/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(21097/100000)⟩, ⟨areaIndex (5,6,7),false,(50197/500000)⟩, ⟨areaIndex (5,7,9),true,(212761/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 37,[185, 15, 19, 0, 14],⟨areaIndex (4,5,6),true,(276131/1000000)⟩⟩, ⟨.polynomial 37,[2, 15, 186, 16, 1],⟨areaIndex (4,6,8),false,(389403/1000000)⟩⟩,
    ⟨.polynomial 57,[1, 179, 4, 17, 11],⟨areaIndex (4,6,8),true,(410799/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(410799/1000000)⟩, ⟨areaIndex (4,6,8),false,(389403/1000000)⟩, ⟨areaIndex (4,5,6),true,(276131/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (4,6,8)) (low := (410799/1000000)) (high := (389403/1000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmpm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
