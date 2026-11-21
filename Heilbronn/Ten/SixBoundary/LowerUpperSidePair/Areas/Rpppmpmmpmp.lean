module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmpmmpmp

/-! Scalar-area row `rpppmpmmpmp` of the six-contact BIRR proof. -/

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

namespace rpppmpmmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,6,8),false,(16552369677919/26245129000000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,6,8),false,(66213614666233493/146644594250000000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩,
    ⟨areaIndex (2,6,9),false,(19982096006443189661/35579307548083750000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,1,7),true,(279/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,6,8) true ((16552369677919/26245129000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,6,8) false ((66213614666233493/146644594250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,6,9) false ((19982096006443189661/35579307548083750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,1,9) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,6,8) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,1,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,4,1,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨1,2,3,6,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,2,4,5,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨6,2,3,1,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨9,2,1,6,7⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.affine (2,3,1,6))

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.affine (2,4,6,7))

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.affine (2,4,8,9))

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (3,1,7,8))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (3,1,7,9))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (4,1,8,9))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (4,7,8,9))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,9,5) [7] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.quad (3,8,9,6) [7] false)

def clause35 : Clause := [(rel35.index facts true).getD []]

def terms36 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply signed_clause hs terms36 _ (by decide +kernel)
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
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms37 : SignedPoly := [(3,[(1,9,3)]), (5,[(1,9,4)]), (3,[(1,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 9)).2
  change 11*sarea (W 1) (W 9) (W 9) ≤ max (3*sarea (W 1) (W 9) (W 3)) (5*sarea (W 1) (W 9) (W 3)) + max (3*sarea (W 1) (W 9) (W 4)) (5*sarea (W 1) (W 9) (W 4)) + max (3*sarea (W 1) (W 9) (W 8)) (5*sarea (W 1) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 9) (W 3) ≤ 3*sarea (W 1) (W 9) (W 3) := by
    have hd : sarea (W 1) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 9) (W 4) ≤ 5*sarea (W 1) (W 9) (W 4) := by
    have hd : 0 < sarea (W 1) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (1,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 1) (W 9) (W 8) ≤ 3*sarea (W 1) (W 9) (W 8) := by
    have hd : sarea (W 1) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (1,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms38 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 9)).2
  change 11*sarea (W 6) (W 9) (W 9) ≤ max (3*sarea (W 6) (W 9) (W 3)) (5*sarea (W 6) (W 9) (W 3)) + max (3*sarea (W 6) (W 9) (W 4)) (5*sarea (W 6) (W 9) (W 4)) + max (3*sarea (W 6) (W 9) (W 8)) (5*sarea (W 6) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 9) (W 3) ≤ 3*sarea (W 6) (W 9) (W 3) := by
    have hd : sarea (W 6) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 9) (W 4) ≤ 5*sarea (W 6) (W 9) (W 4) := by
    have hd : 0 < sarea (W 6) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (6,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 6) (W 9) (W 8) ≤ 3*sarea (W 6) (W 9) (W 8) := by
    have hd : sarea (W 6) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel39 : Relation := (.fan (2,4,1) 6)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (2,4,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (4,5,8) 9)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (4,6,8) 9)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨1,2,3,6,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨6,2,3,4,1⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨7,2,1,6,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨8,4,5,6,7⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (2,1,6,7))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (3,4,1,8))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (3,5,7,8))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.affine (3,5,8,9))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (4,5,8,9))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (4,6,8,9))

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨1,2,3,5,8⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.affine (2,6,7,8))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.affine (3,4,8,9))

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.affine (3,6,7,8))

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.fan (2,1,8) 6)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨6,2,3,1,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.affine (3,4,6,8))

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨8,2,4,5,1⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.affine (2,5,7,8))

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.affine (3,4,6,7))

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.affine (3,1,8,9))

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.affine (2,1,6,8))

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨8,2,1,6,7⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.affine (3,4,5,8))

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨5,3,6,7,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨7,4,5,6,8⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨5,2,3,1,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨1,2,3,5,6⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨8,2,3,5,7⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.affine (2,5,1,6))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.affine (3,6,8,9))

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.fan (2,4,1) 7)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨1,2,3,6,7⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨1,2,4,7,8⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.plucker ⟨1,2,6,7,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨1,3,6,7,8⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨1,4,6,7,8⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨6,2,4,1,7⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨6,2,4,1,8⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.plucker ⟨6,4,1,7,8⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,6) [7] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    clause38_holds p hs,
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[20, 49, 37],⟨areaIndex (2,3,6),false,(3263/10000)⟩⟩, ⟨.polynomial 1,[14, 50, 45],⟨areaIndex (1,6,9),false,(470749/1000000)⟩⟩,
    ⟨.polynomial 2,[12, 41, 30],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[10, 37, 27],⟨areaIndex (3,7,8),false,(10621/40000)⟩⟩,
    ⟨.polynomial 4,[9, 32, 29],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 5,[61, 47, 60, 51, 19],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩,
    ⟨.polynomial 6,[59, 53, 58, 54, 24],⟨areaIndex (2,7,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 7,[63, 47, 62, 48, 15],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 38, 62, 48, 25],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩, ⟨.polynomial 9,[1, 38, 62, 49, 26],⟨areaIndex (3,4,7),true,(55899/500000)⟩⟩,
    ⟨.polynomial 10,[1, 38, 49, 40, 20],⟨areaIndex (4,1,9),true,(45391/250000)⟩⟩, ⟨.polynomial 11,[60, 46, 57, 48, 31],⟨areaIndex (1,6,9),true,(22079/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(22079/125000)⟩, ⟨areaIndex (4,1,9),true,(45391/250000)⟩, ⟨areaIndex (3,4,7),true,(55899/500000)⟩,
    ⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (2,7,8),true,(143769/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(19519/200000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (3,7,8),false,(10621/40000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (1,6,9),false,(470749/1000000)⟩, ⟨areaIndex (2,3,6),false,(3263/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[63, 42, 59, 43, 30],⟨areaIndex (5,1,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 13,[64, 2, 59, 44, 31],⟨areaIndex (5,1,9),true,(727/6250)⟩⟩,
    ⟨.polynomial 14,[63, 47, 58, 51, 12],⟨areaIndex (2,3,6),true,(110237/1000000)⟩⟩, ⟨.polynomial 15,[5, 39, 49, 44, 11],⟨areaIndex (4,6,7),true,(34219/250000)⟩⟩,
    ⟨.polynomial 16,[71, 46, 63, 56, 24],⟨areaIndex (2,4,8),true,(177241/500000)⟩⟩, ⟨.polynomial 16,[72, 47, 64, 57, 34],⟨areaIndex (3,1,8),true,(168841/500000)⟩⟩,
    ⟨.polynomial 17,[73, 47, 11, 58, 35],⟨areaIndex (3,7,8),true,(101591/1000000)⟩⟩, ⟨.polynomial 18,[2, 44, 66, 47, 24],⟨areaIndex (2,8,9),true,(132959/1000000)⟩⟩,
    ⟨.polynomial 19,[67, 47, 0, 7, 36],⟨areaIndex (1,8,9),true,(11667/125000)⟩⟩, ⟨.polynomial 20,[15, 49, 1, 60, 18],⟨areaIndex (2,4,9),true,(146597/1000000)⟩⟩,
    ⟨.polynomial 21,[0, 1, 68, 50, 17],⟨areaIndex (2,8,9),true,(142909/1000000)⟩⟩, ⟨.polynomial 22,[69, 50, 0, 9, 38],⟨areaIndex (1,8,9),true,(12817/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(12817/125000)⟩, ⟨areaIndex (2,8,9),true,(142909/1000000)⟩, ⟨areaIndex (2,4,9),true,(146597/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(11667/125000)⟩, ⟨areaIndex (2,8,9),true,(132959/1000000)⟩, ⟨areaIndex (3,7,8),true,(101591/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(168841/500000)⟩, ⟨areaIndex (2,4,8),true,(177241/500000)⟩, ⟨areaIndex (4,6,7),true,(34219/250000)⟩,
    ⟨areaIndex (2,3,6),true,(110237/1000000)⟩, ⟨areaIndex (5,1,9),true,(727/6250)⟩, ⟨areaIndex (5,1,8),true,(143769/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[70, 47, 67, 12, 36],⟨areaIndex (1,7,9),true,(144169/1000000)⟩⟩, ⟨.polynomial 24,[64, 46, 57, 53, 22],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 25,[11, 75, 63],⟨areaIndex (2,3,1),true,(296237/1000000)⟩⟩, ⟨.polynomial 26,[80, 72, 11],⟨areaIndex (2,4,6),true,(80719/250000)⟩⟩,
    ⟨.polynomial 27,[6, 5, 56],⟨areaIndex (2,4,8),true,(191253/500000)⟩⟩, ⟨.polynomial 28,[65, 37, 10],⟨areaIndex (1,7,8),false,(106207/250000)⟩⟩,
    ⟨.polynomial 29,[66, 62, 5],⟨areaIndex (3,1,9),true,(330169/1000000)⟩⟩, ⟨.polynomial 30,[36, 59, 7],⟨areaIndex (4,1,9),false,(107567/200000)⟩⟩,
    ⟨.polynomial 31,[6, 60, 53],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 32,[43],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 33,[44],⟨areaIndex (3,4,6),true,(411739/1000000)⟩⟩, ⟨.polynomial 34,[32],⟨areaIndex (3,5,9),true,(302739/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(302739/1000000)⟩, ⟨areaIndex (3,4,6),true,(411739/1000000)⟩, ⟨areaIndex (3,4,1),true,(411739/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,1,9),false,(107567/200000)⟩, ⟨areaIndex (3,1,9),true,(330169/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(106207/250000)⟩, ⟨areaIndex (2,4,8),true,(191253/500000)⟩, ⟨areaIndex (2,4,6),true,(80719/250000)⟩,
    ⟨areaIndex (2,3,1),true,(296237/1000000)⟩, ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (1,7,9),true,(144169/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[33],⟨areaIndex (3,6,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[29, 8, 40, 39, 38, 37],⟨areaIndex (2,4,9),true,(150017/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[93, 55, 41, 40, 39, 38],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[50, 47, 42, 41, 40, 39],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩,
    ⟨.polynomial 36,[4, 67],⟨areaIndex (4,5,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 37,[10, 17],⟨areaIndex (4,1,9),true,(259623/1000000)⟩⟩,
    ⟨.polynomial 38,[5, 64],⟨areaIndex (4,6,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 39,[61, 15, 92],⟨areaIndex (4,1,6),false,(7181/12500)⟩⟩,
    ⟨.polynomial 40,[6, 21, 72],⟨areaIndex (2,4,8),true,(192963/500000)⟩⟩, ⟨.polynomial 41,[4, 73, 72],⟨areaIndex (4,5,8),true,(423443/1000000)⟩⟩,
    ⟨.polynomial 4,[4, 74, 22],⟨areaIndex (4,1,8),true,(455159/1000000)⟩⟩, ⟨.polynomial 42,[4, 75, 69],⟨areaIndex (4,6,8),true,(423443/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(423443/1000000)⟩, ⟨areaIndex (4,1,8),true,(455159/1000000)⟩, ⟨areaIndex (4,5,8),true,(423443/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(192963/500000)⟩, ⟨areaIndex (4,1,6),false,(7181/12500)⟩, ⟨areaIndex (4,6,9),true,(237443/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(259623/1000000)⟩, ⟨areaIndex (4,5,9),true,(237443/1000000)⟩, ⟨areaIndex (3,1,9),false,(300283/500000)⟩,
    ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (2,4,9),true,(150017/1000000)⟩, ⟨areaIndex (3,6,9),true,(302739/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 5,[21, 25, 103, 94, 62],⟨areaIndex (2,3,9),true,(11527/100000)⟩⟩, ⟨.polynomial 6,[102, 96, 4, 97, 67],⟨areaIndex (2,7,8),true,(43473/250000)⟩⟩,
    ⟨.polynomial 7,[23, 90, 105, 16, 58],⟨areaIndex (2,3,4),true,(781/4000)⟩⟩, ⟨.polynomial 9,[0, 18, 104, 91, 68],⟨areaIndex (3,4,7),true,(32817/250000)⟩⟩,
    ⟨.polynomial 43,[0, 80, 91, 19, 62],⟨areaIndex (4,7,9),true,(60953/500000)⟩⟩, ⟨.polynomial 44,[102, 35, 100, 90, 73],⟨areaIndex (1,6,8),true,(37457/200000)⟩⟩,
    ⟨.polynomial 12,[105, 7, 101, 85, 72],⟨areaIndex (5,1,8),true,(48349/250000)⟩⟩, ⟨.polynomial 13,[106, 13, 101, 86, 73],⟨areaIndex (5,1,9),true,(13831/100000)⟩⟩,
    ⟨.polynomial 45,[28, 93, 105, 21, 12],⟨areaIndex (2,3,6),true,(118923/1000000)⟩⟩, ⟨.polynomial 46,[22, 81, 91, 9, 64],⟨areaIndex (4,6,7),true,(172021/1000000)⟩⟩,
    ⟨.polynomial 47,[106, 82, 8, 84, 28],⟨areaIndex (2,6,7),true,(99143/1000000)⟩⟩, ⟨.polynomial 16,[114, 12, 106, 99, 76],⟨areaIndex (3,1,8),true,(362877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(362877/1000000)⟩, ⟨areaIndex (2,6,7),true,(99143/1000000)⟩, ⟨areaIndex (4,6,7),true,(172021/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(118923/1000000)⟩, ⟨areaIndex (5,1,9),true,(13831/100000)⟩, ⟨areaIndex (5,1,8),true,(48349/250000)⟩,
    ⟨areaIndex (1,6,8),true,(37457/200000)⟩, ⟨areaIndex (4,7,9),true,(60953/500000)⟩, ⟨areaIndex (3,4,7),true,(32817/250000)⟩,
    ⟨areaIndex (2,3,4),true,(781/4000)⟩, ⟨areaIndex (2,7,8),true,(43473/250000)⟩, ⟨areaIndex (2,3,9),true,(11527/100000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 17,[115, 27, 10, 100, 77],⟨areaIndex (3,7,8),true,(11813/100000)⟩⟩, ⟨.polynomial 19,[108, 88, 38, 6, 77],⟨areaIndex (1,8,9),true,(20569/200000)⟩⟩,
    ⟨.polynomial 48,[16, 8, 14, 7, 67],⟨areaIndex (5,6,8),true,(109901/500000)⟩⟩, ⟨.polynomial 49,[17, 87, 30, 0, 67],⟨areaIndex (5,7,8),true,(84241/500000)⟩⟩,
    ⟨.polynomial 50,[17, 88, 31, 10, 68],⟨areaIndex (1,7,8),true,(157471/1000000)⟩⟩, ⟨.polynomial 20,[16, 93, 42, 104, 62],⟨areaIndex (2,4,9),true,(164163/1000000)⟩⟩,
    ⟨.polynomial 21,[0, 4, 112, 94, 34],⟨areaIndex (2,8,9),true,(75697/500000)⟩⟩, ⟨.polynomial 21,[1, 5, 113, 95, 28],⟨areaIndex (4,1,9),true,(150677/500000)⟩⟩,
    ⟨.polynomial 22,[114, 95, 1, 12, 83],⟨areaIndex (1,8,9),true,(107989/1000000)⟩⟩, ⟨.polynomial 51,[108, 96, 33, 97, 66],⟨areaIndex (4,5,9),true,(25163/100000)⟩⟩,
    ⟨.polynomial 52,[109, 92, 33, 98, 67],⟨areaIndex (4,6,9),true,(25163/100000)⟩⟩, ⟨.polynomial 25,[14, 120, 108],⟨areaIndex (2,3,1),true,(304923/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(304923/1000000)⟩, ⟨areaIndex (4,6,9),true,(25163/100000)⟩, ⟨areaIndex (4,5,9),true,(25163/100000)⟩,
    ⟨areaIndex (1,8,9),true,(107989/1000000)⟩, ⟨areaIndex (4,1,9),true,(150677/500000)⟩, ⟨areaIndex (2,8,9),true,(75697/500000)⟩,
    ⟨areaIndex (2,4,9),true,(164163/1000000)⟩, ⟨areaIndex (1,7,8),true,(157471/1000000)⟩, ⟨areaIndex (5,7,8),true,(84241/500000)⟩,
    ⟨areaIndex (5,6,8),true,(109901/500000)⟩, ⟨areaIndex (1,8,9),true,(20569/200000)⟩, ⟨areaIndex (3,7,8),true,(11813/100000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 26,[125, 13, 14],⟨areaIndex (2,4,6),true,(91041/250000)⟩⟩, ⟨.polynomial 27,[7, 6, 101],⟨areaIndex (2,4,8),true,(408557/1000000)⟩⟩,
    ⟨.polynomial 53,[123, 15, 100],⟨areaIndex (2,1,7),true,(285143/1000000)⟩⟩, ⟨.polynomial 54,[85, 15, 28],⟨areaIndex (3,4,1),true,(19431/40000)⟩⟩,
    ⟨.polynomial 55,[114, 15, 12],⟨areaIndex (3,5,8),true,(94903/250000)⟩⟩, ⟨.polynomial 56,[0, 74, 104],⟨areaIndex (3,5,9),true,(326351/1000000)⟩⟩,
    ⟨.polynomial 28,[114, 17, 13],⟨areaIndex (3,1,8),true,(368601/1000000)⟩⟩, ⟨.polynomial 28,[115, 87, 18],⟨areaIndex (1,7,8),false,(408289/1000000)⟩⟩,
    ⟨.polynomial 57,[10, 108, 107],⟨areaIndex (4,5,8),true,(43763/100000)⟩⟩, ⟨.polynomial 30,[13, 109, 12],⟨areaIndex (4,1,8),true,(502343/1000000)⟩⟩,
    ⟨.polynomial 30,[87, 110, 13],⟨areaIndex (4,1,9),false,(266191/500000)⟩⟩, ⟨.polynomial 58,[12, 111, 105],⟨areaIndex (4,6,8),true,(43763/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(43763/100000)⟩, ⟨areaIndex (4,1,9),false,(266191/500000)⟩, ⟨areaIndex (4,1,8),true,(502343/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(43763/100000)⟩, ⟨areaIndex (1,7,8),false,(408289/1000000)⟩, ⟨areaIndex (3,1,8),true,(368601/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(326351/1000000)⟩, ⟨areaIndex (3,5,8),true,(94903/250000)⟩, ⟨areaIndex (3,4,1),true,(19431/40000)⟩,
    ⟨areaIndex (2,1,7),true,(285143/1000000)⟩, ⟨areaIndex (2,4,8),true,(408557/1000000)⟩, ⟨areaIndex (2,4,6),true,(91041/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 31,[31, 112, 105],⟨areaIndex (4,7,8),true,(153953/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[34, 11, 88, 87, 86, 85],⟨areaIndex (2,4,9),true,(82337/500000)⟩⟩,
    ⟨.polynomial 39,[104, 13, 135],⟨areaIndex (4,1,6),false,(66649/125000)⟩⟩, ⟨.polynomial 40,[1, 20, 115],⟨areaIndex (2,4,8),true,(102267/250000)⟩⟩,
    ⟨.polynomial 6,[141, 135, 0, 13, 106],⟨areaIndex (2,7,8),true,(182949/1000000)⟩⟩, ⟨.polynomial 7,[17, 129, 144, 13, 97],⟨areaIndex (2,3,4),true,(105139/500000)⟩⟩,
    ⟨.polynomial 9,[0, 5, 143, 130, 107],⟨areaIndex (3,4,7),true,(139477/1000000)⟩⟩, ⟨.polynomial 59,[1, 119, 3, 130, 101],⟨areaIndex (2,4,9),true,(34671/200000)⟩⟩,
    ⟨.polynomial 43,[1, 120, 131, 7, 102],⟨areaIndex (4,7,9),true,(62611/500000)⟩⟩, ⟨.polynomial 60,[21, 38, 144, 14, 107],⟨areaIndex (3,5,1),true,(87259/500000)⟩⟩,
    ⟨.polynomial 44,[143, 15, 141, 131, 114],⟨areaIndex (1,6,8),true,(96449/500000)⟩⟩, ⟨.polynomial 12,[146, 13, 142, 126, 113],⟨areaIndex (5,1,8),true,(206689/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(206689/1000000)⟩, ⟨areaIndex (1,6,8),true,(96449/500000)⟩, ⟨areaIndex (3,5,1),true,(87259/500000)⟩,
    ⟨areaIndex (4,7,9),true,(62611/500000)⟩, ⟨areaIndex (2,4,9),true,(34671/200000)⟩, ⟨areaIndex (3,4,7),true,(139477/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(105139/500000)⟩, ⟨areaIndex (2,7,8),true,(182949/1000000)⟩, ⟨areaIndex (2,4,8),true,(102267/250000)⟩,
    ⟨areaIndex (4,1,6),false,(66649/125000)⟩, ⟨areaIndex (2,4,9),true,(82337/500000)⟩, ⟨areaIndex (4,7,8),true,(153953/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 13,[147, 28, 142, 127, 114],⟨areaIndex (5,1,9),true,(150067/1000000)⟩⟩, ⟨.polynomial 45,[24, 134, 146, 62, 10],⟨areaIndex (2,3,6),true,(135333/1000000)⟩⟩,
    ⟨.polynomial 46,[63, 122, 132, 14, 105],⟨areaIndex (4,6,7),true,(174943/1000000)⟩⟩, ⟨.polynomial 47,[24, 123, 10, 125, 19],⟨areaIndex (2,6,7),true,(106621/1000000)⟩⟩,
    ⟨.polynomial 16,[155, 18, 147, 140, 117],⟨areaIndex (3,1,8),true,(184813/500000)⟩⟩, ⟨.polynomial 17,[156, 16, 12, 141, 118],⟨areaIndex (3,7,8),true,(122537/1000000)⟩⟩,
    ⟨.polynomial 61,[142, 129, 25, 130, 108],⟨areaIndex (3,8,9),true,(46533/500000)⟩⟩, ⟨.polynomial 48,[22, 8, 19, 7, 108],⟨areaIndex (5,6,8),true,(14903/62500)⟩⟩,
    ⟨.polynomial 49,[23, 128, 19, 0, 108],⟨areaIndex (5,7,8),true,(36189/200000)⟩⟩, ⟨.polynomial 62,[21, 132, 133, 1, 111],⟨areaIndex (6,8,9),true,(47767/500000)⟩⟩,
    ⟨.polynomial 50,[24, 130, 21, 11, 110],⟨areaIndex (1,7,8),true,(168249/1000000)⟩⟩, ⟨.polynomial 21,[15, 38, 153, 135, 24],⟨areaIndex (2,8,9),true,(39099/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(39099/250000)⟩, ⟨areaIndex (1,7,8),true,(168249/1000000)⟩, ⟨areaIndex (6,8,9),true,(47767/500000)⟩,
    ⟨areaIndex (5,7,8),true,(36189/200000)⟩, ⟨areaIndex (5,6,8),true,(14903/62500)⟩, ⟨areaIndex (3,8,9),true,(46533/500000)⟩,
    ⟨areaIndex (3,7,8),true,(122537/1000000)⟩, ⟨areaIndex (3,1,8),true,(184813/500000)⟩, ⟨areaIndex (2,6,7),true,(106621/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(174943/1000000)⟩, ⟨areaIndex (2,3,6),true,(135333/1000000)⟩, ⟨areaIndex (5,1,9),true,(150067/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 21,[16, 39, 154, 136, 69],⟨areaIndex (4,1,9),true,(308153/1000000)⟩⟩, ⟨.polynomial 22,[155, 136, 1, 12, 124],⟨areaIndex (1,8,9),true,(55593/500000)⟩⟩,
    ⟨.polynomial 51,[149, 137, 32, 138, 107],⟨areaIndex (4,5,9),true,(66661/250000)⟩⟩, ⟨.polynomial 52,[150, 5, 74, 139, 108],⟨areaIndex (4,6,9),true,(253241/1000000)⟩⟩,
    ⟨.polynomial 25,[14, 161, 149],⟨areaIndex (2,3,1),true,(321333/1000000)⟩⟩, ⟨.polynomial 26,[166, 13, 14],⟨areaIndex (2,4,6),true,(93641/250000)⟩⟩,
    ⟨.polynomial 27,[22, 6, 142],⟨areaIndex (2,4,8),true,(422751/1000000)⟩⟩, ⟨.polynomial 53,[164, 15, 141],⟨areaIndex (2,1,7),true,(292621/1000000)⟩⟩,
    ⟨.polynomial 63,[16, 27, 140],⟨areaIndex (2,6,8),true,(38257/100000)⟩⟩, ⟨.polynomial 54,[127, 16, 35],⟨areaIndex (3,4,1),true,(134927/250000)⟩⟩,
    ⟨.polynomial 64,[157, 15, 146],⟨areaIndex (3,4,8),true,(139533/500000)⟩⟩, ⟨.polynomial 55,[157, 17, 14],⟨areaIndex (3,5,8),true,(198241/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(198241/500000)⟩, ⟨areaIndex (3,4,8),true,(139533/500000)⟩, ⟨areaIndex (3,4,1),true,(134927/250000)⟩,
    ⟨areaIndex (2,6,8),true,(38257/100000)⟩, ⟨areaIndex (2,1,7),true,(292621/1000000)⟩, ⟨areaIndex (2,4,8),true,(422751/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(93641/250000)⟩, ⟨areaIndex (2,3,1),true,(321333/1000000)⟩, ⟨areaIndex (4,6,9),true,(253241/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(66661/250000)⟩, ⟨areaIndex (1,8,9),true,(55593/500000)⟩, ⟨areaIndex (4,1,9),true,(308153/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 56,[0, 117, 147],⟨areaIndex (3,5,9),true,(343221/1000000)⟩⟩, ⟨.polynomial 28,[157, 19, 14],⟨areaIndex (3,1,8),true,(191893/500000)⟩⟩,
    ⟨.polynomial 28,[158, 130, 20],⟨areaIndex (1,7,8),false,(201941/500000)⟩⟩, ⟨.polynomial 65,[157, 21, 147],⟨areaIndex (3,6,8),true,(308537/1000000)⟩⟩,
    ⟨.polynomial 57,[13, 152, 151],⟨areaIndex (4,5,8),true,(113161/250000)⟩⟩, ⟨.polynomial 30,[16, 153, 15],⟨areaIndex (4,1,8),true,(512339/1000000)⟩⟩,
    ⟨.polynomial 30,[131, 154, 16],⟨areaIndex (4,1,9),false,(105837/200000)⟩⟩, ⟨.polynomial 58,[15, 155, 21],⟨areaIndex (4,6,8),true,(17671/40000)⟩⟩,
    ⟨.polynomial 31,[35, 156, 149],⟨areaIndex (4,7,8),true,(155611/500000)⟩⟩, ⟨.polynomial 66,[143, 178, 12],⟨areaIndex (1,6,8),false,(90323/200000)⟩⟩,
    ⟨.polynomial 6,[183, 177, 15, 14, 148],⟨areaIndex (2,7,8),true,(594/3125)⟩⟩, ⟨.polynomial 7,[18, 12, 186, 13, 139],⟨areaIndex (2,3,4),true,(112901/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(112901/500000)⟩, ⟨areaIndex (2,7,8),true,(594/3125)⟩, ⟨areaIndex (1,6,8),false,(90323/200000)⟩,
    ⟨areaIndex (4,7,8),true,(155611/500000)⟩, ⟨areaIndex (4,6,8),true,(17671/40000)⟩, ⟨areaIndex (4,1,9),false,(105837/200000)⟩,
    ⟨areaIndex (4,1,8),true,(512339/1000000)⟩, ⟨areaIndex (4,5,8),true,(113161/250000)⟩, ⟨areaIndex (3,6,8),true,(308537/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(201941/500000)⟩, ⟨areaIndex (3,1,8),true,(191893/500000)⟩, ⟨areaIndex (3,5,9),true,(343221/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 67,[38, 30, 170, 10, 141],⟨areaIndex (3,1,7),true,(96981/1000000)⟩⟩, ⟨.polynomial 9,[1, 4, 186, 14, 150],⟨areaIndex (3,4,7),true,(147989/1000000)⟩⟩,
    ⟨.polynomial 59,[2, 162, 19, 173, 144],⟨areaIndex (2,4,9),true,(18153/100000)⟩⟩, ⟨.polynomial 43,[1, 163, 174, 6, 145],⟨areaIndex (4,7,9),true,(128533/1000000)⟩⟩,
    ⟨.polynomial 60,[23, 40, 187, 14, 150],⟨areaIndex (3,5,1),true,(187117/1000000)⟩⟩, ⟨.polynomial 12,[188, 11, 184, 168, 155],⟨areaIndex (5,1,8),true,(41901/200000)⟩⟩,
    ⟨.polynomial 13,[189, 29, 184, 169, 156],⟨areaIndex (5,1,9),true,(75991/500000)⟩⟩, ⟨.polynomial 45,[25, 176, 188, 104, 138],⟨areaIndex (4,1,6),true,(224107/1000000)⟩⟩,
    ⟨.polynomial 68,[189, 16, 23, 177, 10],⟨areaIndex (2,3,6),true,(71159/500000)⟩⟩, ⟨.polynomial 68,[190, 17, 24, 178, 140],⟨areaIndex (1,6,8),true,(7879/40000)⟩⟩,
    ⟨.polynomial 46,[107, 166, 176, 14, 149],⟨areaIndex (4,6,7),true,(175797/1000000)⟩⟩, ⟨.polynomial 47,[27, 167, 12, 169, 20],⟨areaIndex (2,6,7),true,(111149/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(111149/1000000)⟩, ⟨areaIndex (4,6,7),true,(175797/1000000)⟩, ⟨areaIndex (1,6,8),true,(7879/40000)⟩,
    ⟨areaIndex (2,3,6),true,(71159/500000)⟩, ⟨areaIndex (4,1,6),true,(224107/1000000)⟩, ⟨areaIndex (5,1,9),true,(75991/500000)⟩,
    ⟨areaIndex (5,1,8),true,(41901/200000)⟩, ⟨areaIndex (3,5,1),true,(187117/1000000)⟩, ⟨areaIndex (4,7,9),true,(128533/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(18153/100000)⟩, ⟨areaIndex (3,4,7),true,(147989/1000000)⟩, ⟨areaIndex (3,1,7),true,(96981/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 17,[199, 15, 13, 25, 161],⟨areaIndex (3,7,8),true,(12609/100000)⟩⟩, ⟨.polynomial 61,[26, 172, 25, 173, 151],⟨areaIndex (3,8,9),true,(95459/1000000)⟩⟩,
    ⟨.polynomial 48,[21, 4, 18, 8, 151],⟨areaIndex (5,6,8),true,(123889/500000)⟩⟩, ⟨.polynomial 69,[22, 40, 18, 9, 152],⟨areaIndex (5,7,8),true,(192753/1000000)⟩⟩,
    ⟨.polynomial 62,[20, 175, 176, 1, 154],⟨areaIndex (6,8,9),true,(48719/500000)⟩⟩, ⟨.polynomial 50,[23, 173, 20, 7, 153],⟨areaIndex (1,7,8),true,(172749/1000000)⟩⟩,
    ⟨.polynomial 21,[15, 40, 196, 178, 23],⟨areaIndex (2,8,9),true,(32021/200000)⟩⟩, ⟨.polynomial 21,[16, 41, 197, 179, 112],⟨areaIndex (4,1,9),true,(9799/31250)⟩⟩,
    ⟨.polynomial 22,[198, 179, 1, 13, 167],⟨areaIndex (1,8,9),true,(28069/250000)⟩⟩, ⟨.polynomial 51,[192, 180, 32, 181, 150],⟨areaIndex (4,5,9),true,(27737/100000)⟩⟩,
    ⟨.polynomial 52,[193, 5, 117, 182, 151],⟨areaIndex (4,6,9),true,(63613/250000)⟩⟩, ⟨.polynomial 25,[14, 204, 192],⟨areaIndex (2,3,1),true,(164159/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(164159/500000)⟩, ⟨areaIndex (4,6,9),true,(63613/250000)⟩, ⟨areaIndex (4,5,9),true,(27737/100000)⟩,
    ⟨areaIndex (1,8,9),true,(28069/250000)⟩, ⟨areaIndex (4,1,9),true,(9799/31250)⟩, ⟨areaIndex (2,8,9),true,(32021/200000)⟩,
    ⟨areaIndex (1,7,8),true,(172749/1000000)⟩, ⟨areaIndex (6,8,9),true,(48719/500000)⟩, ⟨areaIndex (5,7,8),true,(192753/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(123889/500000)⟩, ⟨areaIndex (3,8,9),true,(95459/1000000)⟩, ⟨areaIndex (3,7,8),true,(12609/100000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 26,[209, 12, 13],⟨areaIndex (2,4,6),true,(189973/500000)⟩⟩, ⟨.polynomial 27,[22, 6, 185],⟨areaIndex (2,4,8),true,(86927/200000)⟩⟩,
    ⟨.polynomial 53,[207, 14, 184],⟨areaIndex (2,1,7),true,(297149/1000000)⟩⟩, ⟨.polynomial 63,[15, 28, 183],⟨areaIndex (2,6,8),true,(394229/1000000)⟩⟩,
    ⟨.polynomial 54,[170, 38, 34],⟨areaIndex (3,4,1),true,(70483/125000)⟩⟩, ⟨.polynomial 70,[171, 37, 33],⟨areaIndex (3,4,6),true,(418051/1000000)⟩⟩,
    ⟨.polynomial 64,[201, 16, 190],⟨areaIndex (3,4,8),true,(281459/1000000)⟩⟩, ⟨.polynomial 55,[201, 18, 15],⟨areaIndex (3,5,8),true,(411843/1000000)⟩⟩,
    ⟨.polynomial 56,[0, 161, 191],⟨areaIndex (3,5,9),true,(179291/500000)⟩⟩, ⟨.polynomial 28,[32, 20, 15],⟨areaIndex (3,1,8),true,(19791/50000)⟩⟩,
    ⟨.polynomial 28,[33, 174, 21],⟨areaIndex (1,7,8),false,(99087/250000)⟩⟩, ⟨.polynomial 65,[201, 22, 191],⟨areaIndex (3,6,8),true,(31209/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(31209/100000)⟩, ⟨areaIndex (1,7,8),false,(99087/250000)⟩, ⟨areaIndex (3,1,8),true,(19791/50000)⟩,
    ⟨areaIndex (3,5,9),true,(179291/500000)⟩, ⟨areaIndex (3,5,8),true,(411843/1000000)⟩, ⟨areaIndex (3,4,8),true,(281459/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(418051/1000000)⟩, ⟨areaIndex (3,4,1),true,(70483/125000)⟩, ⟨areaIndex (2,6,8),true,(394229/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(297149/1000000)⟩, ⟨areaIndex (2,4,8),true,(86927/200000)⟩, ⟨areaIndex (2,4,6),true,(189973/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 57,[14, 196, 195],⟨areaIndex (4,5,8),true,(46337/100000)⟩⟩, ⟨.polynomial 30,[17, 197, 16],⟨areaIndex (4,1,8),true,(129711/250000)⟩⟩,
    ⟨.polynomial 30,[175, 198, 17],⟨areaIndex (4,1,9),false,(105619/200000)⟩⟩, ⟨.polynomial 58,[16, 199, 22],⟨areaIndex (4,6,8),true,(44489/100000)⟩⟩,
    ⟨.polynomial 31,[36, 200, 193],⟨areaIndex (4,7,8),true,(314533/1000000)⟩⟩, ⟨.polynomial 39,[16, 222, 33],⟨areaIndex (2,4,1),true,(697053/1000000)⟩⟩,
    ⟨.polynomial 66,[188, 223, 14],⟨areaIndex (1,6,8),false,(109989/250000)⟩⟩, ⟨.polynomial 6,[228, 222, 17, 16, 193],⟨areaIndex (2,7,8),true,(195579/1000000)⟩⟩,
    ⟨.polynomial 7,[20, 13, 231, 15, 184],⟨areaIndex (2,3,4),true,(58461/250000)⟩⟩, ⟨.polynomial 67,[40, 32, 215, 11, 186],⟨areaIndex (3,1,7),true,(25659/250000)⟩⟩,
    ⟨.polynomial 9,[1, 5, 231, 15, 195],⟨areaIndex (3,4,7),true,(153371/1000000)⟩⟩, ⟨.polynomial 59,[2, 207, 21, 218, 189],⟨areaIndex (2,4,9),true,(187107/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(187107/1000000)⟩, ⟨areaIndex (3,4,7),true,(153371/1000000)⟩, ⟨areaIndex (3,1,7),true,(25659/250000)⟩,
    ⟨areaIndex (2,3,4),true,(58461/250000)⟩, ⟨areaIndex (2,7,8),true,(195579/1000000)⟩, ⟨areaIndex (1,6,8),false,(109989/250000)⟩,
    ⟨areaIndex (2,4,1),true,(697053/1000000)⟩, ⟨areaIndex (4,7,8),true,(314533/1000000)⟩, ⟨areaIndex (4,6,8),true,(44489/100000)⟩,
    ⟨areaIndex (4,1,9),false,(105619/200000)⟩, ⟨areaIndex (4,1,8),true,(129711/250000)⟩, ⟨areaIndex (4,5,8),true,(46337/100000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 43,[1, 208, 219, 7, 190],⟨areaIndex (4,7,9),true,(65483/500000)⟩⟩, ⟨.polynomial 71,[7, 218, 230, 20, 201],⟨areaIndex (4,1,6),true,(228899/1000000)⟩⟩,
    ⟨.polynomial 60,[26, 44, 233, 16, 196],⟨areaIndex (3,5,1),true,(48323/250000)⟩⟩, ⟨.polynomial 12,[234, 13, 230, 214, 201],⟨areaIndex (5,1,8),true,(211337/1000000)⟩⟩,
    ⟨.polynomial 13,[235, 32, 230, 215, 202],⟨areaIndex (5,1,9),true,(153507/1000000)⟩⟩, ⟨.polynomial 68,[234, 17, 25, 222, 10],⟨areaIndex (2,3,6),true,(29861/200000)⟩⟩,
    ⟨.polynomial 68,[235, 18, 26, 223, 185],⟨areaIndex (1,6,8),true,(20131/100000)⟩⟩, ⟨.polynomial 46,[25, 211, 221, 15, 194],⟨areaIndex (4,6,7),true,(177739/1000000)⟩⟩,
    ⟨.polynomial 47,[29, 212, 12, 214, 21],⟨areaIndex (2,6,7),true,(57807/500000)⟩⟩, ⟨.polynomial 17,[244, 16, 13, 26, 206],⟨areaIndex (3,7,8),true,(129643/1000000)⟩⟩,
    ⟨.polynomial 72,[32, 6, 237, 21, 195],⟨areaIndex (2,5,8),true,(563743/1000000)⟩⟩, ⟨.polynomial 61,[28, 218, 27, 219, 197],⟨areaIndex (3,8,9),true,(6123/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6123/62500)⟩, ⟨areaIndex (2,5,8),true,(563743/1000000)⟩, ⟨areaIndex (3,7,8),true,(129643/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(57807/500000)⟩, ⟨areaIndex (4,6,7),true,(177739/1000000)⟩, ⟨areaIndex (1,6,8),true,(20131/100000)⟩,
    ⟨areaIndex (2,3,6),true,(29861/200000)⟩, ⟨areaIndex (5,1,9),true,(153507/1000000)⟩, ⟨areaIndex (5,1,8),true,(211337/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(48323/250000)⟩, ⟨areaIndex (4,1,6),true,(228899/1000000)⟩, ⟨areaIndex (4,7,9),true,(65483/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 48,[23, 5, 20, 8, 197],⟨areaIndex (5,6,8),true,(255399/1000000)⟩⟩, ⟨.polynomial 69,[24, 43, 20, 9, 198],⟨areaIndex (5,7,8),true,(49947/250000)⟩⟩,
    ⟨.polynomial 62,[22, 221, 222, 1, 200],⟨areaIndex (6,8,9),true,(19791/200000)⟩⟩, ⟨.polynomial 50,[25, 219, 22, 8, 199],⟨areaIndex (1,7,8),true,(35381/200000)⟩⟩,
    ⟨.polynomial 21,[16, 43, 242, 224, 25],⟨areaIndex (2,8,9),true,(40499/250000)⟩⟩, ⟨.polynomial 21,[17, 44, 243, 225, 158],⟨areaIndex (4,1,9),true,(158309/500000)⟩⟩,
    ⟨.polynomial 22,[244, 225, 1, 13, 213],⟨areaIndex (1,8,9),true,(112951/1000000)⟩⟩, ⟨.polynomial 51,[238, 226, 34, 227, 196],⟨areaIndex (4,5,9),true,(143569/500000)⟩⟩,
    ⟨.polynomial 52,[239, 5, 163, 228, 197],⟨areaIndex (4,6,9),true,(31927/125000)⟩⟩, ⟨.polynomial 25,[15, 250, 238],⟨areaIndex (2,3,1),true,(67061/200000)⟩⟩,
    ⟨.polynomial 26,[255, 13, 14],⟨areaIndex (2,4,6),true,(386353/1000000)⟩⟩, ⟨.polynomial 27,[23, 6, 231],⟨areaIndex (2,4,8),true,(442103/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(442103/1000000)⟩, ⟨areaIndex (2,4,6),true,(386353/1000000)⟩, ⟨areaIndex (2,3,1),true,(67061/200000)⟩,
    ⟨areaIndex (4,6,9),true,(31927/125000)⟩, ⟨areaIndex (4,5,9),true,(143569/500000)⟩, ⟨areaIndex (1,8,9),true,(112951/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(158309/500000)⟩, ⟨areaIndex (2,8,9),true,(40499/250000)⟩, ⟨areaIndex (1,7,8),true,(35381/200000)⟩,
    ⟨areaIndex (6,8,9),true,(19791/200000)⟩, ⟨areaIndex (5,7,8),true,(49947/250000)⟩, ⟨areaIndex (5,6,8),true,(255399/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 53,[253, 15, 230],⟨areaIndex (2,1,7),true,(150807/500000)⟩⟩, ⟨.polynomial 63,[16, 29, 229],⟨areaIndex (2,6,8),true,(404193/1000000)⟩⟩,
    ⟨.polynomial 54,[216, 40, 36],⟨areaIndex (3,4,1),true,(582403/1000000)⟩⟩, ⟨.polynomial 70,[217, 39, 35],⟨areaIndex (3,4,6),true,(424719/1000000)⟩⟩,
    ⟨.polynomial 64,[247, 16, 236],⟨areaIndex (3,4,8),true,(4437/15625)⟩⟩, ⟨.polynomial 55,[247, 19, 15],⟨areaIndex (3,5,8),true,(422431/1000000)⟩⟩,
    ⟨.polynomial 56,[0, 207, 237],⟨areaIndex (3,5,9),true,(36917/100000)⟩⟩, ⟨.polynomial 28,[33, 21, 15],⟨areaIndex (3,1,8),true,(12787/31250)⟩⟩,
    ⟨.polynomial 28,[34, 220, 22],⟨areaIndex (1,7,8),false,(19357/50000)⟩⟩, ⟨.polynomial 65,[247, 23, 237],⟨areaIndex (3,6,8),true,(315643/1000000)⟩⟩,
    ⟨.polynomial 57,[14, 242, 241],⟨areaIndex (4,5,8),true,(236569/500000)⟩⟩, ⟨.polynomial 30,[17, 243, 16],⟨areaIndex (4,1,8),true,(522569/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(522569/1000000)⟩, ⟨areaIndex (4,5,8),true,(236569/500000)⟩, ⟨areaIndex (3,6,8),true,(315643/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(19357/50000)⟩, ⟨areaIndex (3,1,8),true,(12787/31250)⟩, ⟨areaIndex (3,5,9),true,(36917/100000)⟩,
    ⟨areaIndex (3,5,8),true,(422431/1000000)⟩, ⟨areaIndex (3,4,8),true,(4437/15625)⟩, ⟨areaIndex (3,4,6),true,(424719/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(582403/1000000)⟩, ⟨areaIndex (2,6,8),true,(404193/1000000)⟩, ⟨areaIndex (2,1,7),true,(150807/500000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 30,[221, 244, 17],⟨areaIndex (4,1,9),false,(26371/50000)⟩⟩, ⟨.polynomial 58,[16, 245, 22],⟨areaIndex (4,6,8),true,(447371/1000000)⟩⟩,
    ⟨.polynomial 31,[37, 246, 239],⟨areaIndex (4,7,8),true,(158483/500000)⟩⟩, ⟨.polynomial 39,[16, 268, 37],⟨areaIndex (2,4,1),true,(177063/250000)⟩⟩,
    ⟨.polynomial 66,[269, 14, 33],⟨areaIndex (2,1,8),true,(698503/1000000)⟩⟩, ⟨.polynomial 66,[235, 270, 15],⟨areaIndex (1,6,8),false,(53749/125000)⟩⟩,
    ⟨.polynomial 6,[275, 1, 18, 17, 240],⟨areaIndex (2,7,8),true,(50059/250000)⟩⟩, ⟨.polynomial 7,[21, 14, 278, 16, 231],⟨areaIndex (2,3,4),true,(6029/25000)⟩⟩,
    ⟨.polynomial 73,[22, 14, 279, 41, 232],⟨areaIndex (2,3,5),true,(64423/250000)⟩⟩, ⟨.polynomial 67,[42, 35, 263, 13, 234],⟨areaIndex (3,1,7),true,(107237/1000000)⟩⟩,
    ⟨.polynomial 9,[2, 7, 279, 17, 243],⟨areaIndex (3,4,7),true,(158171/1000000)⟩⟩, ⟨.polynomial 59,[3, 255, 23, 266, 237],⟨areaIndex (2,4,9),true,(38249/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38249/200000)⟩, ⟨areaIndex (3,4,7),true,(158171/1000000)⟩, ⟨areaIndex (3,1,7),true,(107237/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(64423/250000)⟩, ⟨areaIndex (2,3,4),true,(6029/25000)⟩, ⟨areaIndex (2,7,8),true,(50059/250000)⟩,
    ⟨areaIndex (1,6,8),false,(53749/125000)⟩, ⟨areaIndex (2,1,8),true,(698503/1000000)⟩, ⟨areaIndex (2,4,1),true,(177063/250000)⟩,
    ⟨areaIndex (4,7,8),true,(158483/500000)⟩, ⟨areaIndex (4,6,8),true,(447371/1000000)⟩, ⟨areaIndex (4,1,9),false,(26371/50000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 43,[1, 256, 267, 9, 238],⟨areaIndex (4,7,9),true,(132991/1000000)⟩⟩, ⟨.polynomial 74,[4, 35, 38, 267, 238],⟨areaIndex (2,5,7),true,(2207/12500)⟩⟩,
    ⟨.polynomial 71,[10, 267, 279, 23, 250],⟨areaIndex (4,1,6),true,(117149/500000)⟩⟩, ⟨.polynomial 60,[29, 47, 282, 19, 245],⟨areaIndex (3,5,1),true,(39911/200000)⟩⟩,
    ⟨.polynomial 12,[283, 16, 11, 263, 250],⟨areaIndex (5,1,8),true,(212809/1000000)⟩⟩, ⟨.polynomial 13,[284, 35, 279, 264, 251],⟨areaIndex (5,1,9),true,(154367/1000000)⟩⟩,
    ⟨.polynomial 68,[283, 20, 28, 271, 12],⟨areaIndex (2,3,6),true,(19461/125000)⟩⟩, ⟨.polynomial 68,[284, 21, 29, 272, 234],⟨areaIndex (1,6,8),true,(205163/1000000)⟩⟩,
    ⟨.polynomial 46,[28, 260, 270, 18, 243],⟨areaIndex (4,6,7),true,(179623/1000000)⟩⟩, ⟨.polynomial 47,[32, 261, 14, 263, 24],⟨areaIndex (2,6,7),true,(30139/250000)⟩⟩,
    ⟨.polynomial 17,[293, 19, 15, 29, 255],⟨areaIndex (3,7,8),true,(6639/50000)⟩⟩, ⟨.polynomial 61,[30, 266, 29, 267, 245],⟨areaIndex (3,8,9),true,(99819/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(99819/1000000)⟩, ⟨areaIndex (3,7,8),true,(6639/50000)⟩, ⟨areaIndex (2,6,7),true,(30139/250000)⟩,
    ⟨areaIndex (4,6,7),true,(179623/1000000)⟩, ⟨areaIndex (1,6,8),true,(205163/1000000)⟩, ⟨areaIndex (2,3,6),true,(19461/125000)⟩,
    ⟨areaIndex (5,1,9),true,(154367/1000000)⟩, ⟨areaIndex (5,1,8),true,(212809/1000000)⟩, ⟨areaIndex (3,5,1),true,(39911/200000)⟩,
    ⟨areaIndex (4,1,6),true,(117149/500000)⟩, ⟨areaIndex (2,5,7),true,(2207/12500)⟩, ⟨areaIndex (4,7,9),true,(132991/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 48,[25, 4, 22, 7, 245],⟨areaIndex (5,6,8),true,(262179/1000000)⟩⟩, ⟨.polynomial 69,[26, 45, 22, 8, 246],⟨areaIndex (5,7,8),true,(51527/250000)⟩⟩,
    ⟨.polynomial 62,[24, 269, 270, 1, 248],⟨areaIndex (6,8,9),true,(12533/125000)⟩⟩, ⟨.polynomial 50,[27, 267, 24, 7, 247],⟨areaIndex (1,7,8),true,(180167/1000000)⟩⟩,
    ⟨.polynomial 21,[16, 45, 290, 272, 27],⟨areaIndex (2,8,9),true,(163329/1000000)⟩⟩, ⟨.polynomial 21,[17, 46, 291, 273, 206],⟨areaIndex (4,1,9),true,(63763/200000)⟩⟩,
    ⟨.polynomial 22,[292, 273, 1, 12, 261],⟨areaIndex (1,8,9),true,(113387/1000000)⟩⟩, ⟨.polynomial 51,[286, 274, 36, 275, 244],⟨areaIndex (4,5,9),true,(29387/100000)⟩⟩,
    ⟨.polynomial 52,[287, 5, 211, 276, 245],⟨areaIndex (4,6,9),true,(256249/1000000)⟩⟩, ⟨.polynomial 25,[14, 298, 286],⟨areaIndex (2,3,1),true,(42711/125000)⟩⟩,
    ⟨.polynomial 26,[303, 12, 13],⟨areaIndex (2,4,6),true,(393179/1000000)⟩⟩, ⟨.polynomial 27,[23, 6, 279],⟨areaIndex (2,4,8),true,(223787/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(223787/500000)⟩, ⟨areaIndex (2,4,6),true,(393179/1000000)⟩, ⟨areaIndex (2,3,1),true,(42711/125000)⟩,
    ⟨areaIndex (4,6,9),true,(256249/1000000)⟩, ⟨areaIndex (4,5,9),true,(29387/100000)⟩, ⟨areaIndex (1,8,9),true,(113387/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(63763/200000)⟩, ⟨areaIndex (2,8,9),true,(163329/1000000)⟩, ⟨areaIndex (1,7,8),true,(180167/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(12533/125000)⟩, ⟨areaIndex (5,7,8),true,(51527/250000)⟩, ⟨areaIndex (5,6,8),true,(262179/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 75,[22, 29, 10],⟨areaIndex (2,5,8),true,(72863/125000)⟩⟩, ⟨.polynomial 53,[302, 15, 279],⟨areaIndex (2,1,7),true,(76639/250000)⟩⟩,
    ⟨.polynomial 63,[16, 31, 278],⟨areaIndex (2,6,8),true,(12931/31250)⟩⟩, ⟨.polynomial 54,[265, 43, 39],⟨areaIndex (3,4,1),true,(149873/250000)⟩⟩,
    ⟨.polynomial 76,[29, 290, 19],⟨areaIndex (3,4,6),true,(215397/500000)⟩⟩, ⟨.polynomial 64,[296, 17, 285],⟨areaIndex (3,4,8),true,(285819/1000000)⟩⟩,
    ⟨.polynomial 55,[296, 19, 16],⟨areaIndex (3,5,8),true,(26993/62500)⟩⟩, ⟨.polynomial 56,[0, 256, 286],⟨areaIndex (3,5,9),true,(378627/1000000)⟩⟩,
    ⟨.polynomial 28,[34, 21, 16],⟨areaIndex (3,1,8),true,(52523/125000)⟩⟩, ⟨.polynomial 28,[35, 269, 22],⟨areaIndex (1,7,8),false,(189701/500000)⟩⟩,
    ⟨.polynomial 65,[296, 23, 286],⟨areaIndex (3,6,8),true,(15939/50000)⟩⟩, ⟨.polynomial 57,[15, 291, 290],⟨areaIndex (4,5,8),true,(47987/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47987/100000)⟩, ⟨areaIndex (3,6,8),true,(15939/50000)⟩, ⟨areaIndex (1,7,8),false,(189701/500000)⟩,
    ⟨areaIndex (3,1,8),true,(52523/125000)⟩, ⟨areaIndex (3,5,9),true,(378627/1000000)⟩, ⟨areaIndex (3,5,8),true,(26993/62500)⟩,
    ⟨areaIndex (3,4,8),true,(285819/1000000)⟩, ⟨areaIndex (3,4,6),true,(215397/500000)⟩, ⟨areaIndex (3,4,1),true,(149873/250000)⟩,
    ⟨areaIndex (2,6,8),true,(12931/31250)⟩, ⟨areaIndex (2,1,7),true,(76639/250000)⟩, ⟨areaIndex (2,5,8),true,(72863/125000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 30,[18, 292, 17],⟨areaIndex (4,1,8),true,(262601/500000)⟩⟩, ⟨.polynomial 30,[270, 293, 18],⟨areaIndex (4,1,9),false,(65873/125000)⟩⟩,
    ⟨.polynomial 58,[17, 294, 23],⟨areaIndex (4,6,8),true,(449513/1000000)⟩⟩, ⟨.polynomial 31,[38, 295, 288],⟨areaIndex (4,7,8),true,(318991/1000000)⟩⟩,
    ⟨.polynomial 39,[17, 317, 37],⟨areaIndex (2,4,1),true,(720477/1000000)⟩⟩, ⟨.polynomial 66,[318, 14, 33],⟨areaIndex (2,1,8),true,(142391/200000)⟩⟩,
    ⟨.polynomial 66,[284, 319, 15],⟨areaIndex (1,6,8),false,(420393/1000000)⟩⟩, ⟨.polynomial 6,[324, 1, 19, 17, 289],⟨areaIndex (2,7,8),true,(205399/1000000)⟩⟩,
    ⟨.polynomial 7,[22, 14, 327, 16, 280],⟨areaIndex (2,3,4),true,(247673/1000000)⟩⟩, ⟨.polynomial 73,[23, 14, 328, 41, 281],⟨areaIndex (2,3,5),true,(134101/500000)⟩⟩,
    ⟨.polynomial 67,[42, 35, 312, 13, 283],⟨areaIndex (3,1,7),true,(111419/1000000)⟩⟩, ⟨.polynomial 9,[2, 7, 328, 17, 292],⟨areaIndex (3,4,7),true,(81191/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(81191/500000)⟩, ⟨areaIndex (3,1,7),true,(111419/1000000)⟩, ⟨areaIndex (2,3,5),true,(134101/500000)⟩,
    ⟨areaIndex (2,3,4),true,(247673/1000000)⟩, ⟨areaIndex (2,7,8),true,(205399/1000000)⟩, ⟨areaIndex (1,6,8),false,(420393/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(142391/200000)⟩, ⟨areaIndex (2,4,1),true,(720477/1000000)⟩, ⟨areaIndex (4,7,8),true,(318991/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(449513/1000000)⟩, ⟨areaIndex (4,1,9),false,(65873/125000)⟩, ⟨areaIndex (4,1,8),true,(262601/500000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 59,[3, 304, 24, 315, 286],⟨areaIndex (2,4,9),true,(973/5000)⟩⟩, ⟨.polynomial 43,[1, 305, 316, 9, 287],⟨areaIndex (4,7,9),true,(8421/62500)⟩⟩,
    ⟨.polynomial 74,[4, 36, 25, 316, 287],⟨areaIndex (2,5,7),true,(46509/250000)⟩⟩, ⟨.polynomial 71,[10, 316, 328, 23, 299],⟨areaIndex (4,1,6),true,(239619/1000000)⟩⟩,
    ⟨.polynomial 60,[30, 47, 331, 19, 294],⟨areaIndex (3,5,1),true,(102431/500000)⟩⟩, ⟨.polynomial 12,[332, 16, 11, 312, 299],⟨areaIndex (5,1,8),true,(107407/500000)⟩⟩,
    ⟨.polynomial 13,[333, 36, 328, 313, 300],⟨areaIndex (5,1,9),true,(77493/500000)⟩⟩, ⟨.polynomial 68,[332, 20, 28, 320, 12],⟨areaIndex (2,3,6),true,(8103/50000)⟩⟩,
    ⟨.polynomial 68,[333, 21, 29, 321, 283],⟨areaIndex (1,6,8),true,(208793/1000000)⟩⟩, ⟨.polynomial 46,[28, 309, 319, 18, 292],⟨areaIndex (4,6,7),true,(36263/200000)⟩⟩,
    ⟨.polynomial 47,[32, 310, 14, 312, 24],⟨areaIndex (2,6,7),true,(125491/1000000)⟩⟩, ⟨.polynomial 17,[342, 19, 15, 29, 304],⟨areaIndex (3,7,8),true,(135909/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(135909/1000000)⟩, ⟨areaIndex (2,6,7),true,(125491/1000000)⟩, ⟨areaIndex (4,6,7),true,(36263/200000)⟩,
    ⟨areaIndex (1,6,8),true,(208793/1000000)⟩, ⟨areaIndex (2,3,6),true,(8103/50000)⟩, ⟨areaIndex (5,1,9),true,(77493/500000)⟩,
    ⟨areaIndex (5,1,8),true,(107407/500000)⟩, ⟨areaIndex (3,5,1),true,(102431/500000)⟩, ⟨areaIndex (4,1,6),true,(239619/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(46509/250000)⟩, ⟨areaIndex (4,7,9),true,(8421/62500)⟩, ⟨areaIndex (2,4,9),true,(973/5000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 61,[30, 315, 29, 316, 294],⟨areaIndex (3,8,9),true,(101417/1000000)⟩⟩, ⟨.polynomial 48,[25, 4, 22, 7, 294],⟨areaIndex (5,6,8),true,(4192/15625)⟩⟩,
    ⟨.polynomial 69,[26, 46, 22, 8, 295],⟨areaIndex (5,7,8),true,(105663/500000)⟩⟩, ⟨.polynomial 62,[24, 318, 319, 1, 297],⟨areaIndex (6,8,9),true,(10143/100000)⟩⟩,
    ⟨.polynomial 50,[27, 316, 24, 7, 296],⟨areaIndex (1,7,8),true,(3661/20000)⟩⟩, ⟨.polynomial 21,[16, 46, 339, 321, 27],⟨areaIndex (2,8,9),true,(20543/125000)⟩⟩,
    ⟨.polynomial 21,[17, 47, 340, 322, 255],⟨areaIndex (4,1,9),true,(80133/250000)⟩⟩, ⟨.polynomial 22,[341, 322, 1, 12, 310],⟨areaIndex (1,8,9),true,(56857/500000)⟩⟩,
    ⟨.polynomial 51,[335, 323, 36, 324, 293],⟨areaIndex (4,5,9),true,(299883/1000000)⟩⟩, ⟨.polynomial 52,[336, 5, 260, 325, 294],⟨areaIndex (4,6,9),true,(25699/100000)⟩⟩,
    ⟨.polynomial 25,[14, 347, 335],⟨areaIndex (2,3,1),true,(17403/50000)⟩⟩, ⟨.polynomial 26,[352, 12, 13],⟨areaIndex (2,4,6),true,(199903/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(199903/500000)⟩, ⟨areaIndex (2,3,1),true,(17403/50000)⟩, ⟨areaIndex (4,6,9),true,(25699/100000)⟩,
    ⟨areaIndex (4,5,9),true,(299883/1000000)⟩, ⟨areaIndex (1,8,9),true,(56857/500000)⟩, ⟨areaIndex (4,1,9),true,(80133/250000)⟩,
    ⟨areaIndex (2,8,9),true,(20543/125000)⟩, ⟨areaIndex (1,7,8),true,(3661/20000)⟩, ⟨areaIndex (6,8,9),true,(10143/100000)⟩,
    ⟨areaIndex (5,7,8),true,(105663/500000)⟩, ⟨areaIndex (5,6,8),true,(4192/15625)⟩, ⟨areaIndex (3,8,9),true,(101417/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 27,[23, 6, 328],⟨areaIndex (2,4,8),true,(56493/125000)⟩⟩, ⟨.polynomial 75,[22, 29, 10],⟨areaIndex (2,5,8),true,(602761/1000000)⟩⟩,
    ⟨.polynomial 53,[351, 15, 328],⟨areaIndex (2,1,7),true,(311491/1000000)⟩⟩, ⟨.polynomial 63,[16, 31, 327],⟨areaIndex (2,6,8),true,(42389/100000)⟩⟩,
    ⟨.polynomial 54,[314, 43, 39],⟨areaIndex (3,4,1),true,(981/1600)⟩⟩, ⟨.polynomial 76,[29, 339, 19],⟨areaIndex (3,4,6),true,(436697/1000000)⟩⟩,
    ⟨.polynomial 64,[345, 17, 334],⟨areaIndex (3,4,8),true,(287417/1000000)⟩⟩, ⟨.polynomial 55,[345, 19, 16],⟨areaIndex (3,5,8),true,(88047/200000)⟩⟩,
    ⟨.polynomial 56,[0, 305, 335],⟨areaIndex (3,5,9),true,(193487/500000)⟩⟩, ⟨.polynomial 28,[34, 21, 16],⟨areaIndex (3,1,8),true,(215189/500000)⟩⟩,
    ⟨.polynomial 28,[35, 318, 22],⟨areaIndex (1,7,8),false,(372091/1000000)⟩⟩, ⟨.polynomial 77,[1, 308, 15],⟨areaIndex (3,1,9),true,(397831/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(397831/1000000)⟩, ⟨areaIndex (1,7,8),false,(372091/1000000)⟩, ⟨areaIndex (3,1,8),true,(215189/500000)⟩,
    ⟨areaIndex (3,5,9),true,(193487/500000)⟩, ⟨areaIndex (3,5,8),true,(88047/200000)⟩, ⟨areaIndex (3,4,8),true,(287417/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(436697/1000000)⟩, ⟨areaIndex (3,4,1),true,(981/1600)⟩, ⟨areaIndex (2,6,8),true,(42389/100000)⟩,
    ⟨areaIndex (2,1,7),true,(311491/1000000)⟩, ⟨areaIndex (2,5,8),true,(602761/1000000)⟩, ⟨areaIndex (2,4,8),true,(56493/125000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 65,[346, 24, 336],⟨areaIndex (3,6,8),true,(321909/1000000)⟩⟩, ⟨.polynomial 57,[16, 341, 340],⟨areaIndex (4,5,8),true,(485883/1000000)⟩⟩,
    ⟨.polynomial 30,[19, 342, 18],⟨areaIndex (4,1,8),true,(263623/500000)⟩⟩, ⟨.polynomial 30,[320, 343, 19],⟨areaIndex (4,1,9),false,(526657/1000000)⟩⟩,
    ⟨.polynomial 58,[18, 344, 24],⟨areaIndex (4,6,8),true,(22571/50000)⟩⟩, ⟨.polynomial 31,[39, 345, 338],⟨areaIndex (4,7,8),true,(10023/31250)⟩⟩,
    ⟨.polynomial 39,[18, 367, 38],⟨areaIndex (2,4,1),true,(29297/40000)⟩⟩, ⟨.polynomial 66,[368, 15, 34],⟨areaIndex (2,1,8),true,(725683/1000000)⟩⟩,
    ⟨.polynomial 66,[334, 369, 16],⟨areaIndex (1,6,8),false,(82059/200000)⟩⟩, ⟨.polynomial 6,[374, 1, 20, 18, 339],⟨areaIndex (2,7,8),true,(210293/1000000)⟩⟩,
    ⟨.polynomial 7,[23, 15, 377, 17, 330],⟨areaIndex (2,3,4),true,(126779/500000)⟩⟩, ⟨.polynomial 73,[24, 15, 378, 42, 331],⟨areaIndex (2,3,5),true,(69533/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(69533/250000)⟩, ⟨areaIndex (2,3,4),true,(126779/500000)⟩, ⟨areaIndex (2,7,8),true,(210293/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(82059/200000)⟩, ⟨areaIndex (2,1,8),true,(725683/1000000)⟩, ⟨areaIndex (2,4,1),true,(29297/40000)⟩,
    ⟨areaIndex (4,7,8),true,(10023/31250)⟩, ⟨areaIndex (4,6,8),true,(22571/50000)⟩, ⟨areaIndex (4,1,9),false,(526657/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(263623/500000)⟩, ⟨areaIndex (4,5,8),true,(485883/1000000)⟩, ⟨areaIndex (3,6,8),true,(321909/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 67,[43, 36, 362, 14, 333],⟨areaIndex (3,1,7),true,(28829/250000)⟩⟩, ⟨.polynomial 9,[2, 7, 378, 18, 342],⟨areaIndex (3,4,7),true,(83089/500000)⟩⟩,
    ⟨.polynomial 59,[3, 354, 25, 365, 336],⟨areaIndex (2,4,9),true,(19747/100000)⟩⟩, ⟨.polynomial 43,[1, 355, 366, 9, 337],⟨areaIndex (4,7,9),true,(136287/1000000)⟩⟩,
    ⟨.polynomial 74,[4, 37, 26, 366, 337],⟨areaIndex (2,5,7),true,(195117/1000000)⟩⟩, ⟨.polynomial 71,[10, 366, 378, 24, 349],⟨areaIndex (4,1,6),true,(244263/1000000)⟩⟩,
    ⟨.polynomial 60,[31, 48, 381, 20, 344],⟨areaIndex (3,5,1),true,(42029/200000)⟩⟩, ⟨.polynomial 12,[382, 16, 11, 362, 349],⟨areaIndex (5,1,8),true,(216679/1000000)⟩⟩,
    ⟨.polynomial 68,[381, 19, 28, 369, 11],⟨areaIndex (2,3,6),true,(169047/1000000)⟩⟩, ⟨.polynomial 68,[382, 20, 29, 370, 332],⟨areaIndex (1,6,8),true,(212563/1000000)⟩⟩,
    ⟨.polynomial 46,[28, 358, 368, 17, 341],⟨areaIndex (4,6,7),true,(45731/250000)⟩⟩, ⟨.polynomial 47,[32, 359, 13, 361, 24],⟨areaIndex (2,6,7),true,(65207/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(65207/500000)⟩, ⟨areaIndex (4,6,7),true,(45731/250000)⟩, ⟨areaIndex (1,6,8),true,(212563/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(169047/1000000)⟩, ⟨areaIndex (5,1,8),true,(216679/1000000)⟩, ⟨areaIndex (3,5,1),true,(42029/200000)⟩,
    ⟨areaIndex (4,1,6),true,(244263/1000000)⟩, ⟨areaIndex (2,5,7),true,(195117/1000000)⟩, ⟨areaIndex (4,7,9),true,(136287/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(19747/100000)⟩, ⟨areaIndex (3,4,7),true,(83089/500000)⟩, ⟨areaIndex (3,1,7),true,(28829/250000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 17,[391, 18, 14, 29, 353],⟨areaIndex (3,7,8),true,(138827/1000000)⟩⟩, ⟨.polynomial 19,[17, 364, 43, 5, 353],⟨areaIndex (1,8,9),true,(57513/500000)⟩⟩,
    ⟨.polynomial 61,[31, 365, 30, 366, 344],⟨areaIndex (3,8,9),true,(51411/500000)⟩⟩, ⟨.polynomial 48,[25, 5, 22, 7, 344],⟨areaIndex (5,6,8),true,(54841/200000)⟩⟩,
    ⟨.polynomial 69,[26, 47, 22, 8, 345],⟨areaIndex (5,7,8),true,(5401/25000)⟩⟩, ⟨.polynomial 62,[24, 368, 369, 1, 347],⟨areaIndex (6,8,9),true,(12817/125000)⟩⟩,
    ⟨.polynomial 50,[27, 366, 24, 8, 346],⟨areaIndex (1,7,8),true,(92923/500000)⟩⟩, ⟨.polynomial 21,[16, 5, 389, 371, 27],⟨areaIndex (2,8,9),true,(165679/1000000)⟩⟩,
    ⟨.polynomial 51,[383, 371, 35, 372, 341],⟨areaIndex (4,5,9),true,(305191/1000000)⟩⟩, ⟨.polynomial 78,[384, 7, 33, 373, 342],⟨areaIndex (4,1,9),true,(326099/1000000)⟩⟩,
    ⟨.polynomial 52,[385, 4, 309, 374, 343],⟨areaIndex (4,6,9),true,(257693/1000000)⟩⟩, ⟨.polynomial 25,[14, 396, 384],⟨areaIndex (2,3,1),true,(355047/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(355047/1000000)⟩, ⟨areaIndex (4,6,9),true,(257693/1000000)⟩, ⟨areaIndex (4,1,9),true,(326099/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(305191/1000000)⟩, ⟨areaIndex (2,8,9),true,(165679/1000000)⟩, ⟨areaIndex (1,7,8),true,(92923/500000)⟩,
    ⟨areaIndex (6,8,9),true,(12817/125000)⟩, ⟨areaIndex (5,7,8),true,(5401/25000)⟩, ⟨areaIndex (5,6,8),true,(54841/200000)⟩,
    ⟨areaIndex (3,8,9),true,(51411/500000)⟩, ⟨areaIndex (1,8,9),true,(57513/500000)⟩, ⟨areaIndex (3,7,8),true,(138827/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 26,[401, 12, 13],⟨areaIndex (2,4,6),true,(203169/500000)⟩⟩, ⟨.polynomial 27,[22, 5, 377],⟨areaIndex (2,4,8),true,(456149/1000000)⟩⟩,
    ⟨.polynomial 75,[21, 28, 9],⟨areaIndex (2,5,8),true,(12429/20000)⟩⟩, ⟨.polynomial 53,[400, 15, 377],⟨areaIndex (2,1,7),true,(158207/500000)⟩⟩,
    ⟨.polynomial 63,[16, 30, 376],⟨areaIndex (2,6,8),true,(433707/1000000)⟩⟩, ⟨.polynomial 54,[363, 43, 38],⟨areaIndex (3,4,1),true,(625363/1000000)⟩⟩,
    ⟨.polynomial 76,[28, 388, 19],⟨areaIndex (3,4,6),true,(221051/500000)⟩⟩, ⟨.polynomial 64,[394, 16, 383],⟨areaIndex (3,4,8),true,(144411/500000)⟩⟩,
    ⟨.polynomial 55,[394, 19, 15],⟨areaIndex (3,5,8),true,(447867/1000000)⟩⟩, ⟨.polynomial 56,[0, 354, 384],⟨areaIndex (3,5,9),true,(197303/500000)⟩⟩,
    ⟨.polynomial 28,[33, 21, 15],⟨areaIndex (3,1,8),true,(439989/1000000)⟩⟩, ⟨.polynomial 28,[34, 367, 22],⟨areaIndex (1,7,8),false,(91319/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(91319/250000)⟩, ⟨areaIndex (3,1,8),true,(439989/1000000)⟩, ⟨areaIndex (3,5,9),true,(197303/500000)⟩,
    ⟨areaIndex (3,5,8),true,(447867/1000000)⟩, ⟨areaIndex (3,4,8),true,(144411/500000)⟩, ⟨areaIndex (3,4,6),true,(221051/500000)⟩,
    ⟨areaIndex (3,4,1),true,(625363/1000000)⟩, ⟨areaIndex (2,6,8),true,(433707/1000000)⟩, ⟨areaIndex (2,1,7),true,(158207/500000)⟩,
    ⟨areaIndex (2,5,8),true,(12429/20000)⟩, ⟨areaIndex (2,4,8),true,(456149/1000000)⟩, ⟨areaIndex (2,4,6),true,(203169/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 77,[1, 357, 22],⟨areaIndex (3,1,9),true,(204377/500000)⟩⟩, ⟨.polynomial 65,[395, 24, 385],⟨areaIndex (3,6,8),true,(324827/1000000)⟩⟩,
    ⟨.polynomial 57,[17, 390, 389],⟨areaIndex (4,5,8),true,(491191/1000000)⟩⟩, ⟨.polynomial 30,[17, 391, 25],⟨areaIndex (4,1,8),true,(4273/8000)⟩⟩,
    ⟨.polynomial 30,[369, 392, 26],⟨areaIndex (4,1,9),false,(105069/200000)⟩⟩, ⟨.polynomial 58,[18, 393, 23],⟨areaIndex (4,6,8),true,(453229/1000000)⟩⟩,
    ⟨.polynomial 31,[38, 394, 387],⟨areaIndex (4,7,8),true,(322287/1000000)⟩⟩, ⟨.polynomial 39,[18, 416, 37],⟨areaIndex (2,4,1),true,(743601/1000000)⟩⟩,
    ⟨.polynomial 66,[417, 15, 34],⟨areaIndex (2,1,8),true,(73927/100000)⟩⟩, ⟨.polynomial 66,[383, 418, 16],⟨areaIndex (1,6,8),false,(200239/500000)⟩⟩,
    ⟨.polynomial 6,[423, 1, 20, 18, 388],⟨areaIndex (2,7,8),true,(215159/1000000)⟩⟩, ⟨.polynomial 7,[23, 15, 426, 17, 379],⟨areaIndex (2,3,4),true,(259443/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(259443/1000000)⟩, ⟨areaIndex (2,7,8),true,(215159/1000000)⟩, ⟨areaIndex (1,6,8),false,(200239/500000)⟩,
    ⟨areaIndex (2,1,8),true,(73927/100000)⟩, ⟨areaIndex (2,4,1),true,(743601/1000000)⟩, ⟨areaIndex (4,7,8),true,(322287/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(453229/1000000)⟩, ⟨areaIndex (4,1,9),false,(105069/200000)⟩, ⟨areaIndex (4,1,8),true,(4273/8000)⟩,
    ⟨areaIndex (4,5,8),true,(491191/1000000)⟩, ⟨areaIndex (3,6,8),true,(324827/1000000)⟩, ⟨areaIndex (3,1,9),true,(204377/500000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 73,[24, 15, 427, 41, 380],⟨areaIndex (2,3,5),true,(144133/500000)⟩⟩, ⟨.polynomial 79,[42, 11, 16, 410, 381],⟨areaIndex (3,5,6),true,(44361/250000)⟩⟩,
    ⟨.polynomial 67,[43, 37, 412, 15, 383],⟨areaIndex (3,1,7),true,(119097/1000000)⟩⟩, ⟨.polynomial 80,[1, 38, 413, 13, 384],⟨areaIndex (3,6,7),true,(18637/200000)⟩⟩,
    ⟨.polynomial 9,[4, 9, 429, 20, 393],⟨areaIndex (3,4,7),true,(1699/10000)⟩⟩, ⟨.polynomial 59,[5, 405, 27, 416, 387],⟨areaIndex (2,4,9),true,(100147/500000)⟩⟩,
    ⟨.polynomial 43,[1, 406, 417, 11, 388],⟨areaIndex (4,7,9),true,(137763/1000000)⟩⟩, ⟨.polynomial 74,[6, 38, 28, 417, 388],⟨areaIndex (2,5,7),true,(102009/500000)⟩⟩,
    ⟨.polynomial 81,[431, 17, 29, 411, 399],⟨areaIndex (5,1,8),true,(217379/1000000)⟩⟩, ⟨.polynomial 71,[13, 418, 430, 27, 401],⟨areaIndex (4,1,6),true,(248513/1000000)⟩⟩,
    ⟨.polynomial 60,[34, 1, 433, 23, 396],⟨areaIndex (3,5,1),true,(107819/500000)⟩⟩, ⟨.polynomial 12,[434, 19, 14, 414, 401],⟨areaIndex (5,1,8),true,(219893/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(219893/1000000)⟩, ⟨areaIndex (3,5,1),true,(107819/500000)⟩, ⟨areaIndex (4,1,6),true,(248513/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(217379/1000000)⟩, ⟨areaIndex (2,5,7),true,(102009/500000)⟩, ⟨areaIndex (4,7,9),true,(137763/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(100147/500000)⟩, ⟨areaIndex (3,4,7),true,(1699/10000)⟩, ⟨areaIndex (3,6,7),true,(18637/200000)⟩,
    ⟨areaIndex (3,1,7),true,(119097/1000000)⟩, ⟨areaIndex (3,5,6),true,(44361/250000)⟩, ⟨areaIndex (2,3,5),true,(144133/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 68,[433, 22, 31, 421, 14],⟨areaIndex (2,3,6),true,(44037/250000)⟩⟩, ⟨.polynomial 68,[434, 23, 32, 422, 384],⟨areaIndex (1,6,8),true,(3378/15625)⟩⟩,
    ⟨.polynomial 46,[31, 410, 10, 20, 393],⟨areaIndex (4,6,7),true,(46149/250000)⟩⟩, ⟨.polynomial 47,[35, 411, 16, 413, 27],⟨areaIndex (2,6,7),true,(135339/1000000)⟩⟩,
    ⟨.polynomial 17,[443, 21, 17, 32, 405],⟨areaIndex (3,7,8),true,(4427/31250)⟩⟩, ⟨.polynomial 19,[20, 416, 45, 5, 405],⟨areaIndex (1,8,9),true,(117353/1000000)⟩⟩,
    ⟨.polynomial 61,[34, 417, 33, 418, 396],⟨areaIndex (3,8,9),true,(104099/1000000)⟩⟩, ⟨.polynomial 48,[28, 5, 25, 7, 396],⟨areaIndex (5,6,8),true,(140347/500000)⟩⟩,
    ⟨.polynomial 69,[29, 49, 25, 8, 397],⟨areaIndex (5,7,8),true,(55277/250000)⟩⟩, ⟨.polynomial 62,[27, 420, 421, 1, 399],⟨areaIndex (6,8,9),true,(25927/250000)⟩⟩,
    ⟨.polynomial 50,[30, 418, 27, 8, 398],⟨areaIndex (1,7,8),true,(94619/500000)⟩⟩, ⟨.polynomial 21,[17, 5, 441, 423, 30],⟨areaIndex (2,8,9),true,(83799/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(83799/500000)⟩, ⟨areaIndex (1,7,8),true,(94619/500000)⟩, ⟨areaIndex (6,8,9),true,(25927/250000)⟩,
    ⟨areaIndex (5,7,8),true,(55277/250000)⟩, ⟨areaIndex (5,6,8),true,(140347/500000)⟩, ⟨areaIndex (3,8,9),true,(104099/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(117353/1000000)⟩, ⟨areaIndex (3,7,8),true,(4427/31250)⟩, ⟨areaIndex (2,6,7),true,(135339/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(46149/250000)⟩, ⟨areaIndex (1,6,8),true,(3378/15625)⟩, ⟨areaIndex (2,3,6),true,(44037/250000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 51,[435, 423, 38, 424, 393],⟨areaIndex (4,5,9),true,(77511/250000)⟩⟩, ⟨.polynomial 78,[436, 7, 36, 425, 394],⟨areaIndex (4,1,9),true,(83631/250000)⟩⟩,
    ⟨.polynomial 52,[437, 4, 361, 426, 395],⟨areaIndex (4,6,9),true,(258439/1000000)⟩⟩, ⟨.polynomial 25,[14, 448, 436],⟨areaIndex (2,3,1),true,(90537/250000)⟩⟩,
    ⟨.polynomial 26,[453, 12, 13],⟨areaIndex (2,4,6),true,(82587/200000)⟩⟩, ⟨.polynomial 27,[23, 5, 429],⟨areaIndex (2,4,8),true,(115223/250000)⟩⟩,
    ⟨.polynomial 75,[22, 31, 9],⟨areaIndex (2,5,8),true,(128057/200000)⟩⟩, ⟨.polynomial 53,[452, 15, 429],⟨areaIndex (2,1,7),true,(321339/1000000)⟩⟩,
    ⟨.polynomial 82,[453, 418, 18],⟨areaIndex (2,6,8),false,(617993/1000000)⟩⟩, ⟨.polynomial 63,[17, 34, 429],⟨areaIndex (2,6,8),true,(221749/500000)⟩⟩,
    ⟨.polynomial 54,[416, 47, 42],⟨areaIndex (3,4,1),true,(641853/1000000)⟩⟩, ⟨.polynomial 76,[30, 31, 20],⟨areaIndex (3,4,6),true,(447681/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(447681/1000000)⟩, ⟨areaIndex (3,4,1),true,(641853/1000000)⟩, ⟨areaIndex (2,6,8),true,(221749/500000)⟩,
    ⟨areaIndex (2,6,8),false,(617993/1000000)⟩, ⟨areaIndex (2,1,7),true,(321339/1000000)⟩, ⟨areaIndex (2,5,8),true,(128057/200000)⟩,
    ⟨areaIndex (2,4,8),true,(115223/250000)⟩, ⟨areaIndex (2,4,6),true,(82587/200000)⟩, ⟨areaIndex (2,3,1),true,(90537/250000)⟩,
    ⟨areaIndex (4,6,9),true,(258439/1000000)⟩, ⟨areaIndex (4,1,9),true,(83631/250000)⟩, ⟨areaIndex (4,5,9),true,(77511/250000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 64,[447, 17, 436],⟨areaIndex (3,4,8),true,(290099/1000000)⟩⟩, ⟨.polynomial 55,[447, 20, 16],⟨areaIndex (3,5,8),true,(113943/250000)⟩⟩,
    ⟨.polynomial 56,[0, 407, 437],⟨areaIndex (3,5,9),true,(402511/1000000)⟩⟩, ⟨.polynomial 28,[36, 22, 16],⟨areaIndex (3,1,8),true,(449999/1000000)⟩⟩,
    ⟨.polynomial 28,[37, 420, 23],⟨areaIndex (1,7,8),false,(179329/500000)⟩⟩, ⟨.polynomial 77,[1, 410, 23],⟨areaIndex (3,1,9),true,(421091/1000000)⟩⟩,
    ⟨.polynomial 65,[38, 25, 438],⟨areaIndex (3,6,8),true,(327849/1000000)⟩⟩, ⟨.polynomial 57,[18, 443, 442],⟨areaIndex (4,5,8),true,(124011/250000)⟩⟩,
    ⟨.polynomial 30,[18, 444, 26],⟨areaIndex (4,1,8),true,(544877/1000000)⟩⟩, ⟨.polynomial 30,[422, 445, 27],⟨areaIndex (4,1,9),false,(261509/500000)⟩⟩,
    ⟨.polynomial 58,[19, 446, 24],⟨areaIndex (4,6,8),true,(455147/1000000)⟩⟩, ⟨.polynomial 31,[40, 447, 440],⟨areaIndex (4,7,8),true,(323763/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(323763/1000000)⟩, ⟨areaIndex (4,6,8),true,(455147/1000000)⟩, ⟨areaIndex (4,1,9),false,(261509/500000)⟩,
    ⟨areaIndex (4,1,8),true,(544877/1000000)⟩, ⟨areaIndex (4,5,8),true,(124011/250000)⟩, ⟨areaIndex (3,6,8),true,(327849/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(421091/1000000)⟩, ⟨areaIndex (1,7,8),false,(179329/500000)⟩, ⟨areaIndex (3,1,8),true,(449999/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(402511/1000000)⟩, ⟨areaIndex (3,5,8),true,(113943/250000)⟩, ⟨areaIndex (3,4,8),true,(290099/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 39,[19, 469, 38],⟨areaIndex (2,4,1),true,(47153/62500)⟩⟩, ⟨.polynomial 66,[470, 15, 35],⟨areaIndex (2,1,8),true,(75269/100000)⟩⟩,
    ⟨.polynomial 66,[436, 471, 16],⟨areaIndex (1,6,8),false,(390687/1000000)⟩⟩, ⟨.polynomial 6,[476, 1, 21, 19, 441],⟨areaIndex (2,7,8),true,(110113/500000)⟩⟩,
    ⟨.polynomial 7,[24, 15, 479, 17, 432],⟨areaIndex (2,3,4),true,(265977/1000000)⟩⟩, ⟨.polynomial 73,[25, 15, 480, 42, 433],⟨areaIndex (2,3,5),true,(298847/1000000)⟩⟩,
    ⟨.polynomial 79,[43, 11, 16, 463, 434],⟨areaIndex (3,5,6),true,(45641/250000)⟩⟩, ⟨.polynomial 67,[44, 38, 465, 15, 436],⟨areaIndex (3,1,7),true,(61507/500000)⟩⟩,
    ⟨.polynomial 80,[1, 39, 466, 13, 437],⟨areaIndex (3,6,7),true,(95751/1000000)⟩⟩, ⟨.polynomial 9,[4, 9, 482, 20, 446],⟨areaIndex (3,4,7),true,(6957/40000)⟩⟩,
    ⟨.polynomial 59,[5, 458, 28, 469, 440],⟨areaIndex (2,4,9),true,(203451/1000000)⟩⟩, ⟨.polynomial 43,[1, 459, 470, 11, 441],⟨areaIndex (4,7,9),true,(139303/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(139303/1000000)⟩, ⟨areaIndex (2,4,9),true,(203451/1000000)⟩, ⟨areaIndex (3,4,7),true,(6957/40000)⟩,
    ⟨areaIndex (3,6,7),true,(95751/1000000)⟩, ⟨areaIndex (3,1,7),true,(61507/500000)⟩, ⟨areaIndex (3,5,6),true,(45641/250000)⟩,
    ⟨areaIndex (2,3,5),true,(298847/1000000)⟩, ⟨areaIndex (2,3,4),true,(265977/1000000)⟩, ⟨areaIndex (2,7,8),true,(110113/500000)⟩,
    ⟨areaIndex (1,6,8),false,(390687/1000000)⟩, ⟨areaIndex (2,1,8),true,(75269/100000)⟩, ⟨areaIndex (2,4,1),true,(47153/62500)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 74,[6, 39, 29, 470, 441],⟨areaIndex (2,5,7),true,(53363/250000)⟩⟩, ⟨.polynomial 81,[484, 17, 30, 464, 452],⟨areaIndex (5,1,8),true,(55211/250000)⟩⟩,
    ⟨.polynomial 71,[13, 471, 483, 27, 454],⟨areaIndex (4,1,6),true,(63369/250000)⟩⟩, ⟨.polynomial 60,[35, 1, 486, 23, 449],⟨areaIndex (3,5,1),true,(55417/250000)⟩⟩,
    ⟨.polynomial 12,[487, 19, 14, 467, 454],⟨areaIndex (5,1,8),true,(112091/500000)⟩⟩, ⟨.polynomial 68,[486, 22, 31, 474, 14],⟨areaIndex (2,3,6),true,(183613/1000000)⟩⟩,
    ⟨.polynomial 68,[487, 23, 32, 475, 437],⟨areaIndex (1,6,8),true,(54961/250000)⟩⟩, ⟨.polynomial 46,[31, 463, 10, 20, 446],⟨areaIndex (4,6,7),true,(188727/1000000)⟩⟩,
    ⟨.polynomial 47,[36, 464, 16, 466, 27],⟨areaIndex (2,6,7),true,(140427/1000000)⟩⟩, ⟨.polynomial 17,[496, 21, 17, 32, 458],⟨areaIndex (3,7,8),true,(72279/500000)⟩⟩,
    ⟨.polynomial 18,[40, 52, 20, 470, 447],⟨areaIndex (2,8,9),true,(169201/1000000)⟩⟩, ⟨.polynomial 19,[21, 470, 0, 6, 459],⟨areaIndex (1,8,9),true,(120419/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(120419/1000000)⟩, ⟨areaIndex (2,8,9),true,(169201/1000000)⟩, ⟨areaIndex (3,7,8),true,(72279/500000)⟩,
    ⟨areaIndex (2,6,7),true,(140427/1000000)⟩, ⟨areaIndex (4,6,7),true,(188727/1000000)⟩, ⟨areaIndex (1,6,8),true,(54961/250000)⟩,
    ⟨areaIndex (2,3,6),true,(183613/1000000)⟩, ⟨areaIndex (5,1,8),true,(112091/500000)⟩, ⟨areaIndex (3,5,1),true,(55417/250000)⟩,
    ⟨areaIndex (4,1,6),true,(63369/250000)⟩, ⟨areaIndex (5,1,8),true,(55211/250000)⟩, ⟨areaIndex (2,5,7),true,(53363/250000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 83,[22, 468, 20, 5, 39],⟨areaIndex (1,7,8),true,(191613/1000000)⟩⟩, ⟨.polynomial 61,[36, 472, 35, 473, 451],⟨areaIndex (3,8,9),true,(105397/1000000)⟩⟩,
    ⟨.polynomial 48,[30, 7, 27, 9, 451],⟨areaIndex (5,6,8),true,(35979/125000)⟩⟩, ⟨.polynomial 69,[31, 2, 27, 10, 452],⟨areaIndex (5,7,8),true,(9143/40000)⟩⟩,
    ⟨.polynomial 62,[29, 475, 476, 1, 454],⟨areaIndex (6,8,9),true,(26247/250000)⟩⟩, ⟨.polynomial 50,[32, 473, 29, 10, 453],⟨areaIndex (1,7,8),true,(48301/250000)⟩⟩,
    ⟨.polynomial 21,[19, 6, 496, 478, 32],⟨areaIndex (2,8,9),true,(34049/200000)⟩⟩, ⟨.polynomial 51,[490, 478, 40, 479, 448],⟨areaIndex (4,5,9),true,(31507/100000)⟩⟩,
    ⟨.polynomial 78,[491, 8, 38, 480, 449],⟨areaIndex (4,1,9),true,(172159/500000)⟩⟩, ⟨.polynomial 52,[492, 4, 416, 481, 450],⟨areaIndex (4,6,9),true,(259253/1000000)⟩⟩,
    ⟨.polynomial 25,[16, 503, 491],⟨areaIndex (2,3,1),true,(369613/1000000)⟩⟩, ⟨.polynomial 26,[508, 14, 15],⟨areaIndex (2,4,6),true,(211077/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(211077/500000)⟩, ⟨areaIndex (2,3,1),true,(369613/1000000)⟩, ⟨areaIndex (4,6,9),true,(259253/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(172159/500000)⟩, ⟨areaIndex (4,5,9),true,(31507/100000)⟩, ⟨areaIndex (2,8,9),true,(34049/200000)⟩,
    ⟨areaIndex (1,7,8),true,(48301/250000)⟩, ⟨areaIndex (6,8,9),true,(26247/250000)⟩, ⟨areaIndex (5,7,8),true,(9143/40000)⟩,
    ⟨areaIndex (5,6,8),true,(35979/125000)⟩, ⟨areaIndex (3,8,9),true,(105397/1000000)⟩, ⟨areaIndex (1,7,8),true,(191613/1000000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 27,[25, 5, 484],⟨areaIndex (2,4,8),true,(58337/125000)⟩⟩, ⟨.polynomial 75,[24, 33, 9],⟨areaIndex (2,5,8),true,(662253/1000000)⟩⟩,
    ⟨.polynomial 53,[507, 17, 484],⟨areaIndex (2,1,7),true,(326427/1000000)⟩⟩, ⟨.polynomial 82,[508, 473, 20],⟨areaIndex (2,6,8),false,(614341/1000000)⟩⟩,
    ⟨.polynomial 63,[19, 36, 484],⟨areaIndex (2,6,8),true,(453653/1000000)⟩⟩, ⟨.polynomial 84,[471, 51, 45],⟨areaIndex (3,4,5),true,(123911/200000)⟩⟩,
    ⟨.polynomial 54,[472, 50, 45],⟨areaIndex (3,4,1),true,(132523/200000)⟩⟩, ⟨.polynomial 64,[502, 17, 491],⟨areaIndex (3,4,8),true,(291397/1000000)⟩⟩,
    ⟨.polynomial 55,[502, 22, 16],⟨areaIndex (3,5,8),true,(466133/1000000)⟩⟩, ⟨.polynomial 55,[503, 474, 23],⟨areaIndex (5,7,8),false,(5484/15625)⟩⟩,
    ⟨.polynomial 56,[1, 463, 493],⟨areaIndex (3,5,9),true,(51609/125000)⟩⟩, ⟨.polynomial 28,[39, 25, 17],⟨areaIndex (3,1,8),true,(57597/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(57597/125000)⟩, ⟨areaIndex (3,5,9),true,(51609/125000)⟩, ⟨areaIndex (5,7,8),false,(5484/15625)⟩,
    ⟨areaIndex (3,5,8),true,(466133/1000000)⟩, ⟨areaIndex (3,4,8),true,(291397/1000000)⟩, ⟨areaIndex (3,4,1),true,(132523/200000)⟩,
    ⟨areaIndex (3,4,5),true,(123911/200000)⟩, ⟨areaIndex (2,6,8),true,(453653/1000000)⟩, ⟨areaIndex (2,6,8),false,(614341/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(326427/1000000)⟩, ⟨areaIndex (2,5,8),true,(662253/1000000)⟩, ⟨areaIndex (2,4,8),true,(58337/125000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 28,[40, 476, 26],⟨areaIndex (1,7,8),false,(351847/1000000)⟩⟩, ⟨.polynomial 77,[1, 466, 25],⟨areaIndex (3,1,9),true,(217467/500000)⟩⟩,
    ⟨.polynomial 65,[41, 28, 494],⟨areaIndex (3,6,8),true,(333309/1000000)⟩⟩, ⟨.polynomial 57,[19, 499, 498],⟨areaIndex (4,5,8),true,(50107/100000)⟩⟩,
    ⟨.polynomial 30,[19, 500, 28],⟨areaIndex (4,1,8),true,(557737/1000000)⟩⟩, ⟨.polynomial 58,[19, 501, 24],⟨areaIndex (4,6,8),true,(457241/1000000)⟩⟩,
    ⟨.polynomial 31,[42, 502, 495],⟨areaIndex (4,7,8),true,(325303/1000000)⟩⟩, ⟨.polynomial 39,[19, 524, 40],⟨areaIndex (2,4,1),true,(76863/100000)⟩⟩,
    ⟨.polynomial 66,[525, 15, 37],⟨areaIndex (2,1,8),true,(766497/1000000)⟩⟩, ⟨.polynomial 66,[491, 526, 16],⟨areaIndex (1,6,8),false,(95133/250000)⟩⟩,
    ⟨.polynomial 6,[531, 1, 21, 19, 496],⟨areaIndex (2,7,8),true,(56451/250000)⟩⟩, ⟨.polynomial 7,[24, 15, 534, 16, 487],⟨areaIndex (2,3,4),true,(54673/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(54673/200000)⟩, ⟨areaIndex (2,7,8),true,(56451/250000)⟩, ⟨areaIndex (1,6,8),false,(95133/250000)⟩,
    ⟨areaIndex (2,1,8),true,(766497/1000000)⟩, ⟨areaIndex (2,4,1),true,(76863/100000)⟩, ⟨areaIndex (4,7,8),true,(325303/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(457241/1000000)⟩, ⟨areaIndex (4,1,8),true,(557737/1000000)⟩, ⟨areaIndex (4,5,8),true,(50107/100000)⟩,
    ⟨areaIndex (3,6,8),true,(333309/1000000)⟩, ⟨areaIndex (3,1,9),true,(217467/500000)⟩, ⟨areaIndex (1,7,8),false,(351847/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 73,[25, 15, 535, 44, 488],⟨areaIndex (2,3,5),true,(311427/1000000)⟩⟩, ⟨.polynomial 79,[45, 10, 16, 518, 489],⟨areaIndex (3,5,6),true,(37853/200000)⟩⟩,
    ⟨.polynomial 67,[46, 40, 520, 14, 491],⟨areaIndex (3,1,7),true,(63629/500000)⟩⟩, ⟨.polynomial 80,[1, 41, 521, 12, 492],⟨areaIndex (3,6,7),true,(99157/1000000)⟩⟩,
    ⟨.polynomial 9,[4, 9, 537, 20, 501],⟨areaIndex (3,4,7),true,(178437/1000000)⟩⟩, ⟨.polynomial 59,[5, 513, 28, 524, 495],⟨areaIndex (2,4,9),true,(207143/1000000)⟩⟩,
    ⟨.polynomial 43,[1, 514, 525, 11, 496],⟨areaIndex (4,7,9),true,(140997/1000000)⟩⟩, ⟨.polynomial 74,[6, 39, 29, 525, 496],⟨areaIndex (2,5,7),true,(225601/1000000)⟩⟩,
    ⟨.polynomial 81,[539, 16, 30, 519, 507],⟨areaIndex (5,1,8),true,(14043/62500)⟩⟩, ⟨.polynomial 85,[27, 41, 527, 17, 498],⟨areaIndex (4,5,7),true,(159901/500000)⟩⟩,
    ⟨.polynomial 86,[8, 42, 528, 43, 499],⟨areaIndex (5,6,7),true,(11899/100000)⟩⟩, ⟨.polynomial 71,[15, 528, 540, 28, 511],⟨areaIndex (4,1,6),true,(259819/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(259819/1000000)⟩, ⟨areaIndex (5,6,7),true,(11899/100000)⟩, ⟨areaIndex (4,5,7),true,(159901/500000)⟩,
    ⟨areaIndex (5,1,8),true,(14043/62500)⟩, ⟨areaIndex (2,5,7),true,(225601/1000000)⟩, ⟨areaIndex (4,7,9),true,(140997/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(207143/1000000)⟩, ⟨areaIndex (3,4,7),true,(178437/1000000)⟩, ⟨areaIndex (3,6,7),true,(99157/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(63629/500000)⟩, ⟨areaIndex (3,5,6),true,(37853/200000)⟩, ⟨areaIndex (2,3,5),true,(311427/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 60,[37, 3, 543, 24, 506],⟨areaIndex (3,5,1),true,(114111/500000)⟩⟩, ⟨.polynomial 12,[544, 20, 16, 524, 511],⟨areaIndex (5,1,8),true,(114551/500000)⟩⟩,
    ⟨.polynomial 68,[543, 23, 33, 531, 16],⟨areaIndex (2,3,6),true,(192329/1000000)⟩⟩, ⟨.polynomial 68,[544, 24, 34, 532, 494],⟨areaIndex (1,6,8),true,(44859/200000)⟩⟩,
    ⟨.polynomial 47,[37, 520, 17, 522, 27],⟨areaIndex (2,6,7),true,(29193/200000)⟩⟩, ⟨.polynomial 87,[7, 521, 22, 6, 31],⟨areaIndex (4,6,7),true,(7801/40000)⟩⟩,
    ⟨.polynomial 17,[553, 23, 19, 34, 515],⟨areaIndex (3,7,8),true,(73859/500000)⟩⟩, ⟨.polynomial 18,[42, 55, 22, 527, 504],⟨areaIndex (2,8,9),true,(173831/1000000)⟩⟩,
    ⟨.polynomial 19,[23, 527, 0, 6, 516],⟨areaIndex (1,8,9),true,(30991/250000)⟩⟩, ⟨.polynomial 83,[24, 525, 22, 5, 41],⟨areaIndex (1,7,8),true,(99237/500000)⟩⟩,
    ⟨.polynomial 88,[38, 1, 34, 530, 507],⟨areaIndex (3,8,9),true,(107687/1000000)⟩⟩, ⟨.polynomial 48,[31, 7, 29, 9, 508],⟨areaIndex (5,6,8),true,(37011/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(37011/125000)⟩, ⟨areaIndex (3,8,9),true,(107687/1000000)⟩, ⟨areaIndex (1,7,8),true,(99237/500000)⟩,
    ⟨areaIndex (1,8,9),true,(30991/250000)⟩, ⟨areaIndex (2,8,9),true,(173831/1000000)⟩, ⟨areaIndex (3,7,8),true,(73859/500000)⟩,
    ⟨areaIndex (4,6,7),true,(7801/40000)⟩, ⟨areaIndex (2,6,7),true,(29193/200000)⟩, ⟨areaIndex (1,6,8),true,(44859/200000)⟩,
    ⟨areaIndex (2,3,6),true,(192329/1000000)⟩, ⟨areaIndex (5,1,8),true,(114551/500000)⟩, ⟨areaIndex (3,5,1),true,(114111/500000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 69,[32, 2, 29, 10, 509],⟨areaIndex (5,7,8),true,(237229/1000000)⟩⟩, ⟨.polynomial 62,[31, 532, 533, 1, 511],⟨areaIndex (6,8,9),true,(2129/20000)⟩⟩,
    ⟨.polynomial 51,[545, 533, 39, 534, 503],⟨areaIndex (4,5,9),true,(160829/500000)⟩⟩, ⟨.polynomial 78,[546, 6, 37, 535, 504],⟨areaIndex (4,1,9),true,(2843/8000)⟩⟩,
    ⟨.polynomial 52,[547, 2, 471, 536, 505],⟨areaIndex (4,6,9),true,(130091/500000)⟩⟩, ⟨.polynomial 25,[14, 558, 546],⟨areaIndex (2,3,1),true,(378329/1000000)⟩⟩,
    ⟨.polynomial 26,[563, 13, 12],⟨areaIndex (2,4,6),true,(43399/100000)⟩⟩, ⟨.polynomial 27,[25, 11, 539],⟨areaIndex (2,4,8),true,(236987/500000)⟩⟩,
    ⟨.polynomial 75,[24, 33, 7],⟨areaIndex (2,5,8),true,(344317/500000)⟩⟩, ⟨.polynomial 53,[562, 16, 539],⟨areaIndex (2,1,7),true,(66393/200000)⟩⟩,
    ⟨.polynomial 82,[563, 528, 18],⟨areaIndex (2,6,8),false,(60989/100000)⟩⟩, ⟨.polynomial 63,[18, 36, 539],⟨areaIndex (2,6,8),true,(464769/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(464769/1000000)⟩, ⟨areaIndex (2,6,8),false,(60989/100000)⟩, ⟨areaIndex (2,1,7),true,(66393/200000)⟩,
    ⟨areaIndex (2,5,8),true,(344317/500000)⟩, ⟨areaIndex (2,4,8),true,(236987/500000)⟩, ⟨areaIndex (2,4,6),true,(43399/100000)⟩,
    ⟨areaIndex (2,3,1),true,(378329/1000000)⟩, ⟨areaIndex (4,6,9),true,(130091/500000)⟩, ⟨areaIndex (4,1,9),true,(2843/8000)⟩,
    ⟨areaIndex (4,5,9),true,(160829/500000)⟩, ⟨areaIndex (6,8,9),true,(2129/20000)⟩, ⟨areaIndex (5,7,8),true,(237229/1000000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 84,[526, 51, 44],⟨areaIndex (3,4,5),true,(317471/500000)⟩⟩, ⟨.polynomial 54,[527, 49, 44],⟨areaIndex (3,4,1),true,(171563/250000)⟩⟩,
    ⟨.polynomial 64,[557, 15, 546],⟨areaIndex (3,4,8),true,(293687/1000000)⟩⟩, ⟨.polynomial 55,[557, 20, 14],⟨areaIndex (3,5,8),true,(477947/1000000)⟩⟩,
    ⟨.polynomial 55,[558, 529, 21],⟨areaIndex (5,7,8),false,(43477/125000)⟩⟩, ⟨.polynomial 56,[1, 518, 548],⟨areaIndex (3,5,9),true,(212343/500000)⟩⟩,
    ⟨.polynomial 28,[39, 23, 20],⟨areaIndex (3,1,8),true,(9469/20000)⟩⟩, ⟨.polynomial 28,[40, 531, 24],⟨areaIndex (1,7,8),false,(344443/1000000)⟩⟩,
    ⟨.polynomial 77,[1, 521, 23],⟨areaIndex (3,1,9),true,(451153/1000000)⟩⟩, ⟨.polynomial 65,[41, 26, 549],⟨areaIndex (3,6,8),true,(2719/8000)⟩⟩,
    ⟨.polynomial 57,[19, 554, 553],⟨areaIndex (4,5,8),true,(253829/500000)⟩⟩, ⟨.polynomial 30,[19, 555, 26],⟨areaIndex (4,1,8),true,(572339/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(572339/1000000)⟩, ⟨areaIndex (4,5,8),true,(253829/500000)⟩, ⟨areaIndex (3,6,8),true,(2719/8000)⟩,
    ⟨areaIndex (3,1,9),true,(451153/1000000)⟩, ⟨areaIndex (1,7,8),false,(344443/1000000)⟩, ⟨areaIndex (3,1,8),true,(9469/20000)⟩,
    ⟨areaIndex (3,5,9),true,(212343/500000)⟩, ⟨areaIndex (5,7,8),false,(43477/125000)⟩, ⟨areaIndex (3,5,8),true,(477947/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(293687/1000000)⟩, ⟨areaIndex (3,4,1),true,(171563/250000)⟩, ⟨areaIndex (3,4,5),true,(317471/500000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 58,[19, 556, 22],⟨areaIndex (4,6,8),true,(28727/62500)⟩⟩, ⟨.polynomial 31,[42, 557, 550],⟨areaIndex (4,7,8),true,(326997/1000000)⟩⟩,
    ⟨.polynomial 39,[19, 579, 38],⟨areaIndex (2,4,1),true,(786809/1000000)⟩⟩, ⟨.polynomial 66,[580, 15, 35],⟨areaIndex (2,1,8),true,(48879/62500)⟩⟩,
    ⟨.polynomial 66,[546, 581, 16],⟨areaIndex (1,6,8),false,(46177/125000)⟩⟩, ⟨.polynomial 6,[586, 1, 21, 19, 551],⟨areaIndex (2,7,8),true,(46463/200000)⟩⟩,
    ⟨.polynomial 7,[24, 15, 589, 16, 542],⟨areaIndex (2,3,4),true,(282413/1000000)⟩⟩, ⟨.polynomial 73,[25, 15, 590, 42, 543],⟨areaIndex (2,3,5),true,(163093/500000)⟩⟩,
    ⟨.polynomial 79,[43, 10, 16, 573, 544],⟨areaIndex (3,5,6),true,(24623/125000)⟩⟩, ⟨.polynomial 67,[44, 38, 575, 14, 546],⟨areaIndex (3,1,7),true,(2064/15625)⟩⟩,
    ⟨.polynomial 80,[1, 39, 576, 12, 547],⟨areaIndex (3,6,7),true,(25787/250000)⟩⟩, ⟨.polynomial 9,[4, 9, 592, 20, 556],⟨areaIndex (3,4,7),true,(184027/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(184027/1000000)⟩, ⟨areaIndex (3,6,7),true,(25787/250000)⟩, ⟨areaIndex (3,1,7),true,(2064/15625)⟩,
    ⟨areaIndex (3,5,6),true,(24623/125000)⟩, ⟨areaIndex (2,3,5),true,(163093/500000)⟩, ⟨areaIndex (2,3,4),true,(282413/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(46463/200000)⟩, ⟨areaIndex (1,6,8),false,(46177/125000)⟩, ⟨areaIndex (2,1,8),true,(48879/62500)⟩,
    ⟨areaIndex (2,4,1),true,(786809/1000000)⟩, ⟨areaIndex (4,7,8),true,(326997/1000000)⟩, ⟨areaIndex (4,6,8),true,(28727/62500)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 59,[5, 568, 28, 579, 550],⟨areaIndex (2,4,9),true,(211713/1000000)⟩⟩, ⟨.polynomial 43,[1, 569, 580, 11, 551],⟨areaIndex (4,7,9),true,(35759/250000)⟩⟩,
    ⟨.polynomial 74,[6, 37, 29, 580, 551],⟨areaIndex (2,5,7),true,(120149/500000)⟩⟩, ⟨.polynomial 81,[594, 16, 30, 574, 562],⟨areaIndex (5,1,8),true,(57369/250000)⟩⟩,
    ⟨.polynomial 85,[27, 39, 582, 17, 553],⟨areaIndex (4,5,7),true,(67231/200000)⟩⟩, ⟨.polynomial 86,[8, 40, 583, 41, 554],⟨areaIndex (5,6,7),true,(126189/1000000)⟩⟩,
    ⟨.polynomial 71,[15, 583, 595, 28, 566],⟨areaIndex (4,1,6),true,(267411/1000000)⟩⟩, ⟨.polynomial 60,[37, 3, 598, 24, 561],⟨areaIndex (3,5,1),true,(236101/1000000)⟩⟩,
    ⟨.polynomial 12,[599, 20, 16, 579, 566],⟨areaIndex (5,1,8),true,(234677/1000000)⟩⟩, ⟨.polynomial 68,[598, 23, 33, 586, 16],⟨areaIndex (2,3,6),true,(25321/125000)⟩⟩,
    ⟨.polynomial 68,[599, 24, 34, 587, 549],⟨areaIndex (1,6,8),true,(114667/500000)⟩⟩, ⟨.polynomial 47,[37, 575, 17, 577, 27],⟨areaIndex (2,6,7),true,(38089/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(38089/250000)⟩, ⟨areaIndex (1,6,8),true,(114667/500000)⟩, ⟨areaIndex (2,3,6),true,(25321/125000)⟩,
    ⟨areaIndex (5,1,8),true,(234677/1000000)⟩, ⟨areaIndex (3,5,1),true,(236101/1000000)⟩, ⟨areaIndex (4,1,6),true,(267411/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(126189/1000000)⟩, ⟨areaIndex (4,5,7),true,(67231/200000)⟩, ⟨areaIndex (5,1,8),true,(57369/250000)⟩,
    ⟨areaIndex (2,5,7),true,(120149/500000)⟩, ⟨areaIndex (4,7,9),true,(35759/250000)⟩, ⟨areaIndex (2,4,9),true,(211713/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 87,[7, 576, 22, 6, 31],⟨areaIndex (4,6,7),true,(208517/1000000)⟩⟩, ⟨.polynomial 17,[608, 23, 19, 34, 570],⟨areaIndex (3,7,8),true,(9481/62500)⟩⟩,
    ⟨.polynomial 18,[42, 53, 22, 582, 559],⟨areaIndex (2,8,9),true,(44823/250000)⟩⟩, ⟨.polynomial 19,[23, 582, 0, 6, 571],⟨areaIndex (1,8,9),true,(12809/100000)⟩⟩,
    ⟨.polynomial 83,[24, 580, 22, 5, 41],⟨areaIndex (1,7,8),true,(20661/100000)⟩⟩, ⟨.polynomial 88,[38, 1, 34, 585, 562],⟨areaIndex (3,8,9),true,(55667/500000)⟩⟩,
    ⟨.polynomial 48,[31, 7, 29, 9, 563],⟨areaIndex (5,6,8),true,(38229/125000)⟩⟩, ⟨.polynomial 69,[32, 2, 29, 10, 564],⟨areaIndex (5,7,8),true,(247659/1000000)⟩⟩,
    ⟨.polynomial 51,[599, 587, 38, 588, 557],⟨areaIndex (4,5,9),true,(32917/100000)⟩⟩, ⟨.polynomial 78,[600, 5, 36, 589, 558],⟨areaIndex (4,1,9),true,(368311/1000000)⟩⟩,
    ⟨.polynomial 25,[12, 611, 599],⟨areaIndex (2,3,1),true,(48571/125000)⟩⟩, ⟨.polynomial 26,[616, 11, 10],⟨areaIndex (2,4,6),true,(453873/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(453873/1000000)⟩, ⟨areaIndex (2,3,1),true,(48571/125000)⟩, ⟨areaIndex (4,1,9),true,(368311/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(32917/100000)⟩, ⟨areaIndex (5,7,8),true,(247659/1000000)⟩, ⟨areaIndex (5,6,8),true,(38229/125000)⟩,
    ⟨areaIndex (3,8,9),true,(55667/500000)⟩, ⟨areaIndex (1,7,8),true,(20661/100000)⟩, ⟨areaIndex (1,8,9),true,(12809/100000)⟩,
    ⟨areaIndex (2,8,9),true,(44823/250000)⟩, ⟨areaIndex (3,7,8),true,(9481/62500)⟩, ⟨areaIndex (4,6,7),true,(208517/1000000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 27,[23, 9, 592],⟨areaIndex (2,4,8),true,(96801/200000)⟩⟩, ⟨.polynomial 75,[22, 31, 5],⟨areaIndex (2,5,8),true,(45017/62500)⟩⟩,
    ⟨.polynomial 53,[615, 14, 592],⟨areaIndex (2,1,7),true,(84589/250000)⟩⟩, ⟨.polynomial 82,[616, 581, 16],⟨areaIndex (2,6,8),false,(604851/1000000)⟩⟩,
    ⟨.polynomial 63,[16, 34, 592],⟨areaIndex (2,6,8),true,(477671/1000000)⟩⟩, ⟨.polynomial 84,[579, 49, 42],⟨areaIndex (3,4,5),true,(20417/31250)⟩⟩,
    ⟨.polynomial 54,[580, 47, 42],⟨areaIndex (3,4,1),true,(89191/125000)⟩⟩, ⟨.polynomial 64,[610, 13, 599],⟨areaIndex (3,4,8),true,(148667/500000)⟩⟩,
    ⟨.polynomial 55,[610, 18, 12],⟨areaIndex (3,5,8),true,(98471/200000)⟩⟩, ⟨.polynomial 55,[611, 582, 19],⟨areaIndex (5,7,8),false,(171919/500000)⟩⟩,
    ⟨.polynomial 56,[1, 571, 601],⟨areaIndex (3,5,9),true,(219547/500000)⟩⟩, ⟨.polynomial 28,[37, 21, 18],⟨areaIndex (3,1,8),true,(245201/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(245201/500000)⟩, ⟨areaIndex (3,5,9),true,(219547/500000)⟩, ⟨areaIndex (5,7,8),false,(171919/500000)⟩,
    ⟨areaIndex (3,5,8),true,(98471/200000)⟩, ⟨areaIndex (3,4,8),true,(148667/500000)⟩, ⟨areaIndex (3,4,1),true,(89191/125000)⟩,
    ⟨areaIndex (3,4,5),true,(20417/31250)⟩, ⟨areaIndex (2,6,8),true,(477671/1000000)⟩, ⟨areaIndex (2,6,8),false,(604851/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(84589/250000)⟩, ⟨areaIndex (2,5,8),true,(45017/62500)⟩, ⟨areaIndex (2,4,8),true,(96801/200000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 77,[536, 573, 20],⟨areaIndex (3,1,8),false,(618737/1000000)⟩⟩, ⟨.polynomial 77,[1, 574, 21],⟨areaIndex (3,1,9),true,(472231/1000000)⟩⟩,
    ⟨.polynomial 65,[39, 24, 602],⟨areaIndex (3,6,8),true,(86961/250000)⟩⟩, ⟨.polynomial 57,[18, 607, 606],⟨areaIndex (4,5,8),true,(51517/100000)⟩⟩,
    ⟨.polynomial 30,[18, 608, 24],⟨areaIndex (4,1,8),true,(589401/1000000)⟩⟩, ⟨.polynomial 31,[39, 609, 602],⟨areaIndex (4,7,8),true,(82259/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[593, 5, 585, 584, 583, 582],⟨areaIndex (3,1,9),false,(30019/50000)⟩⟩, ⟨.polynomial 39,[19, 632, 36],⟨areaIndex (2,4,1),true,(203571/250000)⟩⟩,
    ⟨.polynomial 66,[633, 15, 33],⟨areaIndex (2,1,8),true,(160001/200000)⟩⟩, ⟨.polynomial 66,[599, 634, 16],⟨areaIndex (1,6,8),false,(178257/500000)⟩⟩,
    ⟨.polynomial 6,[639, 1, 21, 19, 604],⟨areaIndex (2,7,8),true,(48097/200000)⟩⟩, ⟨.polynomial 7,[24, 15, 642, 16, 10],⟨areaIndex (2,3,4),true,(293973/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(293973/1000000)⟩, ⟨areaIndex (2,7,8),true,(48097/200000)⟩, ⟨areaIndex (1,6,8),false,(178257/500000)⟩,
    ⟨areaIndex (2,1,8),true,(160001/200000)⟩, ⟨areaIndex (2,4,1),true,(203571/250000)⟩, ⟨areaIndex (3,1,9),false,(30019/50000)⟩,
    ⟨areaIndex (4,7,8),true,(82259/250000)⟩, ⟨areaIndex (4,1,8),true,(589401/1000000)⟩, ⟨areaIndex (4,5,8),true,(51517/100000)⟩,
    ⟨areaIndex (3,6,8),true,(86961/250000)⟩, ⟨areaIndex (3,1,9),true,(472231/1000000)⟩, ⟨areaIndex (3,1,8),false,(618737/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 73,[25, 15, 643, 40, 11],⟨areaIndex (2,3,5),true,(344687/1000000)⟩⟩, ⟨.polynomial 79,[41, 10, 16, 626, 12],⟨areaIndex (3,5,6),true,(12921/62500)⟩⟩,
    ⟨.polynomial 67,[42, 36, 628, 14, 599],⟨areaIndex (3,1,7),true,(34587/250000)⟩⟩, ⟨.polynomial 80,[1, 37, 629, 12, 600],⟨areaIndex (3,6,7),true,(27063/250000)⟩⟩,
    ⟨.polynomial 9,[4, 10, 645, 20, 609],⟨areaIndex (3,4,7),true,(47821/250000)⟩⟩, ⟨.polynomial 59,[5, 621, 28, 632, 603],⟨areaIndex (2,4,9),true,(54439/250000)⟩⟩,
    ⟨.polynomial 43,[1, 622, 633, 12, 604],⟨areaIndex (4,7,9),true,(72819/500000)⟩⟩, ⟨.polynomial 89,[6, 46, 646, 22, 611],⟨areaIndex (3,5,1),true,(243509/1000000)⟩⟩,
    ⟨.polynomial 74,[7, 36, 30, 634, 605],⟨areaIndex (2,5,7),true,(258863/1000000)⟩⟩, ⟨.polynomial 81,[648, 17, 31, 628, 616],⟨areaIndex (5,1,8),true,(235097/1000000)⟩⟩,
    ⟨.polynomial 85,[28, 38, 636, 18, 607],⟨areaIndex (4,5,7),true,(178169/500000)⟩⟩, ⟨.polynomial 86,[9, 39, 637, 40, 608],⟨areaIndex (5,6,7),true,(135323/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(135323/1000000)⟩, ⟨areaIndex (4,5,7),true,(178169/500000)⟩, ⟨areaIndex (5,1,8),true,(235097/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(258863/1000000)⟩, ⟨areaIndex (3,5,1),true,(243509/1000000)⟩, ⟨areaIndex (4,7,9),true,(72819/500000)⟩,
    ⟨areaIndex (2,4,9),true,(54439/250000)⟩, ⟨areaIndex (3,4,7),true,(47821/250000)⟩, ⟨areaIndex (3,6,7),true,(27063/250000)⟩,
    ⟨areaIndex (3,1,7),true,(34587/250000)⟩, ⟨areaIndex (3,5,6),true,(12921/62500)⟩, ⟨areaIndex (2,3,5),true,(344687/1000000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 71,[16, 637, 649, 29, 620],⟨areaIndex (4,1,6),true,(5547/20000)⟩⟩, ⟨.polynomial 90,[652, 638, 650, 5, 621],⟨areaIndex (5,1,6),true,(94853/1000000)⟩⟩,
    ⟨.polynomial 60,[39, 4, 653, 26, 616],⟨areaIndex (3,5,1),true,(61523/250000)⟩⟩, ⟨.polynomial 12,[654, 22, 18, 634, 621],⟨areaIndex (5,1,8),true,(241169/1000000)⟩⟩,
    ⟨.polynomial 68,[653, 25, 35, 641, 18],⟨areaIndex (2,3,6),true,(215343/1000000)⟩⟩, ⟨.polynomial 68,[654, 26, 36, 642, 604],⟨areaIndex (1,6,8),true,(235283/1000000)⟩⟩,
    ⟨.polynomial 91,[9, 630, 19, 6, 32],⟨areaIndex (2,6,7),true,(164663/1000000)⟩⟩, ⟨.polynomial 87,[8, 631, 25, 7, 33],⟨areaIndex (4,6,7),true,(112939/500000)⟩⟩,
    ⟨.polynomial 92,[663, 48, 21, 35, 624],⟨areaIndex (3,7,8),true,(789/5000)⟩⟩, ⟨.polynomial 72,[44, 5, 24, 29, 625],⟨areaIndex (4,1,8),true,(295027/500000)⟩⟩,
    ⟨.polynomial 18,[45, 54, 25, 638, 615],⟨areaIndex (2,8,9),true,(37197/200000)⟩⟩, ⟨.polynomial 19,[26, 638, 0, 7, 627],⟨areaIndex (1,8,9),true,(133051/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(133051/1000000)⟩, ⟨areaIndex (2,8,9),true,(37197/200000)⟩, ⟨areaIndex (4,1,8),true,(295027/500000)⟩,
    ⟨areaIndex (3,7,8),true,(789/5000)⟩, ⟨areaIndex (4,6,7),true,(112939/500000)⟩, ⟨areaIndex (2,6,7),true,(164663/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(235283/1000000)⟩, ⟨areaIndex (2,3,6),true,(215343/1000000)⟩, ⟨areaIndex (5,1,8),true,(241169/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(61523/250000)⟩, ⟨areaIndex (5,1,6),true,(94853/1000000)⟩, ⟨areaIndex (4,1,6),true,(5547/20000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 83,[27, 636, 25, 6, 44],⟨areaIndex (1,7,8),true,(216553/1000000)⟩⟩, ⟨.polynomial 88,[41, 1, 37, 641, 618],⟨areaIndex (3,8,9),true,(29033/250000)⟩⟩,
    ⟨.polynomial 93,[41, 8, 35, 10, 37],⟨areaIndex (5,6,8),true,(64561/200000)⟩⟩, ⟨.polynomial 69,[35, 2, 33, 11, 620],⟨areaIndex (5,7,8),true,(10413/40000)⟩⟩,
    ⟨.polynomial 51,[655, 643, 41, 644, 613],⟨areaIndex (4,5,9),true,(338331/1000000)⟩⟩, ⟨.polynomial 78,[656, 5, 39, 645, 614],⟨areaIndex (4,1,9),true,(96217/250000)⟩⟩,
    ⟨.polynomial 25,[13, 667, 655],⟨areaIndex (2,3,1),true,(401343/1000000)⟩⟩, ⟨.polynomial 26,[672, 12, 11],⟨areaIndex (2,4,6),true,(483541/1000000)⟩⟩,
    ⟨.polynomial 27,[26, 9, 648],⟨areaIndex (2,4,8),true,(496741/1000000)⟩⟩, ⟨.polynomial 94,[671, 670, 19],⟨areaIndex (2,5,1),true,(280853/1000000)⟩⟩,
    ⟨.polynomial 75,[25, 35, 6],⟨areaIndex (2,5,8),true,(759673/1000000)⟩⟩, ⟨.polynomial 53,[672, 16, 649],⟨areaIndex (2,1,7),true,(350663/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(350663/1000000)⟩, ⟨areaIndex (2,5,8),true,(759673/1000000)⟩, ⟨areaIndex (2,5,1),true,(280853/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(496741/1000000)⟩, ⟨areaIndex (2,4,6),true,(483541/1000000)⟩, ⟨areaIndex (2,3,1),true,(401343/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(96217/250000)⟩, ⟨areaIndex (4,5,9),true,(338331/1000000)⟩, ⟨areaIndex (5,7,8),true,(10413/40000)⟩,
    ⟨areaIndex (5,6,8),true,(64561/200000)⟩, ⟨areaIndex (3,8,9),true,(29033/250000)⟩, ⟨areaIndex (1,7,8),true,(216553/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 82,[673, 638, 18],⟨areaIndex (2,6,8),false,(299451/500000)⟩⟩, ⟨.polynomial 63,[18, 38, 649],⟨areaIndex (2,6,8),true,(124537/250000)⟩⟩,
    ⟨.polynomial 84,[636, 53, 46],⟨areaIndex (3,4,5),true,(10551/15625)⟩⟩, ⟨.polynomial 54,[637, 51, 17],⟨areaIndex (3,4,1),true,(149639/200000)⟩⟩,
    ⟨.polynomial 64,[667, 14, 656],⟨areaIndex (3,4,8),true,(75533/250000)⟩⟩, ⟨.polynomial 55,[667, 20, 13],⟨areaIndex (3,5,8),true,(4089/8000)⟩⟩,
    ⟨.polynomial 55,[668, 639, 21],⟨areaIndex (5,7,8),false,(168867/500000)⟩⟩, ⟨.polynomial 28,[40, 22, 18],⟨areaIndex (3,1,8),true,(512701/1000000)⟩⟩,
    ⟨.polynomial 77,[49, 629, 20],⟨areaIndex (3,1,8),false,(61359/100000)⟩⟩, ⟨.polynomial 65,[41, 24, 657],⟨areaIndex (3,6,8),true,(89763/250000)⟩⟩,
    ⟨.polynomial 57,[17, 662, 661],⟨areaIndex (4,5,8),true,(524331/1000000)⟩⟩, ⟨.polynomial 30,[17, 663, 23],⟨areaIndex (4,1,8),true,(610919/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(610919/1000000)⟩, ⟨areaIndex (4,5,8),true,(524331/1000000)⟩, ⟨areaIndex (3,6,8),true,(89763/250000)⟩,
    ⟨areaIndex (3,1,8),false,(61359/100000)⟩, ⟨areaIndex (3,1,8),true,(512701/1000000)⟩, ⟨areaIndex (5,7,8),false,(168867/500000)⟩,
    ⟨areaIndex (3,5,8),true,(4089/8000)⟩, ⟨areaIndex (3,4,8),true,(75533/250000)⟩, ⟨areaIndex (3,4,1),true,(149639/200000)⟩,
    ⟨areaIndex (3,4,5),true,(10551/15625)⟩, ⟨areaIndex (2,6,8),true,(124537/250000)⟩, ⟨areaIndex (2,6,8),false,(299451/500000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 31,[41, 664, 657],⟨areaIndex (4,7,8),true,(165819/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[648, 4, 640, 639, 638, 637],⟨areaIndex (3,1,9),false,(598977/1000000)⟩⟩,
    ⟨.polynomial 39,[18, 687, 37],⟨areaIndex (2,4,1),true,(853891/1000000)⟩⟩, ⟨.polynomial 66,[688, 13, 33],⟨areaIndex (2,1,8),true,(826431/1000000)⟩⟩,
    ⟨.polynomial 66,[654, 689, 14],⟨areaIndex (1,6,8),false,(336037/1000000)⟩⟩, ⟨.polynomial 6,[694, 1, 20, 17, 659],⟨areaIndex (2,7,8),true,(253491/1000000)⟩⟩,
    ⟨.polynomial 73,[23, 12, 697, 39, 9],⟨areaIndex (2,3,5),true,(371621/1000000)⟩⟩, ⟨.polynomial 79,[40, 9, 13, 680, 10],⟨areaIndex (3,5,6),true,(110737/500000)⟩⟩,
    ⟨.polynomial 67,[41, 35, 682, 12, 653],⟨areaIndex (3,1,7),true,(147/1000)⟩⟩, ⟨.polynomial 80,[1, 36, 683, 11, 654],⟨areaIndex (3,6,7),true,(116119/1000000)⟩⟩,
    ⟨.polynomial 74,[3, 30, 23, 684, 655],⟨areaIndex (2,5,7),true,(284421/1000000)⟩⟩, ⟨.polynomial 81,[25, 12, 24, 678, 666],⟨areaIndex (5,1,8),true,(243121/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(243121/1000000)⟩, ⟨areaIndex (2,5,7),true,(284421/1000000)⟩, ⟨areaIndex (3,6,7),true,(116119/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(147/1000)⟩, ⟨areaIndex (3,5,6),true,(110737/500000)⟩, ⟨areaIndex (2,3,5),true,(371621/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(253491/1000000)⟩, ⟨areaIndex (1,6,8),false,(336037/1000000)⟩, ⟨areaIndex (2,1,8),true,(826431/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(853891/1000000)⟩, ⟨areaIndex (3,1,9),false,(598977/1000000)⟩, ⟨areaIndex (4,7,8),true,(165819/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 85,[21, 32, 686, 13, 657],⟨areaIndex (4,5,7),true,(381543/1000000)⟩⟩, ⟨.polynomial 86,[5, 33, 687, 34, 658],⟨areaIndex (5,6,7),true,(148973/1000000)⟩⟩,
    ⟨.polynomial 71,[11, 687, 699, 22, 670],⟨areaIndex (4,1,6),true,(290833/1000000)⟩⟩, ⟨.polynomial 60,[32, 3, 29, 19, 665],⟨areaIndex (3,5,1),true,(260539/1000000)⟩⟩,
    ⟨.polynomial 12,[30, 16, 12, 683, 670],⟨areaIndex (5,1,8),true,(50171/200000)⟩⟩, ⟨.polynomial 68,[702, 19, 27, 690, 12],⟨areaIndex (2,3,6),true,(118617/500000)⟩⟩,
    ⟨.polynomial 68,[703, 20, 28, 691, 653],⟨areaIndex (1,6,8),true,(244313/1000000)⟩⟩, ⟨.polynomial 91,[8, 679, 13, 5, 24],⟨areaIndex (2,6,7),true,(190133/1000000)⟩⟩,
    ⟨.polynomial 87,[7, 680, 19, 6, 25],⟨areaIndex (4,6,7),true,(251347/1000000)⟩⟩, ⟨.polynomial 16,[712, 21, 17, 28, 24],⟨areaIndex (2,4,8),true,(49953/100000)⟩⟩,
    ⟨.polynomial 92,[713, 42, 16, 28, 674],⟨areaIndex (3,7,8),true,(171567/1000000)⟩⟩, ⟨.polynomial 72,[1, 6, 19, 24, 675],⟨areaIndex (4,1,8),true,(124653/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(124653/200000)⟩, ⟨areaIndex (3,7,8),true,(171567/1000000)⟩, ⟨areaIndex (2,4,8),true,(49953/100000)⟩,
    ⟨areaIndex (4,6,7),true,(251347/1000000)⟩, ⟨areaIndex (2,6,7),true,(190133/1000000)⟩, ⟨areaIndex (1,6,8),true,(244313/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(118617/500000)⟩, ⟨areaIndex (5,1,8),true,(50171/200000)⟩, ⟨areaIndex (3,5,1),true,(260539/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(290833/1000000)⟩, ⟨areaIndex (5,6,7),true,(148973/1000000)⟩, ⟨areaIndex (4,5,7),true,(381543/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 18,[2, 48, 20, 688, 665],⟨areaIndex (2,8,9),true,(195427/1000000)⟩⟩, ⟨.polynomial 19,[21, 688, 0, 8, 677],⟨areaIndex (1,8,9),true,(70223/500000)⟩⟩,
    ⟨.polynomial 83,[22, 686, 20, 7, 37],⟨areaIndex (1,7,8),true,(231739/1000000)⟩⟩, ⟨.polynomial 88,[34, 1, 31, 691, 668],⟨areaIndex (3,8,9),true,(122877/1000000)⟩⟩,
    ⟨.polynomial 95,[30, 2, 0, 9, 31],⟨areaIndex (6,8,9),true,(13111/100000)⟩⟩, ⟨.polynomial 25,[11, 714, 702],⟨areaIndex (2,3,1),true,(211617/500000)⟩⟩,
    ⟨.polynomial 26,[719, 10, 9],⟨areaIndex (2,4,6),true,(6681/12500)⟩⟩, ⟨.polynomial 53,[716, 11, 693],⟨areaIndex (2,1,7),true,(376133/1000000)⟩⟩,
    ⟨.polynomial 82,[717, 682, 13],⟨areaIndex (2,6,8),false,(36867/62500)⟩⟩, ⟨.polynomial 63,[0, 27, 693],⟨areaIndex (2,6,7),false,(243381/1000000)⟩⟩,
    ⟨.polynomial 63,[14, 1, 694],⟨areaIndex (2,7,8),false,(306739/1000000)⟩⟩, ⟨.polynomial 63,[15, 29, 695],⟨areaIndex (2,6,8),true,(33539/62500)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(33539/62500)⟩, ⟨areaIndex (2,7,8),false,(306739/1000000)⟩, ⟨areaIndex (2,6,7),false,(243381/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(36867/62500)⟩, ⟨areaIndex (2,1,7),true,(376133/1000000)⟩, ⟨areaIndex (2,4,6),true,(6681/12500)⟩,
    ⟨areaIndex (2,3,1),true,(211617/500000)⟩, ⟨areaIndex (6,8,9),true,(13111/100000)⟩, ⟨areaIndex (3,8,9),true,(122877/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(231739/1000000)⟩, ⟨areaIndex (1,8,9),true,(70223/500000)⟩, ⟨areaIndex (2,8,9),true,(195427/1000000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 54,[682, 40, 12],⟨areaIndex (3,4,1),true,(160741/200000)⟩⟩, ⟨.polynomial 64,[712, 9, 701],⟨areaIndex (3,4,8),true,(308877/1000000)⟩⟩,
    ⟨.polynomial 28,[29, 15, 11],⟨areaIndex (3,1,8),true,(275153/500000)⟩⟩, ⟨.polynomial 77,[37, 672, 13],⟨areaIndex (3,1,8),false,(75599/125000)⟩⟩,
    ⟨.polynomial 77,[1, 673, 14],⟨areaIndex (3,1,9),true,(544491/1000000)⟩⟩, ⟨.polynomial 65,[31, 18, 701],⟨areaIndex (3,6,8),true,(190343/500000)⟩⟩,
    ⟨.polynomial 96,[0, 675, 13],⟨areaIndex (3,6,9),true,(73107/200000)⟩⟩, ⟨.polynomial 37,[2, 17],⟨areaIndex (4,1,9),true,(205481/500000)⟩⟩,
    ⟨.polynomial 38,[1, 15],⟨areaIndex (4,6,9),true,(297987/1000000)⟩⟩, ⟨.polynomial 39,[14, 730, 30],⟨areaIndex (2,4,1),true,(918313/1000000)⟩⟩,
    ⟨.polynomial 39,[700, 15, 731],⟨areaIndex (4,1,6),false,(90719/250000)⟩⟩, ⟨.polynomial 97,[701, 736, 15],⟨areaIndex (4,1,7),false,(521223/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (4,1,7),false,(521223/1000000)⟩, ⟨areaIndex (4,1,6),false,(90719/250000)⟩, ⟨areaIndex (2,4,1),true,(918313/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(297987/1000000)⟩, ⟨areaIndex (4,1,9),true,(205481/500000)⟩, ⟨areaIndex (3,6,9),true,(73107/200000)⟩,
    ⟨areaIndex (3,6,8),true,(190343/500000)⟩, ⟨areaIndex (3,1,9),true,(544491/1000000)⟩, ⟨areaIndex (3,1,8),false,(75599/125000)⟩,
    ⟨areaIndex (3,1,8),true,(275153/500000)⟩, ⟨areaIndex (3,4,8),true,(308877/1000000)⟩, ⟨areaIndex (3,4,1),true,(160741/200000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 66,[733, 12, 29],⟨areaIndex (2,1,8),true,(873937/1000000)⟩⟩, ⟨.polynomial 66,[699, 734, 13],⟨areaIndex (1,6,8),false,(297561/1000000)⟩⟩,
    ⟨.polynomial 4,[6, 714, 24],⟨areaIndex (4,1,8),true,(80551/125000)⟩⟩, ⟨.polynomial 42,[6, 715, 22],⟨areaIndex (4,6,8),true,(522097/1000000)⟩⟩,
    ⟨.polynomial 6,[706, 17, 741, 3, 20],⟨areaIndex (2,4,8),false,(591559/1000000)⟩⟩, ⟨.polynomial 7,[23, 15, 744, 16, 13],⟨areaIndex (2,3,4),true,(339739/1000000)⟩⟩,
    ⟨.polynomial 67,[38, 31, 728, 15, 699],⟨areaIndex (3,1,7),true,(16291/100000)⟩⟩, ⟨.polynomial 8,[1, 4, 9, 17, 2],⟨areaIndex (3,4,1),true,(849579/1000000)⟩⟩,
    ⟨.polynomial 71,[10, 729, 741, 0, 9],⟨areaIndex (2,3,1),true,(90617/200000)⟩⟩, ⟨.polynomial 71,[11, 730, 742, 1, 713],⟨areaIndex (4,1,6),true,(80233/250000)⟩⟩,
    ⟨.polynomial 98,[743, 3, 26, 731, 714],⟨areaIndex (1,6,7),true,(48927/500000)⟩⟩, ⟨.polynomial 99,[2, 32, 10, 4, 19],⟨areaIndex (2,1,7),true,(409017/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(409017/1000000)⟩, ⟨areaIndex (1,6,7),true,(48927/500000)⟩, ⟨areaIndex (4,1,6),true,(80233/250000)⟩,
    ⟨areaIndex (2,3,1),true,(90617/200000)⟩, ⟨areaIndex (3,4,1),true,(849579/1000000)⟩, ⟨areaIndex (3,1,7),true,(16291/100000)⟩,
    ⟨areaIndex (2,3,4),true,(339739/1000000)⟩, ⟨areaIndex (2,4,8),false,(591559/1000000)⟩, ⟨areaIndex (4,6,8),true,(522097/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(80551/125000)⟩, ⟨areaIndex (1,6,8),false,(297561/1000000)⟩, ⟨areaIndex (2,1,8),true,(873937/1000000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 100,[14, 33, 0, 9, 12],⟨areaIndex (2,1,8),true,(913971/1000000)⟩⟩, ⟨.polynomial 100,[711, 13, 15, 34, 10],⟨areaIndex (2,1,7),false,(83941/200000)⟩⟩,
    ⟨.polynomial 101,[747, 35, 1, 3, 0],⟨areaIndex (1,6,8),true,(264441/1000000)⟩⟩, ⟨.polynomial 101,[1, 13, 748, 36, 2],⟨areaIndex (1,6,7),false,(113063/1000000)⟩⟩,
    ⟨.polynomial 102,[737, 37, 9, 1, 24],⟨areaIndex (1,6,7),true,(53433/500000)⟩⟩, ⟨.polynomial 102,[25, 1, 738, 38, 10],⟨areaIndex (1,6,8),false,(287447/1000000)⟩⟩,
    ⟨.polynomial 103,[8, 39, 15, 1, 18],⟨areaIndex (1,6,8),true,(27481/100000)⟩⟩, ⟨.polynomial 103,[19, 1, 16, 2, 40],⟨areaIndex (4,1,6),false,(349353/1000000)⟩⟩,
    ⟨.polynomial 104,[34, 0, 37, 3, 753],⟨areaIndex (4,6,7),false,(37511/125000)⟩⟩, ⟨.polynomial 105,[38, 2, 754, 17, 36],⟨areaIndex (4,1,6),true,(165659/500000)⟩⟩,
    ⟨.polynomial 106,[0, 730, 18, 5, 4],⟨areaIndex (4,6,7),true,(301297/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(301297/1000000)⟩, ⟨areaIndex (4,1,6),true,(165659/500000)⟩, ⟨areaIndex (4,6,7),false,(37511/125000)⟩,
    ⟨areaIndex (4,1,6),false,(349353/1000000)⟩, ⟨areaIndex (1,6,8),true,(27481/100000)⟩, ⟨areaIndex (1,6,8),false,(287447/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(53433/500000)⟩, ⟨areaIndex (1,6,7),false,(113063/1000000)⟩, ⟨areaIndex (1,6,8),true,(264441/1000000)⟩,
    ⟨areaIndex (2,1,7),false,(83941/200000)⟩, ⟨areaIndex (2,1,8),true,(913971/1000000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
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
  have hb33 := replay_sound hs hx hrel hb32 areaSteps33_checked
  have hb34 := replay_sound hs hx hrel hb33 areaSteps34_checked
  have hb35 := replay_sound hs hx hrel hb34 areaSteps35_checked
  have hb36 := replay_sound hs hx hrel hb35 areaSteps36_checked
  have hb37 := replay_sound hs hx hrel hb36 areaSteps37_checked
  have hb38 := replay_sound hs hx hrel hb37 areaSteps38_checked
  have hb39 := replay_sound hs hx hrel hb38 areaSteps39_checked
  have hb40 := replay_sound hs hx hrel hb39 areaSteps40_checked
  have hb41 := replay_sound hs hx hrel hb40 areaSteps41_checked
  have hb42 := replay_sound hs hx hrel hb41 areaSteps42_checked
  have hb43 := replay_sound hs hx hrel hb42 areaSteps43_checked
  have hb44 := replay_sound hs hx hrel hb43 areaSteps44_checked
  have hb45 := replay_sound hs hx hrel hb44 areaSteps45_checked
  have hb46 := replay_sound hs hx hrel hb45 areaSteps46_checked
  have hb47 := replay_sound hs hx hrel hb46 areaSteps47_checked
  have hb48 := replay_sound hs hx hrel hb47 areaSteps48_checked
  have hb49 := replay_sound hs hx hrel hb48 areaSteps49_checked
  have hb50 := replay_sound hs hx hrel hb49 areaSteps50_checked
  have hb51 := replay_sound hs hx hrel hb50 areaSteps51_checked
  have hb52 := replay_sound hs hx hrel hb51 areaSteps52_checked
  have hb53 := replay_sound hs hx hrel hb52 areaSteps53_checked
  have hb54 := replay_sound hs hx hrel hb53 areaSteps54_checked
  have hb55 := replay_sound hs hx hrel hb54 areaSteps55_checked
  have hb56 := replay_sound hs hx hrel hb55 areaSteps56_checked
  have hb57 := replay_sound hs hx hrel hb56 areaSteps57_checked
  have hb58 := replay_sound hs hx hrel hb57 areaSteps58_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (4,6,7)) (low := (301297/1000000)) (high := (37511/125000)) hb58
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpppmpmmpmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
