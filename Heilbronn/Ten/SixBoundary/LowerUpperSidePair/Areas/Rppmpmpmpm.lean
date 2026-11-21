module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmpmpm

/-! Scalar-area row `rppmpmpmpm` of the six-contact BIRR proof. -/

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

namespace rppmpmpmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (1,8,9),false,(3505826817068943/12904724294000000)⟩, ⟨areaIndex (4,6,8),false,(16552369677919/26245129000000)⟩,
    ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,8),false,(279/2000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,1),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (1,8,9) true ((3505826817068943/12904724294000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC049 p),
    cap_seed hs (4,6,8) true ((16552369677919/26245129000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (3,4,8) 9)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (4,1,8) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,1,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨1,2,3,4,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,3,4,1,7⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨9,4,1,7,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.affine (0,4,5,7))

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.affine (0,5,1,6))

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.affine (2,3,1,8))

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.affine (3,4,1,8))

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.affine (3,5,7,8))

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.affine (4,1,7,8))

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.affine (4,1,8,9))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (4,6,8,9))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (4,7,8,9))

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.affine (5,1,7,8))

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.quad (3,8,4,5) [7, 9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,9,5) [7] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def terms34 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply signed_clause hs terms34 _ (by decide +kernel)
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
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel35 : Relation := (.fan (4,5,8) 9)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.fan (4,6,8) 9)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨4,0,3,1,6⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.plucker ⟨1,0,3,4,5⟩)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨1,3,4,6,8⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨8,2,4,1,7⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (0,4,5,1))

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.affine (0,4,8,9))

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.affine (0,5,7,8))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (2,4,8,9))

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.affine (2,5,7,8))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (3,4,5,8))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (3,5,8,9))

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.affine (3,1,8,9))

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.affine (4,5,1,8))

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.affine (4,5,1,9))

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.affine (4,5,6,7))

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (4,5,8,9))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.fan (2,4,8) 9)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.fan (5,6,9) 7)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨0,3,4,5,1⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨0,3,5,1,6⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨4,0,1,8,9⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨5,3,1,7,8⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.affine (0,3,1,6))

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.affine (0,4,1,6))

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.affine (3,4,8,9))

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.affine (5,1,7,9))

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.affine (5,6,7,8))

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.fan (0,4,8) 9)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨0,3,4,1,6⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨4,0,3,5,6⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨6,2,3,4,1⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.affine (2,3,1,6))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨0,5,1,6,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨5,0,3,4,6⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨8,0,3,5,6⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.affine (3,4,1,9))

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨0,2,4,5,6⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨4,2,6,7,8⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨5,0,2,4,6⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨5,3,6,7,8⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨6,2,3,5,1⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.affine (2,4,5,7))

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.affine (4,5,1,6))

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause107 : Clause := [(rel107.index facts false).getD []]

def rel108 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.affine (2,5,1,6))

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.affine (4,5,1,7))

def clause110 : Clause := [(rel110.index facts true).getD []]

def rel111 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.plucker ⟨1,0,2,4,6⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨1,2,5,8,9⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.affine (2,4,5,1))

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.affine (2,5,1,7))

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.affine (3,4,5,9))

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.affine (3,5,7,9))

def clause117 : Clause := [(rel117.index facts true).getD []]

def rel118 : Relation := (.affine (3,7,8,9))

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.fan (2,4,1) 6)

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.fan (4,1,9) 7)

def clause120 : Clause := [(rel120.index facts true).getD []]

def rel121 : Relation := (.plucker ⟨2,0,3,4,5⟩)

def clause121 : Clause := [(rel121.index facts true).getD []]

def rel122 : Relation := (.plucker ⟨4,0,2,7,8⟩)

def clause122 : Clause := [(rel122.index facts false).getD []]

def rel123 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause123 : Clause := [(rel123.index facts false).getD []]

def rel124 : Relation := (.plucker ⟨4,2,1,8,9⟩)

def clause124 : Clause := [(rel124.index facts false).getD []]

def rel125 : Relation := (.plucker ⟨5,2,3,4,6⟩)

def clause125 : Clause := [(rel125.index facts true).getD []]

def rel126 : Relation := (.plucker ⟨5,3,4,6,8⟩)

def clause126 : Clause := [(rel126.index facts true).getD []]

def rel127 : Relation := (.plucker ⟨6,0,2,4,1⟩)

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.plucker ⟨7,2,5,1,8⟩)

def clause128 : Clause := [(rel128.index facts true).getD []]

def rel129 : Relation := (.plucker ⟨7,2,1,8,9⟩)

def clause129 : Clause := [(rel129.index facts true).getD []]

def rel130 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause132 : Clause := [(rel132.index facts true).getD []]

def rel133 : Relation := (.affine (0,5,1,7))

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.affine (2,5,1,8))

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.affine (2,7,8,9))

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.affine (3,4,5,7))

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.affine (3,5,1,7))

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.affine (4,1,7,9))

def clause138 : Clause := [(rel138.index facts false).getD []]

def rel139 : Relation := (.fan (0,4,1) 7)

def clause139 : Clause := [(rel139.index facts true).getD []]

def rel140 : Relation := (.fan (2,5,8) 7)

def clause140 : Clause := [(rel140.index facts false).getD []]

def rel141 : Relation := (.fan (3,4,1) 7)

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.plucker ⟨2,0,3,5,8⟩)

def clause142 : Clause := [(rel142.index facts false).getD []]

def rel143 : Relation := (.plucker ⟨2,0,4,5,8⟩)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨4,0,2,3,5⟩)

def clause144 : Clause := [(rel144.index facts true).getD []]

def rel145 : Relation := (.plucker ⟨4,0,5,6,8⟩)

def clause145 : Clause := [(rel145.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,5) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,5) [7] false (by decide +kernel),
    clause34_holds p hs,
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 false (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 true (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 true (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    equation_clause hs rel122 false (by decide) (by decide +kernel),
    equation_clause hs rel123 false (by decide) (by decide +kernel),
    equation_clause hs rel124 false (by decide) (by decide +kernel),
    equation_clause hs rel125 true (by decide) (by decide +kernel),
    equation_clause hs rel126 true (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 true (by decide) (by decide +kernel),
    equation_clause hs rel129 true (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 true (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 false (by decide) (by decide +kernel),
    equation_clause hs rel139 true (by decide) (by decide +kernel),
    equation_clause hs rel140 false (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 false (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 true (by decide) (by decide +kernel),
    equation_clause hs rel145 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[21, 55, 40],⟨areaIndex (0,4,6),false,(223233/500000)⟩⟩, ⟨.polynomial 0,[22, 60, 56],⟨areaIndex (4,1,6),false,(316233/500000)⟩⟩,
    ⟨.polynomial 1,[12, 49, 36],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 2,[9, 42, 30],⟨areaIndex (4,7,8),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 3,[10, 38, 29],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 4,[72, 65, 71, 69, 27],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 5,[69, 64, 68, 66, 23],⟨areaIndex (0,3,4),true,(173963/1000000)⟩⟩, ⟨.polynomial 6,[68, 62, 67, 64, 26],⟨areaIndex (0,4,6),true,(179479/1000000)⟩⟩,
    ⟨.polynomial 7,[62, 56, 61, 57, 16],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 7,[63, 57, 62, 58, 25],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩,
    ⟨.polynomial 8,[4, 50, 2, 62, 31],⟨areaIndex (2,4,6),true,(20167/100000)⟩⟩, ⟨.polynomial 9,[71, 48, 3, 50, 9],⟨areaIndex (0,4,7),true,(128439/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(128439/1000000)⟩, ⟨areaIndex (2,4,6),true,(20167/100000)⟩, ⟨areaIndex (3,1,8),true,(44673/200000)⟩,
    ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (0,4,6),true,(179479/1000000)⟩, ⟨areaIndex (0,3,4),true,(173963/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,7,8),false,(547371/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (4,1,6),false,(316233/500000)⟩, ⟨areaIndex (0,4,6),false,(223233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[3, 50, 64, 60, 24],⟨areaIndex (3,4,1),true,(476613/1000000)⟩⟩, ⟨.polynomial 11,[4, 49, 2, 61, 25],⟨areaIndex (3,4,6),true,(79213/500000)⟩⟩,
    ⟨.polynomial 12,[1, 48, 61, 52, 24],⟨areaIndex (4,1,9),true,(65531/200000)⟩⟩, ⟨.polynomial 13,[1, 49, 62, 51, 25],⟨areaIndex (4,6,9),true,(24487/200000)⟩⟩,
    ⟨.polynomial 14,[79, 54, 76, 6, 27],⟨areaIndex (0,1,8),true,(367147/1000000)⟩⟩, ⟨.polynomial 15,[71, 55, 69, 7, 28],⟨areaIndex (2,1,8),true,(367147/1000000)⟩⟩,
    ⟨.polynomial 16,[57, 43, 56, 44, 13],⟨areaIndex (1,7,8),true,(133713/1000000)⟩⟩, ⟨.polynomial 17,[76, 59, 74, 61, 18],⟨areaIndex (5,1,6),true,(14529/125000)⟩⟩,
    ⟨.polynomial 18,[73, 58, 2, 68, 32],⟨areaIndex (3,1,8),true,(256793/1000000)⟩⟩, ⟨.polynomial 19,[69, 2, 0, 56, 27],⟨areaIndex (3,7,8),true,(74281/500000)⟩⟩,
    ⟨.polynomial 20,[60, 45, 56, 3, 18],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 21,[8, 46, 57, 49, 27],⟨areaIndex (4,7,9),true,(144001/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144001/1000000)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩, ⟨areaIndex (3,7,8),true,(74281/500000)⟩,
    ⟨areaIndex (3,1,8),true,(256793/1000000)⟩, ⟨areaIndex (5,1,6),true,(14529/125000)⟩, ⟨areaIndex (1,7,8),true,(133713/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(367147/1000000)⟩, ⟨areaIndex (0,1,8),true,(367147/1000000)⟩, ⟨areaIndex (4,6,9),true,(24487/200000)⟩,
    ⟨areaIndex (4,1,9),true,(65531/200000)⟩, ⟨areaIndex (3,4,6),true,(79213/500000)⟩, ⟨areaIndex (3,4,1),true,(476613/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[12, 80, 65],⟨areaIndex (0,4,5),true,(314439/1000000)⟩⟩, ⟨.polynomial 23,[82, 80, 5],⟨areaIndex (0,5,1),true,(37779/125000)⟩⟩,
    ⟨.polynomial 24,[80, 40, 5],⟨areaIndex (2,1,8),true,(396293/1000000)⟩⟩, ⟨.polynomial 25,[37, 6, 65],⟨areaIndex (3,4,1),true,(154633/250000)⟩⟩,
    ⟨.polynomial 25,[39, 38, 66],⟨areaIndex (3,1,8),false,(117571/200000)⟩⟩, ⟨.polynomial 26,[75, 7, 59],⟨areaIndex (3,5,8),true,(167281/500000)⟩⟩,
    ⟨.polynomial 27,[69, 36, 11],⟨areaIndex (4,7,8),false,(253329/500000)⟩⟩, ⟨.polynomial 28,[37, 65, 8],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 29,[16, 66, 56],⟨areaIndex (4,6,8),true,(61687/200000)⟩⟩, ⟨.polynomial 30,[9, 67, 56],⟨areaIndex (4,7,8),true,(330001/1000000)⟩⟩,
    ⟨.polynomial 31,[67, 64, 15],⟨areaIndex (5,1,8),true,(319713/1000000)⟩⟩, ⟨.polynomial 32,[45],⟨areaIndex (3,4,5),true,(411739/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(411739/1000000)⟩, ⟨areaIndex (5,1,8),true,(319713/1000000)⟩, ⟨areaIndex (4,7,8),true,(330001/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(61687/200000)⟩, ⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,7,8),false,(253329/500000)⟩,
    ⟨areaIndex (3,5,8),true,(167281/500000)⟩, ⟨areaIndex (3,1,8),false,(117571/200000)⟩, ⟨areaIndex (3,4,1),true,(154633/250000)⟩,
    ⟨areaIndex (2,1,8),true,(396293/1000000)⟩, ⟨areaIndex (0,5,1),true,(37779/125000)⟩, ⟨areaIndex (0,4,5),true,(314439/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[33],⟨areaIndex (3,5,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[100, 97, 20, 40, 39, 38, 37],⟨areaIndex (0,1,9),true,(416221/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[92, 90, 11, 41, 40, 39, 38],⟨areaIndex (2,1,9),true,(42417/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[50, 10, 42, 41, 40, 39],⟨areaIndex (3,1,9),false,(295979/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[26, 7, 43, 42, 41, 40],⟨areaIndex (4,6,9),true,(5093/40000)⟩⟩, ⟨.polynomial 34,[4, 69],⟨areaIndex (4,5,9),true,(237443/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[21, 48, 45, 44, 43, 42],⟨areaIndex (1,8,9),false,(65829/250000)⟩⟩, ⟨.polynomial 35,[1, 77, 71],⟨areaIndex (4,5,8),true,(423443/1000000)⟩⟩,
    ⟨.polynomial 36,[3, 78, 68],⟨areaIndex (4,6,8),true,(12533/40000)⟩⟩, ⟨.polynomial 4,[112, 105, 111, 38, 67],⟨areaIndex (0,2,4),true,(20013/125000)⟩⟩,
    ⟨.polynomial 6,[21, 101, 106, 103, 65],⟨areaIndex (0,4,6),true,(5813/31250)⟩⟩, ⟨.polynomial 7,[101, 95, 100, 19, 18],⟨areaIndex (2,3,4),true,(57567/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(57567/250000)⟩, ⟨areaIndex (0,4,6),true,(5813/31250)⟩, ⟨areaIndex (0,2,4),true,(20013/125000)⟩,
    ⟨areaIndex (4,6,8),true,(12533/40000)⟩, ⟨areaIndex (4,5,8),true,(423443/1000000)⟩, ⟨areaIndex (1,8,9),false,(65829/250000)⟩,
    ⟨areaIndex (4,5,9),true,(237443/1000000)⟩, ⟨areaIndex (4,6,9),true,(5093/40000)⟩, ⟨areaIndex (3,1,9),false,(295979/500000)⟩,
    ⟨areaIndex (2,1,9),true,(42417/100000)⟩, ⟨areaIndex (0,1,9),true,(416221/1000000)⟩, ⟨areaIndex (3,5,9),true,(302739/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 7,[102, 96, 101, 20, 64],⟨areaIndex (3,1,8),true,(291321/1000000)⟩⟩, ⟨.polynomial 37,[3, 21, 109, 1, 62],⟨areaIndex (0,3,4),true,(52271/200000)⟩⟩,
    ⟨.polynomial 38,[0, 90, 3, 22, 71],⟨areaIndex (3,4,6),true,(229667/1000000)⟩⟩, ⟨.polynomial 39,[1, 89, 111, 99, 62],⟨areaIndex (0,4,8),true,(12341/31250)⟩⟩,
    ⟨.polynomial 40,[2, 86, 0, 99, 62],⟨areaIndex (0,4,9),true,(183689/1000000)⟩⟩, ⟨.polynomial 41,[113, 9, 1, 96, 59],⟨areaIndex (0,4,5),true,(45079/100000)⟩⟩,
    ⟨.polynomial 10,[6, 92, 106, 102, 65],⟨areaIndex (2,4,8),true,(11631/31250)⟩⟩, ⟨.polynomial 42,[7, 89, 0, 102, 65],⟨areaIndex (2,4,9),true,(168629/1000000)⟩⟩,
    ⟨.polynomial 12,[28, 90, 103, 94, 66],⟨areaIndex (4,1,9),true,(183689/500000)⟩⟩, ⟨.polynomial 13,[6, 91, 104, 12, 67],⟨areaIndex (4,6,9),true,(151983/1000000)⟩⟩,
    ⟨.polynomial 43,[22, 88, 104, 14, 67],⟨areaIndex (4,5,7),true,(5279/40000)⟩⟩, ⟨.polynomial 44,[122, 102, 33, 31, 80],⟨areaIndex (3,5,1),true,(52021/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(52021/200000)⟩, ⟨areaIndex (4,5,7),true,(5279/40000)⟩, ⟨areaIndex (4,6,9),true,(151983/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(183689/500000)⟩, ⟨areaIndex (2,4,9),true,(168629/1000000)⟩, ⟨areaIndex (2,4,8),true,(11631/31250)⟩,
    ⟨areaIndex (0,4,5),true,(45079/100000)⟩, ⟨areaIndex (0,4,9),true,(183689/1000000)⟩, ⟨areaIndex (0,4,8),true,(12341/31250)⟩,
    ⟨areaIndex (3,4,6),true,(229667/1000000)⟩, ⟨areaIndex (0,3,4),true,(52271/200000)⟩, ⟨areaIndex (3,1,8),true,(291321/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 14,[123, 98, 120, 11, 71],⟨areaIndex (0,1,8),true,(104203/250000)⟩⟩, ⟨.polynomial 15,[115, 99, 113, 12, 72],⟨areaIndex (2,1,8),true,(104203/250000)⟩⟩,
    ⟨.polynomial 45,[107, 100, 13, 102, 73],⟨areaIndex (1,6,8),true,(153561/1000000)⟩⟩, ⟨.polynomial 16,[102, 40, 101, 89, 31],⟨areaIndex (1,7,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 46,[12, 0, 3, 30, 70],⟨areaIndex (0,7,8),true,(54239/200000)⟩⟩, ⟨.polynomial 47,[10, 1, 3, 31, 71],⟨areaIndex (2,7,8),true,(266383/1000000)⟩⟩,
    ⟨.polynomial 19,[114, 2, 17, 32, 72],⟨areaIndex (3,7,8),true,(190177/1000000)⟩⟩, ⟨.polynomial 48,[22, 3, 33, 4, 73],⟨areaIndex (6,7,8),true,(67729/500000)⟩⟩,
    ⟨.polynomial 20,[106, 91, 102, 4, 37],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 49,[16, 0, 31, 103, 37],⟨areaIndex (0,8,9),true,(3369/25000)⟩⟩,
    ⟨.polynomial 50,[14, 1, 31, 104, 38],⟨areaIndex (2,8,9),true,(131541/1000000)⟩⟩, ⟨.polynomial 51,[118, 99, 34, 105, 68],⟨areaIndex (4,5,9),true,(25163/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(25163/100000)⟩, ⟨areaIndex (2,8,9),true,(131541/1000000)⟩, ⟨areaIndex (0,8,9),true,(3369/25000)⟩,
    ⟨areaIndex (1,8,9),true,(155897/1000000)⟩, ⟨areaIndex (6,7,8),true,(67729/500000)⟩, ⟨areaIndex (3,7,8),true,(190177/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(266383/1000000)⟩, ⟨areaIndex (0,7,8),true,(54239/200000)⟩, ⟨areaIndex (1,7,8),true,(155321/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(153561/1000000)⟩, ⟨areaIndex (2,1,8),true,(104203/250000)⟩, ⟨areaIndex (0,1,8),true,(104203/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 21,[15, 95, 106, 98, 29],⟨areaIndex (4,7,9),true,(162599/1000000)⟩⟩, ⟨.polynomial 52,[94, 47, 80],⟨areaIndex (0,4,5),false,(175349/250000)⟩⟩,
    ⟨.polynomial 53,[21, 4, 108],⟨areaIndex (0,4,8),true,(411449/1000000)⟩⟩, ⟨.polynomial 54,[131, 10, 105],⟨areaIndex (0,5,8),true,(91439/200000)⟩⟩,
    ⟨.polynomial 24,[130, 90, 27],⟨areaIndex (2,1,8),true,(430821/1000000)⟩⟩, ⟨.polynomial 55,[21, 6, 111],⟨areaIndex (2,4,8),true,(39317/100000)⟩⟩,
    ⟨.polynomial 56,[129, 12, 108],⟨areaIndex (2,5,8),true,(452383/1000000)⟩⟩, ⟨.polynomial 57,[89, 49, 35],⟨areaIndex (3,4,5),true,(26609/62500)⟩⟩,
    ⟨.polynomial 25,[90, 31, 118],⟨areaIndex (3,4,1),true,(32653/50000)⟩⟩, ⟨.polynomial 26,[127, 14, 111],⟨areaIndex (3,5,8),true,(376177/1000000)⟩⟩,
    ⟨.polynomial 58,[0, 79, 110],⟨areaIndex (3,5,9),true,(80729/250000)⟩⟩, ⟨.polynomial 59,[43, 80, 14],⟨areaIndex (3,1,8),false,(291161/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,1,8),false,(291161/500000)⟩, ⟨areaIndex (3,5,9),true,(80729/250000)⟩, ⟨areaIndex (3,5,8),true,(376177/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(32653/50000)⟩, ⟨areaIndex (3,4,5),true,(26609/62500)⟩, ⟨areaIndex (2,5,8),true,(452383/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(39317/100000)⟩, ⟨areaIndex (2,1,8),true,(430821/1000000)⟩, ⟨areaIndex (0,5,8),true,(91439/200000)⟩,
    ⟨areaIndex (0,4,8),true,(411449/1000000)⟩, ⟨areaIndex (0,4,5),false,(175349/250000)⟩, ⟨areaIndex (4,7,9),true,(162599/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 60,[91, 90, 49],⟨areaIndex (4,5,8),false,(29941/50000)⟩⟩, ⟨.polynomial 61,[92, 53, 117],⟨areaIndex (4,5,9),false,(25369/62500)⟩⟩,
    ⟨.polynomial 62,[27, 123, 117],⟨areaIndex (4,5,6),true,(12719/40000)⟩⟩, ⟨.polynomial 63,[15, 121, 115],⟨areaIndex (4,5,8),true,(43763/100000)⟩⟩,
    ⟨.polynomial 27,[127, 94, 24],⟨areaIndex (4,7,8),false,(9701/20000)⟩⟩, ⟨.polynomial 28,[95, 123, 20],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩,
    ⟨.polynomial 29,[32, 124, 114],⟨areaIndex (4,6,8),true,(337983/1000000)⟩⟩, ⟨.polynomial 30,[18, 125, 114],⟨areaIndex (4,7,8),true,(348599/1000000)⟩⟩,
    ⟨.polynomial 31,[125, 122, 28],⟨areaIndex (5,1,8),true,(341321/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[156, 153, 32, 96, 95, 94, 93],⟨areaIndex (0,1,9),true,(214883/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[46, 16, 97, 96, 95, 94],⟨areaIndex (2,4,9),true,(42507/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[149, 147, 18, 98, 97, 96, 95],⟨areaIndex (2,1,9),true,(433587/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(433587/1000000)⟩, ⟨areaIndex (2,4,9),true,(42507/250000)⟩, ⟨areaIndex (0,1,9),true,(214883/500000)⟩,
    ⟨areaIndex (5,1,8),true,(341321/1000000)⟩, ⟨areaIndex (4,7,8),true,(348599/1000000)⟩, ⟨areaIndex (4,6,8),true,(337983/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,7,8),false,(9701/20000)⟩, ⟨areaIndex (4,5,8),true,(43763/100000)⟩,
    ⟨areaIndex (4,5,6),true,(12719/40000)⟩, ⟨areaIndex (4,5,9),false,(25369/62500)⟩, ⟨areaIndex (4,5,8),false,(29941/50000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[107, 12, 99, 98, 97, 96],⟨areaIndex (3,1,9),false,(590449/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[46, 6, 100, 99, 98, 97],⟨areaIndex (4,6,9),true,(154813/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[49, 104, 101, 100, 99, 98],⟨areaIndex (1,8,9),false,(2539/10000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[143, 136, 31, 102, 101, 100, 99],⟨areaIndex (6,7,9),true,(104579/1000000)⟩⟩,
    ⟨.polynomial 64,[5, 29, 134],⟨areaIndex (2,4,8),true,(394569/1000000)⟩⟩, ⟨.polynomial 36,[3, 135, 125],⟨areaIndex (4,6,8),true,(340813/1000000)⟩⟩,
    ⟨.polynomial 65,[133, 131, 2],⟨areaIndex (5,6,9),true,(290579/1000000)⟩⟩, ⟨.polynomial 4,[170, 163, 169, 53, 125],⟨areaIndex (0,2,4),true,(5507/31250)⟩⟩,
    ⟨.polynomial 66,[54, 78, 167, 50, 125],⟨areaIndex (0,3,5),true,(10007/40000)⟩⟩, ⟨.polynomial 67,[0, 160, 168, 162, 124],⟨areaIndex (0,3,6),true,(97611/1000000)⟩⟩,
    ⟨.polynomial 6,[52, 161, 166, 163, 125],⟨areaIndex (0,4,6),true,(211167/1000000)⟩⟩, ⟨.polynomial 7,[161, 155, 160, 26, 23],⟨areaIndex (2,3,4),true,(23797/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(23797/100000)⟩, ⟨areaIndex (0,4,6),true,(211167/1000000)⟩, ⟨areaIndex (0,3,6),true,(97611/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(10007/40000)⟩, ⟨areaIndex (0,2,4),true,(5507/31250)⟩, ⟨areaIndex (5,6,9),true,(290579/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(340813/1000000)⟩, ⟨areaIndex (2,4,8),true,(394569/1000000)⟩, ⟨areaIndex (6,7,9),true,(104579/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(2539/10000)⟩, ⟨areaIndex (4,6,9),true,(154813/1000000)⟩, ⟨areaIndex (3,1,9),false,(590449/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 7,[162, 156, 161, 27, 124],⟨areaIndex (3,1,8),true,(37279/125000)⟩⟩, ⟨.polynomial 68,[163, 27, 162, 49, 25],⟨areaIndex (2,3,5),true,(55443/250000)⟩⟩,
    ⟨.polynomial 37,[6, 29, 170, 2, 123],⟨areaIndex (0,3,4),true,(70741/250000)⟩⟩, ⟨.polynomial 38,[0, 151, 4, 30, 132],⟨areaIndex (3,4,6),true,(66237/250000)⟩⟩,
    ⟨.polynomial 40,[1, 146, 37, 159, 122],⟨areaIndex (0,4,9),true,(97183/500000)⟩⟩, ⟨.polynomial 41,[173, 25, 38, 156, 119],⟨areaIndex (0,4,5),true,(58289/125000)⟩⟩,
    ⟨.polynomial 69,[174, 148, 1, 152, 24],⟨areaIndex (0,4,8),true,(205823/500000)⟩⟩, ⟨.polynomial 42,[7, 149, 14, 162, 125],⟨areaIndex (2,4,9),true,(22131/125000)⟩⟩,
    ⟨.polynomial 12,[35, 150, 163, 154, 126],⟨areaIndex (4,1,9),true,(377043/1000000)⟩⟩, ⟨.polynomial 13,[5, 151, 164, 15, 127],⟨areaIndex (4,6,9),true,(169553/1000000)⟩⟩,
    ⟨.polynomial 70,[13, 148, 42, 164, 127],⟨areaIndex (0,5,7),true,(55889/500000)⟩⟩, ⟨.polynomial 71,[9, 149, 40, 165, 128],⟨areaIndex (2,5,7),true,(106529/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(106529/1000000)⟩, ⟨areaIndex (0,5,7),true,(55889/500000)⟩, ⟨areaIndex (4,6,9),true,(169553/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(377043/1000000)⟩, ⟨areaIndex (2,4,9),true,(22131/125000)⟩, ⟨areaIndex (0,4,8),true,(205823/500000)⟩,
    ⟨areaIndex (0,4,5),true,(58289/125000)⟩, ⟨areaIndex (0,4,9),true,(97183/500000)⟩, ⟨areaIndex (3,4,6),true,(66237/250000)⟩,
    ⟨areaIndex (0,3,4),true,(70741/250000)⟩, ⟨areaIndex (2,3,5),true,(55443/250000)⟩, ⟨areaIndex (3,1,8),true,(37279/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 43,[40, 150, 166, 32, 129],⟨areaIndex (4,5,7),true,(13643/100000)⟩⟩, ⟨.polynomial 72,[61, 151, 167, 28, 130],⟨areaIndex (5,1,7),true,(95037/1000000)⟩⟩,
    ⟨.polynomial 44,[185, 165, 96, 41, 143],⟨areaIndex (3,5,1),true,(54571/200000)⟩⟩, ⟨.polynomial 14,[186, 161, 183, 14, 134],⟨areaIndex (0,1,8),true,(421863/1000000)⟩⟩,
    ⟨.polynomial 45,[169, 162, 15, 164, 135],⟨areaIndex (1,6,8),true,(155591/1000000)⟩⟩, ⟨.polynomial 16,[164, 56, 163, 151, 35],⟨areaIndex (1,7,8),true,(81573/500000)⟩⟩,
    ⟨.polynomial 17,[183, 166, 181, 39, 125],⟨areaIndex (5,1,6),true,(124351/1000000)⟩⟩, ⟨.polynomial 46,[12, 1, 3, 35, 133],⟨areaIndex (0,7,8),true,(146051/500000)⟩⟩,
    ⟨.polynomial 47,[27, 2, 51, 36, 134],⟨areaIndex (2,7,8),true,(292561/1000000)⟩⟩, ⟨.polynomial 73,[177, 157, 47, 163, 44],⟨areaIndex (3,8,9),true,(12719/125000)⟩⟩,
    ⟨.polynomial 19,[178, 4, 21, 38, 136],⟨areaIndex (3,7,8),true,(203827/1000000)⟩⟩, ⟨.polynomial 48,[29, 5, 39, 6, 137],⟨areaIndex (6,7,8),true,(5991/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(5991/40000)⟩, ⟨areaIndex (3,7,8),true,(203827/1000000)⟩, ⟨areaIndex (3,8,9),true,(12719/125000)⟩,
    ⟨areaIndex (2,7,8),true,(292561/1000000)⟩, ⟨areaIndex (0,7,8),true,(146051/500000)⟩, ⟨areaIndex (5,1,6),true,(124351/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(81573/500000)⟩, ⟨areaIndex (1,6,8),true,(155591/1000000)⟩, ⟨areaIndex (0,1,8),true,(421863/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(54571/200000)⟩, ⟨areaIndex (5,1,7),true,(95037/1000000)⟩, ⟨areaIndex (4,5,7),true,(13643/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 20,[170, 155, 166, 6, 43],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 49,[20, 0, 39, 167, 43],⟨areaIndex (0,8,9),true,(14843/100000)⟩⟩,
    ⟨.polynomial 50,[18, 1, 38, 168, 44],⟨areaIndex (2,8,9),true,(143289/1000000)⟩⟩, ⟨.polynomial 51,[182, 163, 52, 169, 132],⟨areaIndex (4,5,9),true,(13223/50000)⟩⟩,
    ⟨.polynomial 74,[18, 164, 170, 33, 50],⟨areaIndex (6,8,9),true,(6589/62500)⟩⟩, ⟨.polynomial 21,[20, 160, 171, 163, 38],⟨areaIndex (4,7,9),true,(17217/100000)⟩⟩,
    ⟨.polynomial 75,[32, 193, 183],⟨areaIndex (0,3,1),true,(283611/1000000)⟩⟩, ⟨.polynomial 76,[160, 32, 194],⟨areaIndex (4,1,6),false,(514299/1000000)⟩⟩,
    ⟨.polynomial 53,[27, 6, 174],⟨areaIndex (0,4,8),true,(108949/250000)⟩⟩, ⟨.polynomial 23,[198, 196, 14],⟨areaIndex (0,5,1),true,(310351/1000000)⟩⟩,
    ⟨.polynomial 54,[23, 14, 172],⟨areaIndex (0,5,8),true,(6211/12500)⟩⟩, ⟨.polynomial 24,[197, 157, 34],⟨areaIndex (2,1,8),true,(109433/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(109433/250000)⟩, ⟨areaIndex (0,5,8),true,(6211/12500)⟩, ⟨areaIndex (0,5,1),true,(310351/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(108949/250000)⟩, ⟨areaIndex (4,1,6),false,(514299/1000000)⟩, ⟨areaIndex (0,3,1),true,(283611/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(17217/100000)⟩, ⟨areaIndex (6,8,9),true,(6589/62500)⟩, ⟨areaIndex (4,5,9),true,(13223/50000)⟩,
    ⟨areaIndex (2,8,9),true,(143289/1000000)⟩, ⟨areaIndex (0,8,9),true,(14843/100000)⟩, ⟨areaIndex (1,8,9),true,(164343/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 55,[28, 9, 178],⟨areaIndex (2,4,8),true,(413337/1000000)⟩⟩, ⟨.polynomial 56,[25, 16, 175],⟨areaIndex (2,5,8),true,(49209/100000)⟩⟩,
    ⟨.polynomial 57,[156, 64, 58],⟨areaIndex (3,4,5),true,(240773/500000)⟩⟩, ⟨.polynomial 25,[157, 38, 185],⟨areaIndex (3,4,1),true,(659971/1000000)⟩⟩,
    ⟨.polynomial 77,[195, 18, 182],⟨areaIndex (3,4,8),true,(35969/125000)⟩⟩, ⟨.polynomial 26,[195, 18, 179],⟨areaIndex (3,5,8),true,(389827/1000000)⟩⟩,
    ⟨.polynomial 58,[0, 147, 178],⟨areaIndex (3,5,9),true,(168283/500000)⟩⟩, ⟨.polynomial 59,[54, 148, 18],⟨areaIndex (3,1,8),false,(572367/1000000)⟩⟩,
    ⟨.polynomial 60,[159, 158, 59],⟨areaIndex (4,5,8),false,(144303/250000)⟩⟩, ⟨.polynomial 61,[160, 63, 185],⟨areaIndex (4,5,9),false,(390637/1000000)⟩⟩,
    ⟨.polynomial 62,[33, 191, 185],⟨areaIndex (4,5,6),true,(32243/100000)⟩⟩, ⟨.polynomial 63,[19, 189, 183],⟨areaIndex (4,5,8),true,(22523/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(22523/50000)⟩, ⟨areaIndex (4,5,6),true,(32243/100000)⟩, ⟨areaIndex (4,5,9),false,(390637/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(144303/250000)⟩, ⟨areaIndex (3,1,8),false,(572367/1000000)⟩, ⟨areaIndex (3,5,9),true,(168283/500000)⟩,
    ⟨areaIndex (3,5,8),true,(389827/1000000)⟩, ⟨areaIndex (3,4,8),true,(35969/125000)⟩, ⟨areaIndex (3,4,1),true,(659971/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(240773/500000)⟩, ⟨areaIndex (2,5,8),true,(49209/100000)⟩, ⟨areaIndex (2,4,8),true,(413337/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 28,[162, 190, 23],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 29,[39, 191, 20],⟨areaIndex (4,6,8),true,(367977/1000000)⟩⟩,
    ⟨.polynomial 30,[20, 192, 181],⟨areaIndex (4,7,8),true,(35817/100000)⟩⟩, ⟨.polynomial 31,[37, 189, 33],⟨areaIndex (5,1,8),true,(351183/1000000)⟩⟩,
    ⟨.polynomial 78,[38, 189, 186],⟨areaIndex (5,1,9),true,(281037/1000000)⟩⟩, ⟨.polynomial 79,[192, 191, 29],⟨areaIndex (5,6,8),true,(13431/40000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[51, 21, 165, 164, 163, 162],⟨areaIndex (0,4,9),true,(7841/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[24, 223, 39, 166, 165, 164, 163],⟨areaIndex (0,1,9),true,(10831/25000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[56, 19, 167, 166, 165, 164],⟨areaIndex (2,4,9),true,(177629/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[219, 217, 21, 168, 167, 166, 165],⟨areaIndex (2,1,9),true,(27217/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[54, 8, 169, 168, 167, 166],⟨areaIndex (4,6,9),true,(34523/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[58, 173, 170, 169, 168, 167],⟨areaIndex (1,8,9),false,(50403/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(50403/200000)⟩, ⟨areaIndex (4,6,9),true,(34523/200000)⟩, ⟨areaIndex (2,1,9),true,(27217/62500)⟩,
    ⟨areaIndex (2,4,9),true,(177629/1000000)⟩, ⟨areaIndex (0,1,9),true,(10831/25000)⟩, ⟨areaIndex (0,4,9),true,(7841/40000)⟩,
    ⟨areaIndex (5,6,8),true,(13431/40000)⟩, ⟨areaIndex (5,1,9),true,(281037/1000000)⟩, ⟨areaIndex (5,1,8),true,(351183/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(35817/100000)⟩, ⟨areaIndex (4,6,8),true,(367977/1000000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 80,[5, 34, 202],⟨areaIndex (0,4,8),true,(87491/200000)⟩⟩, ⟨.polynomial 64,[4, 34, 203],⟨areaIndex (2,4,8),true,(206959/500000)⟩⟩,
    ⟨.polynomial 36,[3, 204, 33],⟨areaIndex (4,6,8),true,(371039/1000000)⟩⟩, ⟨.polynomial 4,[238, 231, 237, 60, 193],⟨areaIndex (0,2,4),true,(18021/100000)⟩⟩,
    ⟨.polynomial 66,[61, 30, 33, 58, 193],⟨areaIndex (0,3,5),true,(3361/12500)⟩⟩, ⟨.polynomial 81,[62, 228, 34, 66, 194],⟨areaIndex (0,3,6),true,(4213/40000)⟩⟩,
    ⟨.polynomial 6,[60, 229, 234, 231, 193],⟨areaIndex (0,4,6),true,(21403/100000)⟩⟩, ⟨.polynomial 7,[229, 26, 228, 27, 23],⟨areaIndex (2,3,4),true,(123749/500000)⟩⟩,
    ⟨.polynomial 7,[230, 27, 229, 28, 192],⟨areaIndex (3,1,8),true,(30487/100000)⟩⟩, ⟨.polynomial 68,[231, 27, 230, 54, 25],⟨areaIndex (2,3,5),true,(46871/200000)⟩⟩,
    ⟨.polynomial 37,[6, 30, 238, 2, 191],⟨areaIndex (0,3,4),true,(293527/1000000)⟩⟩, ⟨.polynomial 8,[7, 219, 4, 231, 200],⟨areaIndex (2,4,6),true,(7591/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(7591/31250)⟩, ⟨areaIndex (0,3,4),true,(293527/1000000)⟩, ⟨areaIndex (2,3,5),true,(46871/200000)⟩,
    ⟨areaIndex (3,1,8),true,(30487/100000)⟩, ⟨areaIndex (2,3,4),true,(123749/500000)⟩, ⟨areaIndex (0,4,6),true,(21403/100000)⟩,
    ⟨areaIndex (0,3,6),true,(4213/40000)⟩, ⟨areaIndex (0,3,5),true,(3361/12500)⟩, ⟨areaIndex (0,2,4),true,(18021/100000)⟩,
    ⟨areaIndex (4,6,8),true,(371039/1000000)⟩, ⟨areaIndex (2,4,8),true,(206959/500000)⟩, ⟨areaIndex (0,4,8),true,(87491/200000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 82,[1, 25, 5, 33, 106],⟨areaIndex (3,4,6),true,(70469/250000)⟩⟩, ⟨.polynomial 40,[2, 215, 12, 228, 191],⟨areaIndex (0,4,9),true,(102301/500000)⟩⟩,
    ⟨.polynomial 41,[242, 26, 13, 225, 188],⟨areaIndex (0,4,5),true,(481751/1000000)⟩⟩, ⟨.polynomial 42,[7, 217, 13, 230, 193],⟨areaIndex (2,4,9),true,(18513/100000)⟩⟩,
    ⟨.polynomial 12,[36, 218, 231, 222, 194],⟨areaIndex (4,1,9),true,(378977/1000000)⟩⟩, ⟨.polynomial 13,[4, 219, 232, 14, 195],⟨areaIndex (4,6,9),true,(182751/1000000)⟩⟩,
    ⟨.polynomial 70,[13, 216, 43, 232, 195],⟨areaIndex (0,5,7),true,(24201/200000)⟩⟩, ⟨.polynomial 71,[9, 217, 41, 233, 196],⟨areaIndex (2,5,7),true,(14349/125000)⟩⟩,
    ⟨.polynomial 43,[41, 218, 234, 32, 197],⟨areaIndex (4,5,7),true,(5891/40000)⟩⟩, ⟨.polynomial 72,[66, 219, 235, 29, 198],⟨areaIndex (5,1,7),true,(9861/100000)⟩⟩,
    ⟨.polynomial 44,[51, 233, 48, 42, 211],⟨areaIndex (3,5,1),true,(282477/1000000)⟩⟩, ⟨.polynomial 14,[52, 229, 251, 14, 202],⟨areaIndex (0,1,8),true,(107521/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(107521/250000)⟩, ⟨areaIndex (3,5,1),true,(282477/1000000)⟩, ⟨areaIndex (5,1,7),true,(9861/100000)⟩,
    ⟨areaIndex (4,5,7),true,(5891/40000)⟩, ⟨areaIndex (2,5,7),true,(14349/125000)⟩, ⟨areaIndex (0,5,7),true,(24201/200000)⟩,
    ⟨areaIndex (4,6,9),true,(182751/1000000)⟩, ⟨areaIndex (4,1,9),true,(378977/1000000)⟩, ⟨areaIndex (2,4,9),true,(18513/100000)⟩,
    ⟨areaIndex (0,4,5),true,(481751/1000000)⟩, ⟨areaIndex (0,4,9),true,(102301/500000)⟩, ⟨areaIndex (3,4,6),true,(70469/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 45,[237, 230, 15, 232, 203],⟨areaIndex (1,6,8),true,(157541/1000000)⟩⟩, ⟨.polynomial 16,[232, 60, 231, 219, 36],⟨areaIndex (1,7,8),true,(167691/1000000)⟩⟩,
    ⟨.polynomial 17,[251, 234, 249, 39, 193],⟨areaIndex (5,1,6),true,(125279/1000000)⟩⟩, ⟨.polynomial 83,[15, 240, 245, 14, 55],⟨areaIndex (2,3,6),true,(5931/62500)⟩⟩,
    ⟨.polynomial 46,[27, 2, 4, 37, 202],⟨areaIndex (0,7,8),true,(12403/40000)⟩⟩, ⟨.polynomial 47,[27, 3, 53, 38, 203],⟨areaIndex (2,7,8),true,(77107/250000)⟩⟩,
    ⟨.polynomial 73,[49, 226, 48, 232, 45],⟨areaIndex (3,8,9),true,(109171/1000000)⟩⟩, ⟨.polynomial 19,[50, 5, 22, 40, 205],⟨areaIndex (3,7,8),true,(214691/1000000)⟩⟩,
    ⟨.polynomial 84,[238, 228, 234, 40, 47],⟨areaIndex (1,8,9),true,(168399/1000000)⟩⟩, ⟨.polynomial 85,[30, 229, 235, 39, 48],⟨areaIndex (6,8,9),true,(113881/1000000)⟩⟩,
    ⟨.polynomial 48,[31, 8, 43, 9, 208],⟨areaIndex (6,7,8),true,(80891/500000)⟩⟩, ⟨.polynomial 49,[21, 2, 39, 237, 46],⟨areaIndex (0,8,9),true,(7851/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(7851/50000)⟩, ⟨areaIndex (6,7,8),true,(80891/500000)⟩, ⟨areaIndex (6,8,9),true,(113881/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(168399/1000000)⟩, ⟨areaIndex (3,7,8),true,(214691/1000000)⟩, ⟨areaIndex (3,8,9),true,(109171/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(77107/250000)⟩, ⟨areaIndex (0,7,8),true,(12403/40000)⟩, ⟨areaIndex (2,3,6),true,(5931/62500)⟩,
    ⟨areaIndex (5,1,6),true,(125279/1000000)⟩, ⟨areaIndex (1,7,8),true,(167691/1000000)⟩, ⟨areaIndex (1,6,8),true,(157541/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 50,[20, 3, 38, 238, 47],⟨areaIndex (2,8,9),true,(18821/125000)⟩⟩, ⟨.polynomial 51,[252, 233, 54, 239, 202],⟨areaIndex (4,5,9),true,(273139/1000000)⟩⟩,
    ⟨.polynomial 51,[203, 52, 253, 234, 240],⟨areaIndex (3,5,9),false,(104271/200000)⟩⟩, ⟨.polynomial 86,[204, 50, 254, 6, 241],⟨areaIndex (3,1,9),false,(2321/4000)⟩⟩,
    ⟨.polynomial 21,[23, 231, 242, 234, 40],⟨areaIndex (4,7,9),true,(174171/1000000)⟩⟩, ⟨.polynomial 75,[35, 264, 254],⟨areaIndex (0,3,1),true,(11653/40000)⟩⟩,
    ⟨.polynomial 52,[231, 68, 217],⟨areaIndex (0,4,5),false,(693277/1000000)⟩⟩, ⟨.polynomial 76,[232, 36, 266],⟨areaIndex (4,1,6),false,(127859/250000)⟩⟩,
    ⟨.polynomial 53,[30, 8, 246],⟨areaIndex (0,4,8),true,(227311/500000)⟩⟩, ⟨.polynomial 23,[270, 268, 18],⟨areaIndex (0,5,1),true,(311279/1000000)⟩⟩,
    ⟨.polynomial 54,[27, 17, 244],⟨areaIndex (0,5,8),true,(6551/12500)⟩⟩, ⟨.polynomial 87,[19, 265, 260],⟨areaIndex (2,3,1),true,(4389/15625)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(4389/15625)⟩, ⟨areaIndex (0,5,8),true,(6551/12500)⟩, ⟨areaIndex (0,5,1),true,(311279/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(227311/500000)⟩, ⟨areaIndex (4,1,6),false,(127859/250000)⟩, ⟨areaIndex (0,4,5),false,(693277/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(11653/40000)⟩, ⟨areaIndex (4,7,9),true,(174171/1000000)⟩, ⟨areaIndex (3,1,9),false,(2321/4000)⟩,
    ⟨areaIndex (3,5,9),false,(104271/200000)⟩, ⟨areaIndex (4,5,9),true,(273139/1000000)⟩, ⟨areaIndex (2,8,9),true,(18821/125000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 24,[0, 230, 39],⟨areaIndex (2,1,8),true,(223133/500000)⟩⟩, ⟨.polynomial 55,[33, 12, 251],⟨areaIndex (2,4,8),true,(214349/500000)⟩⟩,
    ⟨.polynomial 56,[30, 20, 248],⟨areaIndex (2,5,8),true,(25811/50000)⟩⟩, ⟨.polynomial 57,[229, 69, 63],⟨areaIndex (3,4,5),true,(254013/500000)⟩⟩,
    ⟨.polynomial 25,[230, 43, 258],⟨areaIndex (3,4,1),true,(666609/1000000)⟩⟩, ⟨.polynomial 77,[268, 22, 255],⟨areaIndex (3,4,8),true,(295171/1000000)⟩⟩,
    ⟨.polynomial 26,[268, 22, 252],⟨areaIndex (3,5,8),true,(400691/1000000)⟩⟩, ⟨.polynomial 58,[16, 220, 251],⟨areaIndex (3,5,8),false,(71827/125000)⟩⟩,
    ⟨.polynomial 58,[1, 221, 252],⟨areaIndex (3,5,9),true,(34743/100000)⟩⟩, ⟨.polynomial 59,[17, 222, 24],⟨areaIndex (3,1,8),false,(17441/31250)⟩⟩,
    ⟨.polynomial 60,[233, 232, 66],⟨areaIndex (4,5,8),false,(11347/20000)⟩⟩, ⟨.polynomial 60,[234, 71, 233],⟨areaIndex (5,1,8),false,(468073/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(468073/1000000)⟩, ⟨areaIndex (4,5,8),false,(11347/20000)⟩, ⟨areaIndex (3,1,8),false,(17441/31250)⟩,
    ⟨areaIndex (3,5,9),true,(34743/100000)⟩, ⟨areaIndex (3,5,8),false,(71827/125000)⟩, ⟨areaIndex (3,5,8),true,(400691/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(295171/1000000)⟩, ⟨areaIndex (3,4,1),true,(666609/1000000)⟩, ⟨areaIndex (3,4,5),true,(254013/500000)⟩,
    ⟨areaIndex (2,5,8),true,(25811/50000)⟩, ⟨areaIndex (2,4,8),true,(214349/500000)⟩, ⟨areaIndex (2,1,8),true,(223133/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 61,[235, 71, 67],⟨areaIndex (4,5,9),false,(190077/500000)⟩⟩, ⟨.polynomial 62,[40, 266, 260],⟨areaIndex (4,5,6),true,(13331/40000)⟩⟩,
    ⟨.polynomial 63,[24, 264, 258],⟨areaIndex (4,5,8),true,(459139/1000000)⟩⟩, ⟨.polynomial 28,[237, 265, 30],⟨areaIndex (4,1,9),false,(117993/250000)⟩⟩,
    ⟨.polynomial 29,[46, 266, 30],⟨areaIndex (4,6,8),true,(6088/15625)⟩⟩, ⟨.polynomial 30,[24, 267, 256],⟨areaIndex (4,7,8),true,(360171/1000000)⟩⟩,
    ⟨.polynomial 31,[44, 264, 40],⟨areaIndex (5,1,8),true,(359301/1000000)⟩⟩, ⟨.polynomial 78,[45, 264, 261],⟨areaIndex (5,1,9),true,(28461/100000)⟩⟩,
    ⟨.polynomial 79,[267, 266, 33],⟨areaIndex (5,6,8),true,(173891/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[27, 297, 45, 240, 239, 238, 237],⟨areaIndex (0,1,9),true,(109747/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[22, 290, 21, 241, 240, 239, 238],⟨areaIndex (2,1,9),true,(438661/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[58, 6, 242, 241, 240, 239],⟨areaIndex (4,6,9),true,(91569/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(91569/500000)⟩, ⟨areaIndex (2,1,9),true,(438661/1000000)⟩, ⟨areaIndex (0,1,9),true,(109747/250000)⟩,
    ⟨areaIndex (5,6,8),true,(173891/500000)⟩, ⟨areaIndex (5,1,9),true,(28461/100000)⟩, ⟨areaIndex (5,1,8),true,(359301/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(360171/1000000)⟩, ⟨areaIndex (4,6,8),true,(6088/15625)⟩, ⟨areaIndex (4,1,9),false,(117993/250000)⟩,
    ⟨areaIndex (4,5,8),true,(459139/1000000)⟩, ⟨areaIndex (4,5,6),true,(13331/40000)⟩, ⟨areaIndex (4,5,9),false,(190077/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[63, 246, 243, 242, 241, 240],⟨areaIndex (1,8,9),false,(62551/250000)⟩⟩, ⟨.polynomial 36,[1, 275, 39],⟨areaIndex (4,6,8),true,(390019/1000000)⟩⟩,
    ⟨.polynomial 4,[309, 302, 308, 63, 264],⟨areaIndex (0,2,4),true,(182159/1000000)⟩⟩, ⟨.polynomial 66,[64, 29, 33, 60, 264],⟨areaIndex (0,3,5),true,(70777/250000)⟩⟩,
    ⟨.polynomial 81,[65, 299, 34, 69, 265],⟨areaIndex (0,3,6),true,(54767/500000)⟩⟩, ⟨.polynomial 6,[62, 300, 305, 302, 264],⟨areaIndex (0,4,6),true,(108439/500000)⟩⟩,
    ⟨.polynomial 88,[303, 54, 31, 301, 265],⟨areaIndex (0,6,8),true,(44001/250000)⟩⟩, ⟨.polynomial 89,[314, 24, 3, 300, 262],⟨areaIndex (0,3,8),true,(31033/250000)⟩⟩,
    ⟨.polynomial 7,[32, 26, 301, 27, 22],⟨areaIndex (2,3,4),true,(259637/1000000)⟩⟩, ⟨.polynomial 7,[33, 27, 302, 28, 265],⟨areaIndex (3,1,8),true,(155929/500000)⟩⟩,
    ⟨.polynomial 68,[34, 27, 303, 59, 24],⟨areaIndex (2,3,5),true,(7773/31250)⟩⟩, ⟨.polynomial 37,[8, 30, 311, 2, 264],⟨areaIndex (0,3,4),true,(152277/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(152277/500000)⟩, ⟨areaIndex (2,3,5),true,(7773/31250)⟩, ⟨areaIndex (3,1,8),true,(155929/500000)⟩,
    ⟨areaIndex (2,3,4),true,(259637/1000000)⟩, ⟨areaIndex (0,3,8),true,(31033/250000)⟩, ⟨areaIndex (0,6,8),true,(44001/250000)⟩,
    ⟨areaIndex (0,4,6),true,(108439/500000)⟩, ⟨areaIndex (0,3,6),true,(54767/500000)⟩, ⟨areaIndex (0,3,5),true,(70777/250000)⟩,
    ⟨areaIndex (0,2,4),true,(182159/1000000)⟩, ⟨areaIndex (4,6,8),true,(390019/1000000)⟩, ⟨areaIndex (1,8,9),false,(62551/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 8,[9, 292, 6, 304, 273],⟨areaIndex (2,4,6),true,(245991/1000000)⟩⟩, ⟨.polynomial 82,[1, 23, 7, 33, 42],⟨areaIndex (3,4,6),true,(76333/250000)⟩⟩,
    ⟨.polynomial 40,[2, 288, 41, 301, 264],⟨areaIndex (0,4,9),true,(106247/500000)⟩⟩, ⟨.polynomial 41,[315, 24, 42, 298, 261],⟨areaIndex (0,4,5),true,(492141/1000000)⟩⟩,
    ⟨.polynomial 42,[7, 290, 38, 303, 266],⟨areaIndex (2,4,9),true,(38533/200000)⟩⟩, ⟨.polynomial 12,[36, 291, 304, 295, 267],⟨areaIndex (4,1,9),true,(76167/200000)⟩⟩,
    ⟨.polynomial 13,[4, 292, 305, 16, 268],⟨areaIndex (4,6,9),true,(194629/1000000)⟩⟩, ⟨.polynomial 90,[15, 29, 316, 39, 48],⟨areaIndex (3,5,6),true,(102123/500000)⟩⟩,
    ⟨.polynomial 70,[16, 290, 45, 306, 36],⟨areaIndex (0,5,7),true,(130641/1000000)⟩⟩, ⟨.polynomial 71,[10, 291, 42, 307, 37],⟨areaIndex (2,5,7),true,(24761/200000)⟩⟩,
    ⟨.polynomial 43,[42, 292, 308, 31, 38],⟨areaIndex (4,5,7),true,(39133/250000)⟩⟩, ⟨.polynomial 72,[72, 293, 309, 28, 39],⟨areaIndex (5,1,7),true,(103869/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(103869/1000000)⟩, ⟨areaIndex (4,5,7),true,(39133/250000)⟩, ⟨areaIndex (2,5,7),true,(24761/200000)⟩,
    ⟨areaIndex (0,5,7),true,(130641/1000000)⟩, ⟨areaIndex (3,5,6),true,(102123/500000)⟩, ⟨areaIndex (4,6,9),true,(194629/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(76167/200000)⟩, ⟨areaIndex (2,4,9),true,(38533/200000)⟩, ⟨areaIndex (0,4,5),true,(492141/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(106247/500000)⟩, ⟨areaIndex (3,4,6),true,(76333/250000)⟩, ⟨areaIndex (2,4,6),true,(245991/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 44,[54, 307, 50, 43, 285],⟨areaIndex (3,5,1),true,(286627/1000000)⟩⟩, ⟨.polynomial 14,[55, 303, 325, 15, 276],⟨areaIndex (0,1,8),true,(440829/1000000)⟩⟩,
    ⟨.polynomial 91,[287, 38, 0, 309, 304],⟨areaIndex (0,5,1),false,(492947/1000000)⟩⟩, ⟨.polynomial 45,[312, 305, 17, 307, 278],⟨areaIndex (1,6,8),true,(79797/500000)⟩⟩,
    ⟨.polynomial 16,[307, 67, 306, 294, 36],⟨areaIndex (1,7,8),true,(169931/1000000)⟩⟩, ⟨.polynomial 17,[326, 309, 324, 39, 268],⟨areaIndex (5,1,6),true,(63769/500000)⟩⟩,
    ⟨.polynomial 83,[17, 315, 320, 16, 58],⟨areaIndex (2,3,6),true,(100253/1000000)⟩⟩, ⟨.polynomial 92,[23, 34, 24, 48, 289],⟨areaIndex (3,6,8),true,(138911/1000000)⟩⟩,
    ⟨.polynomial 46,[59, 3, 6, 38, 278],⟨areaIndex (0,7,8),true,(4023/12500)⟩⟩, ⟨.polynomial 47,[55, 4, 56, 39, 279],⟨areaIndex (2,7,8),true,(318503/1000000)⟩⟩,
    ⟨.polynomial 73,[52, 302, 51, 308, 47],⟨areaIndex (3,8,9),true,(22813/200000)⟩⟩, ⟨.polynomial 19,[53, 6, 25, 41, 281],⟨areaIndex (3,7,8),true,(221553/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(221553/1000000)⟩, ⟨areaIndex (3,8,9),true,(22813/200000)⟩, ⟨areaIndex (2,7,8),true,(318503/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(4023/12500)⟩, ⟨areaIndex (3,6,8),true,(138911/1000000)⟩, ⟨areaIndex (2,3,6),true,(100253/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(63769/500000)⟩, ⟨areaIndex (1,7,8),true,(169931/1000000)⟩, ⟨areaIndex (1,6,8),true,(79797/500000)⟩,
    ⟨areaIndex (0,5,1),false,(492947/1000000)⟩, ⟨areaIndex (0,1,8),true,(440829/1000000)⟩, ⟨areaIndex (3,5,1),true,(286627/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 84,[314, 304, 310, 41, 49],⟨areaIndex (1,8,9),true,(172657/1000000)⟩⟩, ⟨.polynomial 85,[35, 305, 311, 40, 50],⟨areaIndex (6,8,9),true,(6047/50000)⟩⟩,
    ⟨.polynomial 48,[36, 9, 44, 10, 284],⟨areaIndex (6,7,8),true,(168751/1000000)⟩⟩, ⟨.polynomial 49,[24, 2, 41, 313, 47],⟨areaIndex (0,8,9),true,(32847/200000)⟩⟩,
    ⟨.polynomial 50,[23, 3, 41, 314, 48],⟨areaIndex (2,8,9),true,(156917/1000000)⟩⟩, ⟨.polynomial 51,[328, 309, 56, 315, 278],⟨areaIndex (4,5,9),true,(280047/1000000)⟩⟩,
    ⟨.polynomial 51,[279, 53, 329, 310, 316],⟨areaIndex (3,5,9),false,(126217/250000)⟩⟩, ⟨.polynomial 86,[280, 51, 330, 6, 317],⟨areaIndex (3,1,9),false,(569613/1000000)⟩⟩,
    ⟨.polynomial 21,[26, 307, 318, 310, 43],⟨areaIndex (4,7,9),true,(88061/500000)⟩⟩, ⟨.polynomial 75,[40, 340, 330],⟨areaIndex (0,3,1),true,(147767/500000)⟩⟩,
    ⟨.polynomial 52,[307, 72, 293],⟨areaIndex (0,4,5),false,(692349/1000000)⟩⟩, ⟨.polynomial 53,[32, 7, 321],⟨areaIndex (0,4,8),true,(469729/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(469729/1000000)⟩, ⟨areaIndex (0,4,5),false,(692349/1000000)⟩, ⟨areaIndex (0,3,1),true,(147767/500000)⟩,
    ⟨areaIndex (4,7,9),true,(88061/500000)⟩, ⟨areaIndex (3,1,9),false,(569613/1000000)⟩, ⟨areaIndex (3,5,9),false,(126217/250000)⟩,
    ⟨areaIndex (4,5,9),true,(280047/1000000)⟩, ⟨areaIndex (2,8,9),true,(156917/1000000)⟩, ⟨areaIndex (0,8,9),true,(32847/200000)⟩,
    ⟨areaIndex (6,7,8),true,(168751/1000000)⟩, ⟨areaIndex (6,8,9),true,(6047/50000)⟩, ⟨areaIndex (1,8,9),true,(172657/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 23,[345, 343, 18],⟨areaIndex (0,5,1),true,(156769/500000)⟩⟩, ⟨.polynomial 23,[22, 346, 344],⟨areaIndex (5,1,6),false,(306947/1000000)⟩⟩,
    ⟨.polynomial 54,[29, 17, 320],⟨areaIndex (0,5,8),true,(545481/1000000)⟩⟩, ⟨.polynomial 87,[20, 341, 336],⟨areaIndex (2,3,1),true,(286253/1000000)⟩⟩,
    ⟨.polynomial 24,[0, 306, 42],⟨areaIndex (2,1,8),true,(458611/1000000)⟩⟩, ⟨.polynomial 55,[36, 12, 327],⟨areaIndex (2,4,8),true,(221291/500000)⟩⟩,
    ⟨.polynomial 56,[32, 20, 324],⟨areaIndex (2,5,8),true,(133827/250000)⟩⟩, ⟨.polynomial 57,[305, 72, 64],⟨areaIndex (3,4,5),true,(527569/1000000)⟩⟩,
    ⟨.polynomial 25,[306, 46, 334],⟨areaIndex (3,4,1),true,(673597/1000000)⟩⟩, ⟨.polynomial 93,[344, 13, 65],⟨areaIndex (3,4,1),false,(189717/200000)⟩⟩,
    ⟨.polynomial 77,[345, 23, 332],⟨areaIndex (3,4,8),true,(60013/200000)⟩⟩, ⟨.polynomial 26,[345, 23, 329],⟨areaIndex (3,5,8),true,(407553/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(407553/1000000)⟩, ⟨areaIndex (3,4,8),true,(60013/200000)⟩, ⟨areaIndex (3,4,1),false,(189717/200000)⟩,
    ⟨areaIndex (3,4,1),true,(673597/1000000)⟩, ⟨areaIndex (3,4,5),true,(527569/1000000)⟩, ⟨areaIndex (2,5,8),true,(133827/250000)⟩,
    ⟨areaIndex (2,4,8),true,(221291/500000)⟩, ⟨areaIndex (2,1,8),true,(458611/1000000)⟩, ⟨areaIndex (2,3,1),true,(286253/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(545481/1000000)⟩, ⟨areaIndex (5,1,6),false,(306947/1000000)⟩, ⟨areaIndex (0,5,1),true,(156769/500000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 58,[17, 297, 328],⟨areaIndex (3,5,8),false,(558129/1000000)⟩⟩, ⟨.polynomial 58,[1, 298, 329],⟨areaIndex (3,5,9),true,(88573/250000)⟩⟩,
    ⟨.polynomial 59,[18, 299, 25],⟨areaIndex (3,1,8),false,(543217/1000000)⟩⟩, ⟨.polynomial 60,[310, 309, 68],⟨areaIndex (4,5,8),false,(8738/15625)⟩⟩,
    ⟨.polynomial 60,[311, 73, 310],⟨areaIndex (5,1,8),false,(229697/500000)⟩⟩, ⟨.polynomial 61,[312, 73, 69],⟨areaIndex (4,5,9),false,(14901/40000)⟩⟩,
    ⟨.polynomial 62,[43, 343, 337],⟨areaIndex (4,5,6),true,(85633/250000)⟩⟩, ⟨.polynomial 63,[25, 341, 335],⟨areaIndex (4,5,8),true,(466047/1000000)⟩⟩,
    ⟨.polynomial 28,[314, 342, 31],⟨areaIndex (4,1,9),false,(233857/500000)⟩⟩, ⟨.polynomial 29,[50, 343, 31],⟨areaIndex (4,6,8),true,(408569/1000000)⟩⟩,
    ⟨.polynomial 30,[25, 344, 333],⟨areaIndex (4,7,8),true,(181061/500000)⟩⟩, ⟨.polynomial 31,[47, 341, 42],⟨areaIndex (5,1,8),true,(917/2500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(917/2500)⟩, ⟨areaIndex (4,7,8),true,(181061/500000)⟩, ⟨areaIndex (4,6,8),true,(408569/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(233857/500000)⟩, ⟨areaIndex (4,5,8),true,(466047/1000000)⟩, ⟨areaIndex (4,5,6),true,(85633/250000)⟩,
    ⟨areaIndex (4,5,9),false,(14901/40000)⟩, ⟨areaIndex (5,1,8),false,(229697/500000)⟩, ⟨areaIndex (4,5,8),false,(8738/15625)⟩,
    ⟨areaIndex (3,1,8),false,(543217/1000000)⟩, ⟨areaIndex (3,5,9),true,(88573/250000)⟩, ⟨areaIndex (3,5,8),false,(558129/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 78,[48, 341, 338],⟨areaIndex (5,1,9),true,(289869/1000000)⟩⟩, ⟨.polynomial 79,[344, 343, 34],⟨areaIndex (5,6,8),true,(354751/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[28, 374, 48, 317, 316, 315, 314],⟨areaIndex (0,1,9),true,(55479/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[23, 367, 22, 318, 317, 316, 315],⟨areaIndex (2,1,9),true,(444463/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[62, 6, 319, 318, 317, 316],⟨areaIndex (4,6,9),true,(1947/10000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[67, 323, 320, 319, 318, 317],⟨areaIndex (1,8,9),false,(248299/1000000)⟩⟩,
    ⟨.polynomial 36,[1, 352, 40],⟨areaIndex (4,6,8),true,(1277/3125)⟩⟩, ⟨.polynomial 4,[386, 379, 385, 67, 341],⟨areaIndex (0,2,4),true,(184193/1000000)⟩⟩,
    ⟨.polynomial 94,[0, 377, 385, 64, 319],⟨areaIndex (0,2,5),true,(70441/500000)⟩⟩, ⟨.polynomial 66,[69, 32, 35, 65, 342],⟨areaIndex (0,3,5),true,(73593/250000)⟩⟩,
    ⟨.polynomial 81,[70, 377, 36, 76, 343],⟨areaIndex (0,3,6),true,(28229/250000)⟩⟩, ⟨.polynomial 6,[67, 378, 383, 380, 56],⟨areaIndex (0,4,6),true,(111889/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(111889/500000)⟩, ⟨areaIndex (0,3,6),true,(28229/250000)⟩, ⟨areaIndex (0,3,5),true,(73593/250000)⟩,
    ⟨areaIndex (0,2,5),true,(70441/500000)⟩, ⟨areaIndex (0,2,4),true,(184193/1000000)⟩, ⟨areaIndex (4,6,8),true,(1277/3125)⟩,
    ⟨areaIndex (1,8,9),false,(248299/1000000)⟩, ⟨areaIndex (4,6,9),true,(1947/10000)⟩, ⟨areaIndex (2,1,9),true,(444463/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(55479/125000)⟩, ⟨areaIndex (5,6,8),true,(354751/1000000)⟩, ⟨areaIndex (5,1,9),true,(289869/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 88,[381, 58, 33, 379, 57],⟨areaIndex (0,6,8),true,(93039/500000)⟩⟩, ⟨.polynomial 89,[392, 25, 3, 378, 340],⟨areaIndex (0,3,8),true,(127423/1000000)⟩⟩,
    ⟨.polynomial 95,[40, 27, 0, 29, 23],⟨areaIndex (0,3,4),true,(160627/500000)⟩⟩, ⟨.polynomial 7,[35, 28, 380, 30, 24],⟨areaIndex (2,3,4),true,(273443/1000000)⟩⟩,
    ⟨.polynomial 7,[36, 29, 381, 31, 344],⟨areaIndex (3,1,8),true,(12787/40000)⟩⟩, ⟨.polynomial 68,[37, 29, 382, 64, 26],⟨areaIndex (2,3,5),true,(131917/500000)⟩⟩,
    ⟨.polynomial 96,[70, 54, 376, 58, 29],⟨areaIndex (3,6,7),true,(104223/1000000)⟩⟩, ⟨.polynomial 8,[11, 371, 7, 383, 352],⟨areaIndex (2,4,6),true,(50507/200000)⟩⟩,
    ⟨.polynomial 82,[5, 25, 8, 36, 45],⟨areaIndex (3,4,6),true,(65891/200000)⟩⟩, ⟨.polynomial 40,[6, 367, 45, 380, 343],⟨areaIndex (0,4,9),true,(55349/250000)⟩⟩,
    ⟨.polynomial 97,[10, 23, 46, 371, 339],⟨areaIndex (0,4,7),true,(197753/1000000)⟩⟩, ⟨.polynomial 42,[7, 369, 41, 382, 345],⟨areaIndex (2,4,9),true,(6263/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6263/31250)⟩, ⟨areaIndex (0,4,7),true,(197753/1000000)⟩, ⟨areaIndex (0,4,9),true,(55349/250000)⟩,
    ⟨areaIndex (3,4,6),true,(65891/200000)⟩, ⟨areaIndex (2,4,6),true,(50507/200000)⟩, ⟨areaIndex (3,6,7),true,(104223/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(131917/500000)⟩, ⟨areaIndex (3,1,8),true,(12787/40000)⟩, ⟨areaIndex (2,3,4),true,(273443/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(160627/500000)⟩, ⟨areaIndex (0,3,8),true,(127423/1000000)⟩, ⟨areaIndex (0,6,8),true,(93039/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 98,[388, 28, 42, 379, 342],⟨areaIndex (2,4,5),true,(7768/15625)⟩⟩, ⟨.polynomial 99,[5, 26, 43, 374, 342],⟨areaIndex (2,4,7),true,(210261/1000000)⟩⟩,
    ⟨.polynomial 12,[41, 372, 385, 376, 348],⟨areaIndex (4,1,9),true,(382791/1000000)⟩⟩, ⟨.polynomial 13,[6, 373, 386, 20, 349],⟨areaIndex (4,6,9),true,(206593/1000000)⟩⟩,
    ⟨.polynomial 100,[19, 33, 397, 3, 53],⟨areaIndex (2,5,6),true,(136479/1000000)⟩⟩, ⟨.polynomial 90,[19, 34, 398, 45, 54],⟨areaIndex (3,5,6),true,(216503/1000000)⟩⟩,
    ⟨.polynomial 101,[20, 30, 53, 42, 360],⟨areaIndex (3,5,1),true,(288049/1000000)⟩⟩, ⟨.polynomial 70,[21, 373, 52, 389, 42],⟨areaIndex (0,5,7),true,(139943/1000000)⟩⟩,
    ⟨.polynomial 71,[14, 374, 49, 390, 43],⟨areaIndex (2,5,7),true,(133159/1000000)⟩⟩, ⟨.polynomial 43,[49, 375, 391, 37, 44],⟨areaIndex (4,5,7),true,(41391/250000)⟩⟩,
    ⟨.polynomial 72,[3, 376, 392, 34, 45],⟨areaIndex (5,1,7),true,(27279/250000)⟩⟩, ⟨.polynomial 102,[5, 377, 393, 33, 46],⟨areaIndex (5,6,7),true,(47593/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(47593/500000)⟩, ⟨areaIndex (5,1,7),true,(27279/250000)⟩, ⟨areaIndex (4,5,7),true,(41391/250000)⟩,
    ⟨areaIndex (2,5,7),true,(133159/1000000)⟩, ⟨areaIndex (0,5,7),true,(139943/1000000)⟩, ⟨areaIndex (3,5,1),true,(288049/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(216503/1000000)⟩, ⟨areaIndex (2,5,6),true,(136479/1000000)⟩, ⟨areaIndex (4,6,9),true,(206593/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(382791/1000000)⟩, ⟨areaIndex (2,4,7),true,(210261/1000000)⟩, ⟨areaIndex (2,4,5),true,(7768/15625)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 44,[62, 391, 59, 51, 369],⟨areaIndex (3,5,1),true,(145811/500000)⟩⟩, ⟨.polynomial 14,[63, 387, 409, 20, 51],⟨areaIndex (0,1,8),true,(28131/62500)⟩⟩,
    ⟨.polynomial 91,[371, 45, 0, 393, 388],⟨areaIndex (0,5,1),false,(481469/1000000)⟩⟩, ⟨.polynomial 45,[396, 389, 22, 391, 53],⟨areaIndex (1,6,8),true,(162063/1000000)⟩⟩,
    ⟨.polynomial 16,[391, 75, 390, 378, 43],⟨areaIndex (1,7,8),true,(6893/40000)⟩⟩, ⟨.polynomial 17,[410, 393, 408, 46, 352],⟨areaIndex (5,1,6),true,(64733/500000)⟩⟩,
    ⟨.polynomial 103,[13, 399, 404, 12, 64],⟨areaIndex (2,3,6),true,(106947/1000000)⟩⟩, ⟨.polynomial 104,[29, 36, 30, 56, 375],⟨areaIndex (3,6,8),true,(148739/1000000)⟩⟩,
    ⟨.polynomial 46,[68, 3, 6, 45, 362],⟨areaIndex (0,7,8),true,(166311/500000)⟩⟩, ⟨.polynomial 47,[63, 4, 64, 46, 363],⟨areaIndex (2,7,8),true,(20653/62500)⟩⟩,
    ⟨.polynomial 73,[59, 386, 58, 392, 54],⟨areaIndex (3,8,9),true,(29419/250000)⟩⟩, ⟨.polynomial 19,[60, 6, 30, 48, 365],⟨areaIndex (3,7,8),true,(57089/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(57089/250000)⟩, ⟨areaIndex (3,8,9),true,(29419/250000)⟩, ⟨areaIndex (2,7,8),true,(20653/62500)⟩,
    ⟨areaIndex (0,7,8),true,(166311/500000)⟩, ⟨areaIndex (3,6,8),true,(148739/1000000)⟩, ⟨areaIndex (2,3,6),true,(106947/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(64733/500000)⟩, ⟨areaIndex (1,7,8),true,(6893/40000)⟩, ⟨areaIndex (1,6,8),true,(162063/1000000)⟩,
    ⟨areaIndex (0,5,1),false,(481469/1000000)⟩, ⟨areaIndex (0,1,8),true,(28131/62500)⟩, ⟨areaIndex (3,5,1),true,(145811/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 84,[398, 388, 394, 48, 56],⟨areaIndex (1,8,9),true,(17641/100000)⟩⟩, ⟨.polynomial 85,[42, 389, 395, 47, 57],⟨areaIndex (6,8,9),true,(126951/1000000)⟩⟩,
    ⟨.polynomial 48,[43, 9, 51, 10, 368],⟨areaIndex (6,7,8),true,(176043/1000000)⟩⟩, ⟨.polynomial 49,[29, 2, 48, 397, 54],⟨areaIndex (0,8,9),true,(42939/250000)⟩⟩,
    ⟨.polynomial 50,[28, 3, 48, 398, 55],⟨areaIndex (2,8,9),true,(2562/15625)⟩⟩, ⟨.polynomial 51,[412, 393, 63, 399, 362],⟨areaIndex (4,5,9),true,(28441/100000)⟩⟩,
    ⟨.polynomial 51,[363, 60, 413, 394, 400],⟨areaIndex (3,5,9),false,(49287/100000)⟩⟩, ⟨.polynomial 86,[364, 58, 414, 6, 401],⟨areaIndex (3,1,9),false,(139791/250000)⟩⟩,
    ⟨.polynomial 21,[29, 391, 402, 394, 50],⟨areaIndex (4,7,9),true,(89103/500000)⟩⟩, ⟨.polynomial 75,[46, 424, 414],⟨areaIndex (0,3,1),true,(74729/250000)⟩⟩,
    ⟨.polynomial 52,[391, 81, 377],⟨areaIndex (0,4,5),false,(69009/100000)⟩⟩, ⟨.polynomial 22,[36, 27, 25],⟨areaIndex (0,4,5),true,(25163/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(25163/50000)⟩, ⟨areaIndex (0,4,5),false,(69009/100000)⟩, ⟨areaIndex (0,3,1),true,(74729/250000)⟩,
    ⟨areaIndex (4,7,9),true,(89103/500000)⟩, ⟨areaIndex (3,1,9),false,(139791/250000)⟩, ⟨areaIndex (3,5,9),false,(49287/100000)⟩,
    ⟨areaIndex (4,5,9),true,(28441/100000)⟩, ⟨areaIndex (2,8,9),true,(2562/15625)⟩, ⟨areaIndex (0,8,9),true,(42939/250000)⟩,
    ⟨areaIndex (6,7,8),true,(176043/1000000)⟩, ⟨areaIndex (6,8,9),true,(126951/1000000)⟩, ⟨areaIndex (1,8,9),true,(17641/100000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 53,[38, 8, 406],⟨areaIndex (0,4,8),true,(60769/125000)⟩⟩, ⟨.polynomial 23,[430, 428, 19],⟨areaIndex (0,5,1),true,(157733/500000)⟩⟩,
    ⟨.polynomial 23,[23, 431, 429],⟨areaIndex (5,1,6),false,(295469/1000000)⟩⟩, ⟨.polynomial 54,[31, 18, 405],⟨areaIndex (0,5,8),true,(113113/200000)⟩⟩,
    ⟨.polynomial 87,[21, 426, 421],⟨areaIndex (2,3,1),true,(292947/1000000)⟩⟩, ⟨.polynomial 24,[0, 391, 48],⟨areaIndex (2,1,8),true,(236561/500000)⟩⟩,
    ⟨.polynomial 105,[40, 33, 32],⟨areaIndex (2,4,5),true,(63623/125000)⟩⟩, ⟨.polynomial 55,[43, 14, 413],⟨areaIndex (2,4,8),true,(57173/125000)⟩⟩,
    ⟨.polynomial 56,[35, 22, 410],⟨areaIndex (2,5,8),true,(556607/1000000)⟩⟩, ⟨.polynomial 57,[391, 81, 73],⟨areaIndex (3,4,5),true,(541339/1000000)⟩⟩,
    ⟨.polynomial 25,[392, 53, 420],⟨areaIndex (3,4,1),true,(340707/500000)⟩⟩, ⟨.polynomial 93,[430, 15, 74],⟨areaIndex (3,4,1),false,(466939/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,1),false,(466939/500000)⟩, ⟨areaIndex (3,4,1),true,(340707/500000)⟩, ⟨areaIndex (3,4,5),true,(541339/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(556607/1000000)⟩, ⟨areaIndex (2,4,8),true,(57173/125000)⟩, ⟨areaIndex (2,4,5),true,(63623/125000)⟩,
    ⟨areaIndex (2,1,8),true,(236561/500000)⟩, ⟨areaIndex (2,3,1),true,(292947/1000000)⟩, ⟨areaIndex (0,5,8),true,(113113/200000)⟩,
    ⟨areaIndex (5,1,6),false,(295469/1000000)⟩, ⟨areaIndex (0,5,1),true,(157733/500000)⟩, ⟨areaIndex (0,4,8),true,(60769/125000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 77,[431, 25, 418],⟨areaIndex (3,4,8),true,(75919/250000)⟩⟩, ⟨.polynomial 26,[431, 25, 415],⟨areaIndex (3,5,8),true,(103589/250000)⟩⟩,
    ⟨.polynomial 58,[19, 383, 414],⟨areaIndex (3,5,8),false,(546131/1000000)⟩⟩, ⟨.polynomial 58,[1, 384, 415],⟨areaIndex (3,5,9),true,(72219/200000)⟩⟩,
    ⟨.polynomial 59,[20, 385, 27],⟨areaIndex (3,1,8),false,(105803/200000)⟩⟩, ⟨.polynomial 106,[396, 82, 35],⟨areaIndex (4,1,6),true,(57367/200000)⟩⟩,
    ⟨.polynomial 60,[397, 396, 78],⟨areaIndex (4,5,8),false,(551733/1000000)⟩⟩, ⟨.polynomial 60,[398, 83, 397],⟨areaIndex (5,1,8),false,(226243/500000)⟩⟩,
    ⟨.polynomial 61,[26, 83, 79],⟨areaIndex (4,5,1),true,(21313/200000)⟩⟩, ⟨.polynomial 61,[400, 27, 80],⟨areaIndex (4,1,9),true,(97279/250000)⟩⟩,
    ⟨.polynomial 61,[401, 85, 81],⟨areaIndex (4,5,9),false,(5672/15625)⟩⟩, ⟨.polynomial 62,[49, 432, 47],⟨areaIndex (4,5,6),true,(283/800)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(283/800)⟩, ⟨areaIndex (4,5,9),false,(5672/15625)⟩, ⟨areaIndex (4,1,9),true,(97279/250000)⟩,
    ⟨areaIndex (4,5,1),true,(21313/200000)⟩, ⟨areaIndex (5,1,8),false,(226243/500000)⟩, ⟨areaIndex (4,5,8),false,(551733/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(57367/200000)⟩, ⟨areaIndex (3,1,8),false,(105803/200000)⟩, ⟨areaIndex (3,5,9),true,(72219/200000)⟩,
    ⟨areaIndex (3,5,8),false,(546131/1000000)⟩, ⟨areaIndex (3,5,8),true,(103589/250000)⟩, ⟨areaIndex (3,4,8),true,(75919/250000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 63,[30, 430, 424],⟨areaIndex (4,5,8),true,(47041/100000)⟩⟩, ⟨.polynomial 28,[403, 431, 36],⟨areaIndex (4,1,9),false,(463961/1000000)⟩⟩,
    ⟨.polynomial 29,[58, 432, 36],⟨areaIndex (4,6,8),true,(26659/62500)⟩⟩, ⟨.polynomial 30,[30, 433, 422],⟨areaIndex (4,7,8),true,(182103/500000)⟩⟩,
    ⟨.polynomial 31,[53, 430, 47],⟨areaIndex (5,1,8),true,(374441/1000000)⟩⟩, ⟨.polynomial 78,[54, 430, 427],⟨areaIndex (5,1,9),true,(73779/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[25, 454, 24, 405, 404, 403, 402],⟨areaIndex (2,1,9),true,(451463/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[74, 409, 406, 405, 404, 403],⟨areaIndex (1,8,9),false,(246167/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[73, 441, 41, 407, 406, 405, 404],⟨areaIndex (6,7,9),true,(29677/250000)⟩⟩, ⟨.polynomial 0,[426, 460, 15],⟨areaIndex (0,4,6),false,(438631/1000000)⟩⟩,
    ⟨.polynomial 65,[58, 435, 1],⟨areaIndex (5,6,9),true,(153447/500000)⟩⟩, ⟨.polynomial 4,[474, 467, 473, 80, 429],⟨areaIndex (0,2,4),true,(187273/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(187273/1000000)⟩, ⟨areaIndex (5,6,9),true,(153447/500000)⟩, ⟨areaIndex (0,4,6),false,(438631/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(29677/250000)⟩, ⟨areaIndex (1,8,9),false,(246167/1000000)⟩, ⟨areaIndex (2,1,9),true,(451463/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(73779/250000)⟩, ⟨areaIndex (5,1,8),true,(374441/1000000)⟩, ⟨areaIndex (4,7,8),true,(182103/500000)⟩,
    ⟨areaIndex (4,6,8),true,(26659/62500)⟩, ⟨areaIndex (4,1,9),false,(463961/1000000)⟩, ⟨areaIndex (4,5,8),true,(47041/100000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 94,[0, 465, 473, 36, 2],⟨areaIndex (0,2,5),true,(146409/1000000)⟩⟩, ⟨.polynomial 66,[82, 35, 39, 37, 430],⟨areaIndex (0,3,5),true,(15381/50000)⟩⟩,
    ⟨.polynomial 81,[83, 465, 40, 86, 431],⟨areaIndex (0,3,6),true,(11823/100000)⟩⟩, ⟨.polynomial 6,[39, 466, 471, 468, 60],⟨areaIndex (0,4,6),true,(231261/1000000)⟩⟩,
    ⟨.polynomial 89,[479, 26, 2, 465, 427],⟨areaIndex (0,3,8),true,(131063/1000000)⟩⟩, ⟨.polynomial 95,[43, 28, 0, 30, 24],⟨areaIndex (0,3,4),true,(340409/1000000)⟩⟩,
    ⟨.polynomial 7,[37, 29, 467, 31, 25],⟨areaIndex (2,3,4),true,(143977/500000)⟩⟩, ⟨.polynomial 7,[38, 30, 468, 32, 431],⟨areaIndex (3,1,8),true,(327839/1000000)⟩⟩,
    ⟨.polynomial 68,[39, 30, 469, 67, 27],⟨areaIndex (2,3,5),true,(3509/12500)⟩⟩, ⟨.polynomial 96,[75, 57, 463, 61, 30],⟨areaIndex (3,6,7),true,(23171/200000)⟩⟩,
    ⟨.polynomial 107,[10, 22, 6, 39, 47],⟨areaIndex (2,4,6),true,(33321/125000)⟩⟩, ⟨.polynomial 97,[7, 19, 46, 456, 424],⟨areaIndex (0,4,7),true,(41047/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(41047/200000)⟩, ⟨areaIndex (2,4,6),true,(33321/125000)⟩, ⟨areaIndex (3,6,7),true,(23171/200000)⟩,
    ⟨areaIndex (2,3,5),true,(3509/12500)⟩, ⟨areaIndex (3,1,8),true,(327839/1000000)⟩, ⟨areaIndex (2,3,4),true,(143977/500000)⟩,
    ⟨areaIndex (0,3,4),true,(340409/1000000)⟩, ⟨areaIndex (0,3,8),true,(131063/1000000)⟩, ⟨areaIndex (0,4,6),true,(231261/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(11823/100000)⟩, ⟨areaIndex (0,3,5),true,(15381/50000)⟩, ⟨areaIndex (0,2,5),true,(146409/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 42,[5, 454, 40, 467, 430],⟨areaIndex (2,4,9),true,(10431/50000)⟩⟩, ⟨.polynomial 98,[473, 24, 41, 28, 427],⟨areaIndex (2,4,5),true,(511617/1000000)⟩⟩,
    ⟨.polynomial 99,[3, 22, 42, 459, 427],⟨areaIndex (2,4,7),true,(110691/500000)⟩⟩, ⟨.polynomial 100,[14, 27, 480, 1, 52],⟨areaIndex (2,5,6),true,(143999/1000000)⟩⟩,
    ⟨.polynomial 90,[14, 28, 481, 42, 53],⟨areaIndex (3,5,6),true,(230643/1000000)⟩⟩, ⟨.polynomial 101,[15, 24, 51, 39, 443],⟨areaIndex (3,5,1),true,(300441/1000000)⟩⟩,
    ⟨.polynomial 70,[16, 456, 50, 472, 39],⟨areaIndex (0,5,7),true,(148693/1000000)⟩⟩, ⟨.polynomial 71,[10, 457, 46, 473, 40],⟨areaIndex (2,5,7),true,(142587/1000000)⟩⟩,
    ⟨.polynomial 43,[46, 458, 474, 31, 41],⟨areaIndex (4,5,7),true,(172289/1000000)⟩⟩, ⟨.polynomial 72,[3, 459, 475, 28, 42],⟨areaIndex (5,1,7),true,(28731/250000)⟩⟩,
    ⟨.polynomial 108,[5, 459, 476, 23, 63],⟨areaIndex (5,6,7),true,(25357/250000)⟩⟩, ⟨.polynomial 44,[61, 38, 57, 48, 452],⟨areaIndex (3,5,1),true,(7539/25000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(7539/25000)⟩, ⟨areaIndex (5,6,7),true,(25357/250000)⟩, ⟨areaIndex (5,1,7),true,(28731/250000)⟩,
    ⟨areaIndex (4,5,7),true,(172289/1000000)⟩, ⟨areaIndex (2,5,7),true,(142587/1000000)⟩, ⟨areaIndex (0,5,7),true,(148693/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(300441/1000000)⟩, ⟨areaIndex (3,5,6),true,(230643/1000000)⟩, ⟨areaIndex (2,5,6),true,(143999/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(110691/500000)⟩, ⟨areaIndex (2,4,5),true,(511617/1000000)⟩, ⟨areaIndex (2,4,9),true,(10431/50000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 14,[62, 470, 492, 16, 48],⟨areaIndex (0,1,8),true,(93153/200000)⟩⟩, ⟨.polynomial 91,[454, 41, 0, 40, 471],⟨areaIndex (0,5,1),false,(462119/1000000)⟩⟩,
    ⟨.polynomial 45,[479, 472, 18, 44, 50],⟨areaIndex (1,6,8),true,(33961/200000)⟩⟩, ⟨.polynomial 16,[474, 74, 473, 461, 37],⟨areaIndex (1,7,8),true,(174471/1000000)⟩⟩,
    ⟨.polynomial 17,[493, 46, 491, 40, 30],⟨areaIndex (5,1,6),true,(67909/500000)⟩⟩, ⟨.polynomial 103,[13, 482, 487, 12, 62],⟨areaIndex (2,3,6),true,(737/6250)⟩⟩,
    ⟨.polynomial 46,[65, 2, 5, 38, 444],⟨areaIndex (0,7,8),true,(86741/250000)⟩⟩, ⟨.polynomial 47,[59, 3, 61, 39, 445],⟨areaIndex (2,7,8),true,(171887/500000)⟩⟩,
    ⟨.polynomial 73,[55, 468, 54, 474, 49],⟨areaIndex (3,8,9),true,(121031/1000000)⟩⟩, ⟨.polynomial 19,[56, 5, 25, 41, 447],⟨areaIndex (3,7,8),true,(14691/62500)⟩⟩,
    ⟨.polynomial 84,[480, 470, 476, 41, 51],⟨areaIndex (1,8,9),true,(2814/15625)⟩⟩, ⟨.polynomial 48,[44, 7, 43, 8, 449],⟨areaIndex (6,7,8),true,(46451/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(46451/250000)⟩, ⟨areaIndex (1,8,9),true,(2814/15625)⟩, ⟨areaIndex (3,7,8),true,(14691/62500)⟩,
    ⟨areaIndex (3,8,9),true,(121031/1000000)⟩, ⟨areaIndex (2,7,8),true,(171887/500000)⟩, ⟨areaIndex (0,7,8),true,(86741/250000)⟩,
    ⟨areaIndex (2,3,6),true,(737/6250)⟩, ⟨areaIndex (5,1,6),true,(67909/500000)⟩, ⟨areaIndex (1,7,8),true,(174471/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(33961/200000)⟩, ⟨areaIndex (0,5,1),false,(462119/1000000)⟩, ⟨areaIndex (0,1,8),true,(93153/200000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 50,[23, 1, 41, 478, 46],⟨areaIndex (2,8,9),true,(85737/500000)⟩⟩, ⟨.polynomial 51,[492, 473, 57, 479, 442],⟨areaIndex (4,5,9),true,(9023/31250)⟩⟩,
    ⟨.polynomial 51,[443, 51, 493, 474, 480],⟨areaIndex (3,5,9),false,(477903/1000000)⟩⟩, ⟨.polynomial 86,[444, 49, 494, 4, 481],⟨areaIndex (3,1,9),false,(21983/40000)⟩⟩,
    ⟨.polynomial 21,[54, 471, 482, 474, 44],⟨areaIndex (4,7,9),true,(182139/1000000)⟩⟩, ⟨.polynomial 75,[38, 504, 494],⟨areaIndex (0,3,1),true,(30423/100000)⟩⟩,
    ⟨.polynomial 52,[471, 76, 457],⟨areaIndex (0,4,5),false,(344081/500000)⟩⟩, ⟨.polynomial 22,[31, 24, 22],⟨areaIndex (0,4,5),true,(526217/1000000)⟩⟩,
    ⟨.polynomial 23,[509, 507, 15],⟨areaIndex (0,5,1),true,(160909/500000)⟩⟩, ⟨.polynomial 23,[19, 510, 508],⟨areaIndex (5,1,6),false,(276119/1000000)⟩⟩,
    ⟨.polynomial 54,[27, 15, 484],⟨areaIndex (0,5,8),true,(588657/1000000)⟩⟩, ⟨.polynomial 87,[17, 505, 500],⟨areaIndex (2,3,1),true,(3799/12500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(3799/12500)⟩, ⟨areaIndex (0,5,8),true,(588657/1000000)⟩, ⟨areaIndex (5,1,6),false,(276119/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(160909/500000)⟩, ⟨areaIndex (0,4,5),true,(526217/1000000)⟩, ⟨areaIndex (0,4,5),false,(344081/500000)⟩,
    ⟨areaIndex (0,3,1),true,(30423/100000)⟩, ⟨areaIndex (4,7,9),true,(182139/1000000)⟩, ⟨areaIndex (3,1,9),false,(21983/40000)⟩,
    ⟨areaIndex (3,5,9),false,(477903/1000000)⟩, ⟨areaIndex (4,5,9),true,(9023/31250)⟩, ⟨areaIndex (2,8,9),true,(85737/500000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 24,[0, 470, 40],⟨areaIndex (2,1,8),true,(492259/1000000)⟩⟩, ⟨.polynomial 105,[34, 29, 28],⟨areaIndex (2,4,5),true,(268129/500000)⟩⟩,
    ⟨.polynomial 55,[37, 13, 492],⟨areaIndex (2,4,8),true,(236547/500000)⟩⟩, ⟨.polynomial 109,[35, 509, 22],⟨areaIndex (2,5,1),true,(372817/1000000)⟩⟩,
    ⟨.polynomial 56,[32, 20, 490],⟨areaIndex (2,5,8),true,(579361/1000000)⟩⟩, ⟨.polynomial 57,[471, 75, 64],⟨areaIndex (3,4,5),true,(110501/200000)⟩⟩,
    ⟨.polynomial 25,[472, 46, 500],⟨areaIndex (3,4,1),true,(344789/500000)⟩⟩, ⟨.polynomial 93,[510, 15, 65],⟨areaIndex (3,4,1),false,(115067/125000)⟩⟩,
    ⟨.polynomial 77,[511, 23, 498],⟨areaIndex (3,4,8),true,(307031/1000000)⟩⟩, ⟨.polynomial 26,[511, 23, 495],⟨areaIndex (3,5,8),true,(6579/15625)⟩⟩,
    ⟨.polynomial 58,[19, 463, 494],⟨areaIndex (3,5,8),false,(132791/250000)⟩⟩, ⟨.polynomial 58,[1, 464, 495],⟨areaIndex (3,5,9),true,(73559/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(73559/200000)⟩, ⟨areaIndex (3,5,8),false,(132791/250000)⟩, ⟨areaIndex (3,5,8),true,(6579/15625)⟩,
    ⟨areaIndex (3,4,8),true,(307031/1000000)⟩, ⟨areaIndex (3,4,1),false,(115067/125000)⟩, ⟨areaIndex (3,4,1),true,(344789/500000)⟩,
    ⟨areaIndex (3,4,5),true,(110501/200000)⟩, ⟨areaIndex (2,5,8),true,(579361/1000000)⟩, ⟨areaIndex (2,5,1),true,(372817/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(236547/500000)⟩, ⟨areaIndex (2,4,5),true,(268129/500000)⟩, ⟨areaIndex (2,1,8),true,(492259/1000000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 59,[20, 465, 25],⟨areaIndex (3,1,8),false,(25787/50000)⟩⟩, ⟨.polynomial 106,[476, 73, 32],⟨areaIndex (4,1,6),true,(60881/200000)⟩⟩,
    ⟨.polynomial 110,[477, 41, 40],⟨areaIndex (4,1,7),true,(2041/20000)⟩⟩, ⟨.polynomial 60,[478, 477, 70],⟨areaIndex (4,5,8),false,(136023/250000)⟩⟩,
    ⟨.polynomial 60,[479, 75, 478],⟨areaIndex (5,1,8),false,(448123/1000000)⟩⟩, ⟨.polynomial 61,[27, 75, 71],⟨areaIndex (4,5,1),true,(119891/1000000)⟩⟩,
    ⟨.polynomial 61,[481, 28, 72],⟨areaIndex (4,1,9),true,(398689/1000000)⟩⟩, ⟨.polynomial 61,[482, 77, 73],⟨areaIndex (4,5,9),false,(44251/125000)⟩⟩,
    ⟨.polynomial 61,[483, 30, 78],⟨areaIndex (5,1,9),false,(90097/250000)⟩⟩, ⟨.polynomial 62,[48, 514, 46],⟨areaIndex (4,5,6),true,(366717/1000000)⟩⟩,
    ⟨.polynomial 63,[32, 512, 506],⟨areaIndex (4,5,8),true,(29671/62500)⟩⟩, ⟨.polynomial 28,[485, 513, 36],⟨areaIndex (4,1,9),false,(18411/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(18411/40000)⟩, ⟨areaIndex (4,5,8),true,(29671/62500)⟩, ⟨areaIndex (4,5,6),true,(366717/1000000)⟩,
    ⟨areaIndex (5,1,9),false,(90097/250000)⟩, ⟨areaIndex (4,5,9),false,(44251/125000)⟩, ⟨areaIndex (4,1,9),true,(398689/1000000)⟩,
    ⟨areaIndex (4,5,1),true,(119891/1000000)⟩, ⟨areaIndex (5,1,8),false,(448123/1000000)⟩, ⟨areaIndex (4,5,8),false,(136023/250000)⟩,
    ⟨areaIndex (4,1,7),true,(2041/20000)⟩, ⟨areaIndex (4,1,6),true,(60881/200000)⟩, ⟨areaIndex (3,1,8),false,(25787/50000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 28,[486, 5, 514],⟨areaIndex (1,8,9),false,(120841/500000)⟩⟩, ⟨.polynomial 30,[32, 515, 504],⟨areaIndex (4,7,8),true,(368139/1000000)⟩⟩,
    ⟨.polynomial 31,[52, 512, 46],⟨areaIndex (5,1,8),true,(76479/200000)⟩⟩, ⟨.polynomial 78,[6, 512, 509],⟨areaIndex (5,1,7),false,(43597/250000)⟩⟩,
    ⟨.polynomial 78,[54, 513, 510],⟨areaIndex (5,1,9),true,(75231/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[67, 522, 41, 488, 487, 486, 485],⟨areaIndex (6,7,9),true,(124543/1000000)⟩⟩,
    ⟨.polynomial 0,[507, 541, 16],⟨areaIndex (0,4,6),false,(421061/1000000)⟩⟩, ⟨.polynomial 65,[56, 516, 1],⟨areaIndex (5,6,9),true,(318971/1000000)⟩⟩,
    ⟨.polynomial 4,[555, 548, 554, 74, 510],⟨areaIndex (0,2,4),true,(95403/500000)⟩⟩, ⟨.polynomial 94,[0, 546, 554, 37, 2],⟨areaIndex (0,2,5),true,(158369/1000000)⟩⟩,
    ⟨.polynomial 66,[76, 37, 40, 38, 511],⟨areaIndex (0,3,5),true,(164723/500000)⟩⟩, ⟨.polynomial 67,[0, 546, 41, 548, 57],⟨areaIndex (0,3,6),true,(5101/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(5101/40000)⟩, ⟨areaIndex (0,3,5),true,(164723/500000)⟩, ⟨areaIndex (0,2,5),true,(158369/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(95403/500000)⟩, ⟨areaIndex (5,6,9),true,(318971/1000000)⟩, ⟨areaIndex (0,4,6),false,(421061/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(124543/1000000)⟩, ⟨areaIndex (5,1,9),true,(75231/250000)⟩, ⟨areaIndex (5,1,7),false,(43597/250000)⟩,
    ⟨areaIndex (5,1,8),true,(76479/200000)⟩, ⟨areaIndex (4,7,8),true,(368139/1000000)⟩, ⟨areaIndex (1,8,9),false,(120841/500000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 6,[40, 547, 552, 549, 58],⟨areaIndex (0,4,6),true,(61391/250000)⟩⟩, ⟨.polynomial 89,[560, 27, 2, 546, 508],⟨areaIndex (0,3,8),true,(136241/1000000)⟩⟩,
    ⟨.polynomial 95,[44, 29, 0, 31, 25],⟨areaIndex (0,3,4),true,(363277/1000000)⟩⟩, ⟨.polynomial 7,[39, 30, 548, 32, 26],⟨areaIndex (2,3,4),true,(305277/1000000)⟩⟩,
    ⟨.polynomial 7,[40, 31, 549, 33, 512],⟨areaIndex (3,1,8),true,(338839/1000000)⟩⟩, ⟨.polynomial 68,[41, 31, 550, 65, 28],⟨areaIndex (2,3,5),true,(151251/500000)⟩⟩,
    ⟨.polynomial 107,[9, 20, 5, 40, 47],⟨areaIndex (2,4,6),true,(293037/1000000)⟩⟩, ⟨.polynomial 39,[4, 537, 559, 34, 35],⟨areaIndex (0,4,8),true,(10107/20000)⟩⟩,
    ⟨.polynomial 40,[5, 534, 0, 547, 510],⟨areaIndex (0,4,9),true,(243129/1000000)⟩⟩, ⟨.polynomial 69,[561, 535, 0, 539, 21],⟨areaIndex (0,4,8),true,(506813/1000000)⟩⟩,
    ⟨.polynomial 97,[9, 20, 0, 539, 507],⟨areaIndex (0,4,7),true,(218073/1000000)⟩⟩, ⟨.polynomial 42,[7, 537, 44, 550, 513],⟨areaIndex (2,4,9),true,(108933/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(108933/500000)⟩, ⟨areaIndex (0,4,7),true,(218073/1000000)⟩, ⟨areaIndex (0,4,8),true,(506813/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(243129/1000000)⟩, ⟨areaIndex (0,4,8),true,(10107/20000)⟩, ⟨areaIndex (2,4,6),true,(293037/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(151251/500000)⟩, ⟨areaIndex (3,1,8),true,(338839/1000000)⟩, ⟨areaIndex (2,3,4),true,(305277/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(363277/1000000)⟩, ⟨areaIndex (0,3,8),true,(136241/1000000)⟩, ⟨areaIndex (0,4,6),true,(61391/250000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 99,[5, 22, 45, 541, 509],⟨areaIndex (2,4,7),true,(240811/1000000)⟩⟩, ⟨.polynomial 100,[15, 27, 562, 47, 54],⟨areaIndex (2,5,6),true,(31373/200000)⟩⟩,
    ⟨.polynomial 90,[15, 28, 563, 44, 55],⟨areaIndex (3,5,6),true,(125113/500000)⟩⟩, ⟨.polynomial 101,[16, 24, 54, 41, 525],⟨areaIndex (3,5,1),true,(159739/500000)⟩⟩,
    ⟨.polynomial 70,[17, 538, 53, 554, 41],⟨areaIndex (0,5,7),true,(40187/250000)⟩⟩, ⟨.polynomial 71,[11, 539, 48, 555, 42],⟨areaIndex (2,5,7),true,(77201/500000)⟩⟩,
    ⟨.polynomial 111,[50, 31, 49, 36, 37],⟨areaIndex (2,4,5),true,(13749/25000)⟩⟩, ⟨.polynomial 43,[49, 541, 557, 32, 44],⟨areaIndex (4,5,7),true,(11241/62500)⟩⟩,
    ⟨.polynomial 72,[4, 542, 558, 29, 45],⟨areaIndex (5,1,7),true,(15361/125000)⟩⟩, ⟨.polynomial 108,[6, 542, 559, 25, 66],⟨areaIndex (5,6,7),true,(22153/200000)⟩⟩,
    ⟨.polynomial 112,[580, 44, 574, 564, 527],⟨areaIndex (0,1,6),true,(18751/200000)⟩⟩, ⟨.polynomial 14,[65, 553, 575, 18, 51],⟨areaIndex (0,1,8),true,(96963/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(96963/200000)⟩, ⟨areaIndex (0,1,6),true,(18751/200000)⟩, ⟨areaIndex (5,6,7),true,(22153/200000)⟩,
    ⟨areaIndex (5,1,7),true,(15361/125000)⟩, ⟨areaIndex (4,5,7),true,(11241/62500)⟩, ⟨areaIndex (2,4,5),true,(13749/25000)⟩,
    ⟨areaIndex (2,5,7),true,(77201/500000)⟩, ⟨areaIndex (0,5,7),true,(40187/250000)⟩, ⟨areaIndex (3,5,1),true,(159739/500000)⟩,
    ⟨areaIndex (3,5,6),true,(125113/500000)⟩, ⟨areaIndex (2,5,6),true,(31373/200000)⟩, ⟨areaIndex (2,4,7),true,(240811/1000000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 91,[537, 43, 0, 42, 554],⟨areaIndex (0,5,1),false,(444739/1000000)⟩⟩, ⟨.polynomial 113,[57, 74, 60, 32, 44],⟨areaIndex (2,1,9),true,(480393/1000000)⟩⟩,
    ⟨.polynomial 16,[47, 75, 556, 544, 38],⟨areaIndex (1,7,8),true,(90077/500000)⟩⟩, ⟨.polynomial 17,[576, 49, 4, 41, 32],⟨areaIndex (5,1,6),true,(18611/125000)⟩⟩,
    ⟨.polynomial 103,[14, 565, 570, 13, 66],⟨areaIndex (2,3,6),true,(17139/125000)⟩⟩, ⟨.polynomial 46,[19, 2, 5, 39, 527],⟨areaIndex (0,7,8),true,(91967/250000)⟩⟩,
    ⟨.polynomial 47,[63, 3, 65, 40, 528],⟨areaIndex (2,7,8),true,(363321/1000000)⟩⟩, ⟨.polynomial 73,[58, 551, 57, 557, 51],⟨areaIndex (3,8,9),true,(124449/1000000)⟩⟩,
    ⟨.polynomial 19,[59, 5, 27, 42, 530],⟨areaIndex (3,7,8),true,(245513/1000000)⟩⟩, ⟨.polynomial 84,[563, 553, 559, 42, 53],⟨areaIndex (1,8,9),true,(11499/62500)⟩⟩,
    ⟨.polynomial 50,[22, 0, 8, 560, 46],⟨areaIndex (2,8,9),true,(184151/1000000)⟩⟩, ⟨.polynomial 51,[574, 555, 59, 561, 524],⟨areaIndex (4,5,9),true,(73249/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(73249/250000)⟩, ⟨areaIndex (2,8,9),true,(184151/1000000)⟩, ⟨areaIndex (1,8,9),true,(11499/62500)⟩,
    ⟨areaIndex (3,7,8),true,(245513/1000000)⟩, ⟨areaIndex (3,8,9),true,(124449/1000000)⟩, ⟨areaIndex (2,7,8),true,(363321/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(91967/250000)⟩, ⟨areaIndex (2,3,6),true,(17139/125000)⟩, ⟨areaIndex (5,1,6),true,(18611/125000)⟩,
    ⟨areaIndex (1,7,8),true,(90077/500000)⟩, ⟨areaIndex (2,1,9),true,(480393/1000000)⟩, ⟨areaIndex (0,5,1),false,(444739/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 51,[525, 52, 575, 556, 562],⟨areaIndex (3,5,9),false,(463749/1000000)⟩⟩, ⟨.polynomial 86,[526, 49, 576, 3, 563],⟨areaIndex (3,1,9),false,(53989/100000)⟩⟩,
    ⟨.polynomial 21,[55, 553, 564, 556, 49],⟨areaIndex (4,7,9),true,(189203/1000000)⟩⟩, ⟨.polynomial 75,[39, 16, 576],⟨areaIndex (0,3,1),true,(7857/25000)⟩⟩,
    ⟨.polynomial 52,[553, 79, 539],⟨areaIndex (0,4,5),false,(68181/100000)⟩⟩, ⟨.polynomial 22,[30, 24, 21],⟨areaIndex (0,4,5),true,(558677/1000000)⟩⟩,
    ⟨.polynomial 23,[591, 19, 14],⟨areaIndex (0,5,1),true,(335643/1000000)⟩⟩, ⟨.polynomial 23,[18, 592, 20],⟨areaIndex (5,1,6),false,(4031/15625)⟩⟩,
    ⟨.polynomial 54,[27, 14, 566],⟨areaIndex (0,5,8),true,(38851/62500)⟩⟩, ⟨.polynomial 87,[16, 587, 582],⟨areaIndex (2,3,1),true,(40389/125000)⟩⟩,
    ⟨.polynomial 114,[551, 78, 545],⟨areaIndex (2,4,5),false,(802701/1000000)⟩⟩, ⟨.polynomial 114,[28, 79, 546],⟨areaIndex (2,4,1),true,(368807/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,1),true,(368807/500000)⟩, ⟨areaIndex (2,4,5),false,(802701/1000000)⟩, ⟨areaIndex (2,3,1),true,(40389/125000)⟩,
    ⟨areaIndex (0,5,8),true,(38851/62500)⟩, ⟨areaIndex (5,1,6),false,(4031/15625)⟩, ⟨areaIndex (0,5,1),true,(335643/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(558677/1000000)⟩, ⟨areaIndex (0,4,5),false,(68181/100000)⟩, ⟨areaIndex (0,3,1),true,(7857/25000)⟩,
    ⟨areaIndex (4,7,9),true,(189203/1000000)⟩, ⟨areaIndex (3,1,9),false,(53989/100000)⟩, ⟨areaIndex (3,5,9),false,(463749/1000000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 105,[35, 30, 28],⟨areaIndex (2,4,5),true,(575069/1000000)⟩⟩, ⟨.polynomial 55,[37, 14, 575],⟨areaIndex (2,4,8),true,(495017/1000000)⟩⟩,
    ⟨.polynomial 109,[36, 592, 22],⟨areaIndex (2,5,1),true,(398753/1000000)⟩⟩, ⟨.polynomial 115,[0, 33, 59],⟨areaIndex (2,1,7),true,(378767/1000000)⟩⟩,
    ⟨.polynomial 56,[34, 21, 574],⟨areaIndex (2,5,8),true,(610723/1000000)⟩⟩, ⟨.polynomial 57,[555, 79, 66],⟨areaIndex (3,4,5),true,(563531/1000000)⟩⟩,
    ⟨.polynomial 116,[593, 17, 70],⟨areaIndex (3,4,5),false,(724757/1000000)⟩⟩, ⟨.polynomial 25,[557, 50, 585],⟨areaIndex (3,4,1),true,(350289/500000)⟩⟩,
    ⟨.polynomial 93,[595, 18, 68],⟨areaIndex (3,4,1),false,(181433/200000)⟩⟩, ⟨.polynomial 77,[596, 25, 583],⟨areaIndex (3,4,8),true,(310449/1000000)⟩⟩,
    ⟨.polynomial 26,[596, 25, 580],⟨areaIndex (3,5,8),true,(431513/1000000)⟩⟩, ⟨.polynomial 117,[597, 22, 580],⟨areaIndex (3,7,9),false,(277749/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(277749/1000000)⟩, ⟨areaIndex (3,5,8),true,(431513/1000000)⟩, ⟨areaIndex (3,4,8),true,(310449/1000000)⟩,
    ⟨areaIndex (3,4,1),false,(181433/200000)⟩, ⟨areaIndex (3,4,1),true,(350289/500000)⟩, ⟨areaIndex (3,4,5),false,(724757/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(563531/1000000)⟩, ⟨areaIndex (2,5,8),true,(610723/1000000)⟩, ⟨areaIndex (2,1,7),true,(378767/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(398753/1000000)⟩, ⟨areaIndex (2,4,8),true,(495017/1000000)⟩, ⟨areaIndex (2,4,5),true,(575069/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 58,[23, 549, 580],⟨areaIndex (3,5,8),false,(51701/100000)⟩⟩, ⟨.polynomial 58,[2, 550, 581],⟨areaIndex (3,5,9),true,(94563/250000)⟩⟩,
    ⟨.polynomial 59,[24, 551, 28],⟨areaIndex (3,1,8),false,(502167/1000000)⟩⟩, ⟨.polynomial 118,[3, 552, 578],⟨areaIndex (3,7,8),false,(33101/100000)⟩⟩,
    ⟨.polynomial 106,[563, 78, 36],⟨areaIndex (4,1,6),true,(165221/500000)⟩⟩, ⟨.polynomial 110,[564, 45, 44],⟨areaIndex (4,1,7),true,(117581/1000000)⟩⟩,
    ⟨.polynomial 60,[565, 564, 75],⟨areaIndex (4,5,8),false,(268069/500000)⟩⟩, ⟨.polynomial 60,[566, 80, 565],⟨areaIndex (5,1,8),false,(443797/1000000)⟩⟩,
    ⟨.polynomial 61,[32, 80, 75],⟨areaIndex (4,5,1),true,(26729/200000)⟩⟩, ⟨.polynomial 61,[568, 33, 76],⟨areaIndex (4,1,9),true,(408757/1000000)⟩⟩,
    ⟨.polynomial 61,[569, 82, 77],⟨areaIndex (4,5,9),false,(172257/500000)⟩⟩, ⟨.polynomial 61,[570, 35, 83],⟨areaIndex (5,1,9),false,(176221/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,1,9),false,(176221/500000)⟩, ⟨areaIndex (4,5,9),false,(172257/500000)⟩, ⟨areaIndex (4,1,9),true,(408757/1000000)⟩,
    ⟨areaIndex (4,5,1),true,(26729/200000)⟩, ⟨areaIndex (5,1,8),false,(443797/1000000)⟩, ⟨areaIndex (4,5,8),false,(268069/500000)⟩,
    ⟨areaIndex (4,1,7),true,(117581/1000000)⟩, ⟨areaIndex (4,1,6),true,(165221/500000)⟩, ⟨areaIndex (3,7,8),false,(33101/100000)⟩,
    ⟨areaIndex (3,1,8),false,(502167/1000000)⟩, ⟨areaIndex (3,5,9),true,(94563/250000)⟩, ⟨areaIndex (3,5,8),false,(51701/100000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 62,[52, 601, 50],⟨areaIndex (4,5,6),true,(383621/1000000)⟩⟩, ⟨.polynomial 63,[37, 599, 593],⟨areaIndex (4,5,8),true,(119749/250000)⟩⟩,
    ⟨.polynomial 28,[572, 600, 40],⟨areaIndex (4,1,9),false,(456387/1000000)⟩⟩, ⟨.polynomial 28,[573, 5, 601],⟨areaIndex (1,8,9),false,(115807/500000)⟩⟩,
    ⟨.polynomial 30,[37, 602, 591],⟨areaIndex (4,7,8),true,(375203/1000000)⟩⟩, ⟨.polynomial 31,[56, 599, 50],⟨areaIndex (5,1,8),true,(198021/500000)⟩⟩,
    ⟨.polynomial 31,[57, 10, 600],⟨areaIndex (1,7,8),false,(227909/1000000)⟩⟩, ⟨.polynomial 78,[7, 600, 597],⟨areaIndex (5,1,7),false,(83221/500000)⟩⟩,
    ⟨.polynomial 78,[59, 601, 598],⟨areaIndex (5,1,9),true,(38611/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[77, 31, 576, 575, 574, 573],⟨areaIndex (2,4,9),true,(109131/500000)⟩⟩,
    ⟨.polynomial 0,[595, 59, 17],⟨areaIndex (0,4,6),false,(394269/1000000)⟩⟩, ⟨.polynomial 119,[588, 625, 18],⟨areaIndex (2,4,6),false,(283457/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,4,6),false,(283457/500000)⟩, ⟨areaIndex (0,4,6),false,(394269/1000000)⟩, ⟨areaIndex (2,4,9),true,(109131/500000)⟩,
    ⟨areaIndex (5,1,9),true,(38611/125000)⟩, ⟨areaIndex (5,1,7),false,(83221/500000)⟩, ⟨areaIndex (1,7,8),false,(227909/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(198021/500000)⟩, ⟨areaIndex (4,7,8),true,(375203/1000000)⟩, ⟨areaIndex (1,8,9),false,(115807/500000)⟩,
    ⟨areaIndex (4,1,9),false,(456387/1000000)⟩, ⟨areaIndex (4,5,8),true,(119749/250000)⟩, ⟨areaIndex (4,5,6),true,(383621/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 64,[2, 49, 610],⟨areaIndex (2,4,8),true,(495413/1000000)⟩⟩, ⟨.polynomial 120,[10, 19, 603],⟨areaIndex (4,7,9),false,(122903/500000)⟩⟩,
    ⟨.polynomial 4,[645, 638, 644, 83, 600],⟨areaIndex (0,2,4),true,(7801/40000)⟩⟩, ⟨.polynomial 94,[0, 636, 644, 45, 4],⟨areaIndex (0,2,5),true,(88891/500000)⟩⟩,
    ⟨.polynomial 66,[85, 45, 48, 46, 601],⟨areaIndex (0,3,5),true,(727/2000)⟩⟩, ⟨.polynomial 6,[47, 66, 641, 638, 64],⟨areaIndex (0,4,6),true,(262897/1000000)⟩⟩,
    ⟨.polynomial 121,[649, 41, 2, 86, 597],⟨areaIndex (0,2,4),true,(105167/500000)⟩⟩, ⟨.polynomial 89,[650, 32, 2, 636, 598],⟨areaIndex (0,3,8),true,(72161/500000)⟩⟩,
    ⟨.polynomial 95,[52, 34, 0, 36, 29],⟨areaIndex (0,3,4),true,(197819/500000)⟩⟩, ⟨.polynomial 7,[47, 35, 638, 37, 30],⟨areaIndex (2,3,4),true,(329499/1000000)⟩⟩,
    ⟨.polynomial 7,[48, 36, 639, 38, 602],⟨areaIndex (3,1,8),true,(178049/500000)⟩⟩, ⟨.polynomial 68,[49, 36, 640, 79, 32],⟨areaIndex (2,3,5),true,(336817/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(336817/1000000)⟩, ⟨areaIndex (3,1,8),true,(178049/500000)⟩, ⟨areaIndex (2,3,4),true,(329499/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(197819/500000)⟩, ⟨areaIndex (0,3,8),true,(72161/500000)⟩, ⟨areaIndex (0,2,4),true,(105167/500000)⟩,
    ⟨areaIndex (0,4,6),true,(262897/1000000)⟩, ⟨areaIndex (0,3,5),true,(727/2000)⟩, ⟨areaIndex (0,2,5),true,(88891/500000)⟩,
    ⟨areaIndex (0,2,4),true,(7801/40000)⟩, ⟨areaIndex (4,7,9),false,(122903/500000)⟩, ⟨areaIndex (2,4,8),true,(495413/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 107,[5, 23, 6, 47, 55],⟨areaIndex (2,4,6),true,(340083/1000000)⟩⟩, ⟨.polynomial 122,[6, 20, 86, 12, 609],⟨areaIndex (2,4,7),true,(128851/500000)⟩⟩,
    ⟨.polynomial 39,[5, 628, 650, 40, 41],⟨areaIndex (0,4,8),true,(540171/1000000)⟩⟩, ⟨.polynomial 97,[9, 22, 0, 628, 596],⟨areaIndex (0,4,7),true,(118027/500000)⟩⟩,
    ⟨.polynomial 10,[6, 630, 52, 42, 43],⟨areaIndex (2,4,8),true,(252249/500000)⟩⟩, ⟨.polynomial 123,[7, 24, 3, 43, 605],⟨areaIndex (3,4,7),true,(313167/1000000)⟩⟩,
    ⟨.polynomial 42,[8, 628, 1, 641, 604],⟨areaIndex (2,4,9),true,(58359/250000)⟩⟩, ⟨.polynomial 124,[55, 629, 0, 633, 28],⟨areaIndex (2,4,8),true,(252639/500000)⟩⟩,
    ⟨.polynomial 99,[7, 27, 0, 633, 601],⟨areaIndex (2,4,7),true,(69207/250000)⟩⟩, ⟨.polynomial 100,[17, 32, 654, 56, 64],⟨areaIndex (2,5,6),true,(178469/1000000)⟩⟩,
    ⟨.polynomial 101,[17, 28, 63, 47, 616],⟨areaIndex (3,5,1),true,(352849/1000000)⟩⟩, ⟨.polynomial 70,[18, 629, 62, 645, 46],⟨areaIndex (0,5,7),true,(177203/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(177203/1000000)⟩, ⟨areaIndex (3,5,1),true,(352849/1000000)⟩, ⟨areaIndex (2,5,6),true,(178469/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(69207/250000)⟩, ⟨areaIndex (2,4,8),true,(252639/500000)⟩, ⟨areaIndex (2,4,9),true,(58359/250000)⟩,
    ⟨areaIndex (3,4,7),true,(313167/1000000)⟩, ⟨areaIndex (2,4,8),true,(252249/500000)⟩, ⟨areaIndex (0,4,7),true,(118027/500000)⟩,
    ⟨areaIndex (0,4,8),true,(540171/1000000)⟩, ⟨areaIndex (2,4,7),true,(128851/500000)⟩, ⟨areaIndex (2,4,6),true,(340083/1000000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 125,[12, 35, 2, 54, 61],⟨areaIndex (3,5,6),true,(143131/500000)⟩⟩, ⟨.polynomial 71,[13, 631, 56, 647, 48],⟨areaIndex (2,5,7),true,(170443/1000000)⟩⟩,
    ⟨.polynomial 126,[1, 36, 51, 37, 55],⟨areaIndex (5,6,8),true,(104399/250000)⟩⟩, ⟨.polynomial 72,[4, 633, 649, 33, 50],⟨areaIndex (5,1,7),true,(13471/100000)⟩⟩,
    ⟨.polynomial 102,[3, 634, 650, 1, 51],⟨areaIndex (5,6,7),true,(12661/100000)⟩⟩, ⟨.polynomial 14,[73, 643, 665, 18, 56],⟨areaIndex (0,1,8),true,(512853/1000000)⟩⟩,
    ⟨.polynomial 91,[627, 46, 0, 45, 644],⟨areaIndex (0,5,1),false,(424629/1000000)⟩⟩, ⟨.polynomial 16,[49, 81, 645, 633, 40],⟨areaIndex (1,7,8),true,(9441/50000)⟩⟩,
    ⟨.polynomial 127,[673, 51, 26, 658, 32],⟨areaIndex (0,1,6),true,(48667/500000)⟩⟩, ⟨.polynomial 17,[666, 52, 0, 44, 34],⟨areaIndex (5,1,6),true,(172649/1000000)⟩⟩,
    ⟨.polynomial 103,[12, 655, 660, 9, 74],⟨areaIndex (2,3,6),true,(167529/1000000)⟩⟩, ⟨.polynomial 128,[9, 3, 67, 641, 39],⟨areaIndex (2,7,8),true,(101249/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101249/250000)⟩, ⟨areaIndex (2,3,6),true,(167529/1000000)⟩, ⟨areaIndex (5,1,6),true,(172649/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(48667/500000)⟩, ⟨areaIndex (1,7,8),true,(9441/50000)⟩, ⟨areaIndex (0,5,1),false,(424629/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(512853/1000000)⟩, ⟨areaIndex (5,6,7),true,(12661/100000)⟩, ⟨areaIndex (5,1,7),true,(13471/100000)⟩,
    ⟨areaIndex (5,6,8),true,(104399/250000)⟩, ⟨areaIndex (2,5,7),true,(170443/1000000)⟩, ⟨areaIndex (3,5,6),true,(143131/500000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 129,[68, 635, 0, 638, 41],⟨areaIndex (2,7,9),true,(15991/50000)⟩⟩, ⟨.polynomial 130,[19, 643, 659, 44, 57],⟨areaIndex (4,5,7),true,(193403/1000000)⟩⟩,
    ⟨.polynomial 18,[626, 59, 667, 652, 64],⟨areaIndex (2,1,8),false,(84389/100000)⟩⟩, ⟨.polynomial 73,[65, 643, 64, 649, 56],⟨areaIndex (3,8,9),true,(64351/500000)⟩⟩,
    ⟨.polynomial 84,[654, 644, 650, 46, 57],⟨areaIndex (1,8,9),true,(189081/1000000)⟩⟩, ⟨.polynomial 131,[22, 640, 4, 651, 39],⟨areaIndex (2,8,9),true,(104661/500000)⟩⟩,
    ⟨.polynomial 51,[665, 646, 64, 652, 615],⟨areaIndex (4,5,9),true,(59929/200000)⟩⟩, ⟨.polynomial 86,[616, 52, 666, 2, 653],⟨areaIndex (3,1,9),false,(528679/1000000)⟩⟩,
    ⟨.polynomial 132,[58, 648, 654, 47, 57],⟨areaIndex (1,8,9),true,(7749/40000)⟩⟩, ⟨.polynomial 21,[59, 644, 655, 647, 53],⟨areaIndex (4,7,9),true,(20147/100000)⟩⟩,
    ⟨.polynomial 21,[44, 54, 656, 648, 60],⟨areaIndex (7,8,9),false,(59061/500000)⟩⟩, ⟨.polynomial 52,[644, 88, 630],⟨areaIndex (0,4,5),false,(133597/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(133597/200000)⟩, ⟨areaIndex (7,8,9),false,(59061/500000)⟩, ⟨areaIndex (4,7,9),true,(20147/100000)⟩,
    ⟨areaIndex (1,8,9),true,(7749/40000)⟩, ⟨areaIndex (3,1,9),false,(528679/1000000)⟩, ⟨areaIndex (4,5,9),true,(59929/200000)⟩,
    ⟨areaIndex (2,8,9),true,(104661/500000)⟩, ⟨areaIndex (1,8,9),true,(189081/1000000)⟩, ⟨areaIndex (3,8,9),true,(64351/500000)⟩,
    ⟨areaIndex (2,1,8),false,(84389/100000)⟩, ⟨areaIndex (4,5,7),true,(193403/1000000)⟩, ⟨areaIndex (2,7,9),true,(15991/50000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 22,[32, 24, 10],⟨areaIndex (0,4,5),true,(30333/50000)⟩⟩, ⟨.polynomial 23,[682, 16, 15],⟨areaIndex (0,5,1),true,(362983/1000000)⟩⟩,
    ⟨.polynomial 133,[0, 26, 54],⟨areaIndex (0,1,7),true,(23359/62500)⟩⟩, ⟨.polynomial 87,[16, 677, 672],⟨areaIndex (2,3,1),true,(353529/1000000)⟩⟩,
    ⟨.polynomial 114,[641, 85, 635],⟨areaIndex (2,4,5),false,(155353/200000)⟩⟩, ⟨.polynomial 105,[32, 27, 15],⟨areaIndex (2,4,5),true,(320337/500000)⟩⟩,
    ⟨.polynomial 55,[35, 12, 664],⟨areaIndex (2,4,8),true,(267879/500000)⟩⟩, ⟨.polynomial 109,[33, 681, 21],⟨areaIndex (2,5,1),true,(222059/500000)⟩⟩,
    ⟨.polynomial 134,[0, 17, 72],⟨areaIndex (2,5,8),false,(843569/1000000)⟩⟩, ⟨.polynomial 135,[20, 15, 10],⟨areaIndex (2,7,8),true,(20551/50000)⟩⟩,
    ⟨.polynomial 136,[40, 680, 20],⟨areaIndex (3,4,5),true,(59957/100000)⟩⟩, ⟨.polynomial 93,[682, 15, 68],⟨areaIndex (3,4,1),false,(446033/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,4,1),false,(446033/500000)⟩, ⟨areaIndex (3,4,5),true,(59957/100000)⟩, ⟨areaIndex (2,7,8),true,(20551/50000)⟩,
    ⟨areaIndex (2,5,8),false,(843569/1000000)⟩, ⟨areaIndex (2,5,1),true,(222059/500000)⟩, ⟨areaIndex (2,4,8),true,(267879/500000)⟩,
    ⟨areaIndex (2,4,5),true,(320337/500000)⟩, ⟨areaIndex (2,4,5),false,(155353/200000)⟩, ⟨areaIndex (2,3,1),true,(353529/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(23359/62500)⟩, ⟨areaIndex (0,5,1),true,(362983/1000000)⟩, ⟨areaIndex (0,4,5),true,(30333/50000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 77,[683, 20, 670],⟨areaIndex (3,4,8),true,(157351/500000)⟩⟩, ⟨.polynomial 137,[38, 683, 65],⟨areaIndex (3,1,7),true,(279407/1000000)⟩⟩,
    ⟨.polynomial 59,[18, 635, 17],⟨areaIndex (3,1,8),false,(96243/200000)⟩⟩, ⟨.polynomial 106,[646, 74, 29],⟨areaIndex (4,1,6),true,(371107/1000000)⟩⟩,
    ⟨.polynomial 110,[647, 26, 36],⟨areaIndex (4,1,7),true,(2859/20000)⟩⟩, ⟨.polynomial 62,[27, 678, 36],⟨areaIndex (4,5,6),true,(413013/1000000)⟩⟩,
    ⟨.polynomial 63,[23, 676, 670],⟨areaIndex (4,5,8),true,(97129/200000)⟩⟩, ⟨.polynomial 138,[2, 21, 669],⟨areaIndex (4,1,9),true,(21871/50000)⟩⟩,
    ⟨.polynomial 28,[0, 678, 23],⟨areaIndex (4,1,8),true,(144829/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[59, 14, 648, 647, 646, 645],⟨areaIndex (2,4,9),true,(235979/1000000)⟩⟩,
    ⟨.polynomial 0,[667, 37, 6],⟨areaIndex (0,4,6),false,(14001/40000)⟩⟩, ⟨.polynomial 139,[55, 20, 6],⟨areaIndex (0,4,1),true,(188187/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(188187/250000)⟩, ⟨areaIndex (0,4,6),false,(14001/40000)⟩, ⟨areaIndex (2,4,9),true,(235979/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(144829/200000)⟩, ⟨areaIndex (4,1,9),true,(21871/50000)⟩, ⟨areaIndex (4,5,8),true,(97129/200000)⟩,
    ⟨areaIndex (4,5,6),true,(413013/1000000)⟩, ⟨areaIndex (4,1,7),true,(2859/20000)⟩, ⟨areaIndex (4,1,6),true,(371107/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(96243/200000)⟩, ⟨areaIndex (3,1,7),true,(279407/1000000)⟩, ⟨areaIndex (3,4,8),true,(157351/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 64,[2, 30, 682],⟨areaIndex (2,4,8),true,(538301/1000000)⟩⟩, ⟨.polynomial 140,[47, 15, 679],⟨areaIndex (2,5,8),true,(674463/1000000)⟩⟩,
    ⟨.polynomial 141,[56, 12, 9],⟨areaIndex (3,4,1),true,(183881/250000)⟩⟩, ⟨.polynomial 4,[718, 3, 717, 66, 673],⟨areaIndex (0,2,4),true,(211831/1000000)⟩⟩,
    ⟨.polynomial 94,[0, 709, 717, 27, 5],⟨areaIndex (0,2,5),true,(217469/1000000)⟩⟩, ⟨.polynomial 6,[28, 44, 5, 710, 46],⟨areaIndex (0,4,6),true,(151961/500000)⟩⟩,
    ⟨.polynomial 142,[721, 4, 1, 707, 669],⟨areaIndex (0,2,8),true,(40479/250000)⟩⟩, ⟨.polynomial 143,[2, 6, 0, 25, 22],⟨areaIndex (0,2,4),true,(16359/62500)⟩⟩,
    ⟨.polynomial 7,[28, 19, 709, 5, 17],⟨areaIndex (2,3,4),true,(186673/500000)⟩⟩, ⟨.polynomial 144,[1, 22, 32, 0, 28],⟨areaIndex (0,3,4),true,(493621/1000000)⟩⟩,
    ⟨.polynomial 39,[0, 13, 10, 21, 22],⟨areaIndex (0,4,8),true,(41641/62500)⟩⟩, ⟨.polynomial 145,[5, 16, 0, 17, 664],⟨areaIndex (0,4,5),true,(670337/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(670337/1000000)⟩, ⟨areaIndex (0,4,8),true,(41641/62500)⟩, ⟨areaIndex (0,3,4),true,(493621/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(186673/500000)⟩, ⟨areaIndex (0,2,4),true,(16359/62500)⟩, ⟨areaIndex (0,2,8),true,(40479/250000)⟩,
    ⟨areaIndex (0,4,6),true,(151961/500000)⟩, ⟨areaIndex (0,2,5),true,(217469/1000000)⟩, ⟨areaIndex (0,2,4),true,(211831/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(183881/250000)⟩, ⟨areaIndex (2,5,8),true,(674463/1000000)⟩, ⟨areaIndex (2,4,8),true,(538301/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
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
  exact false_of_endpoints (l := 0) (u := 36)
    (index := areaIndex (0,4,5)) (low := (670337/1000000)) (high := (133597/200000)) hb54
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpmpmpm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
