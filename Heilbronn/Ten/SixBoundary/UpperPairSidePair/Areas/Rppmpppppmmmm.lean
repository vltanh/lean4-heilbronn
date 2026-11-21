module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmpppppmmmm

/-! Scalar-area row `rppmpppppmmmm` of the six-contact IIRR proof. -/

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


namespace rppmpppppmmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(279/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,4) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,8) 9)

def clause0 : Clause := [(rel0.index facts false).getD []]

def rel1 : Relation := (.fan (0,4,9) 7)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,5,1) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,1,8) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (4,6,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,4,7,8,9⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨1,4,5,7,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨6,0,5,1,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨7,0,4,1,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.quad (3,8,9,5) [7] false)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.quad (3,8,9,6) [7] false)

def clause20 : Clause := [(rel20.index facts true).getD []]

def terms21 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply signed_clause hs terms21 _ (by decide +kernel)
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
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms22 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply signed_clause hs terms22 _ (by decide +kernel)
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
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel23 : Relation := (.fan (0,4,8) 7)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.fan (0,1,8) 7)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.fan (0,6,8) 7)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.fan (3,4,8) 9)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.fan (4,5,8) 9)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.fan (4,7,8) 9)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.fan (5,1,8) 6)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨1,0,5,6,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨6,0,4,5,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.fan (3,5,8) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,6,8) 7)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.plucker ⟨0,4,5,1,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.plucker ⟨0,4,6,7,9⟩)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.plucker ⟨5,0,1,6,8⟩)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def terms48 : SignedPoly := [(3,[(5,8,3)]), (5,[(5,8,4)]), (-11,[(5,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply signed_clause hs terms48 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).2
  change 11*sarea (W 5) (W 8) (W 9) ≤ max (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + max (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + max (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel49 : Relation := (.fan (0,6,9) 7)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.fan (0,1,9) 7)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨0,4,1,7,9⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.fan (0,5,8) 7)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨0,2,4,7,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨7,0,3,5,1⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (0,2,4) 7)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.fan (3,1,8) 7)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨0,2,3,5,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨8,0,5,6,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨0,4,6,7,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨4,0,1,8,9⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨8,0,4,5,6⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨5,0,1,6,7⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (5,1,7) 6)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨8,0,4,5,7⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 false (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel),
    clause21_holds p hs,
    clause22_holds p hs,
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    clause48_holds p hs,
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[12, 41, 28],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩, ⟨.polynomial 1,[0, 51, 43],⟨areaIndex (4,7,9),false,(176733/500000)⟩⟩,
    ⟨.polynomial 2,[13, 49, 29],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 3,[8, 33, 25],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 4,[0, 32, 21],⟨areaIndex (4,6,9),false,(361371/1000000)⟩⟩, ⟨.polynomial 5,[59, 54, 58, 56, 20],⟨areaIndex (0,2,8),true,(114449/1000000)⟩⟩,
    ⟨.polynomial 6,[56, 47, 55, 48, 5],⟨areaIndex (0,7,8),true,(135673/1000000)⟩⟩, ⟨.polynomial 7,[20, 3, 56, 37, 36],⟨areaIndex (0,4,6),false,(27627/50000)⟩⟩,
    ⟨.polynomial 8,[46, 36, 44, 37, 16],⟨areaIndex (4,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 9,[57, 38, 55, 40, 13],⟨areaIndex (0,4,1),true,(46453/125000)⟩⟩,
    ⟨.polynomial 10,[41, 31, 39, 36, 14],⟨areaIndex (4,1,7),true,(85587/250000)⟩⟩, ⟨.polynomial 11,[58, 33, 55, 38, 8],⟨areaIndex (5,6,8),true,(27183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(27183/250000)⟩, ⟨areaIndex (4,1,7),true,(85587/250000)⟩, ⟨areaIndex (0,4,1),true,(46453/125000)⟩,
    ⟨areaIndex (4,1,9),true,(75709/200000)⟩, ⟨areaIndex (0,4,6),false,(27627/50000)⟩, ⟨areaIndex (0,7,8),true,(135673/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(114449/1000000)⟩, ⟨areaIndex (4,6,9),false,(361371/1000000)⟩, ⟨areaIndex (4,6,8),false,(547371/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(12727/40000)⟩, ⟨areaIndex (4,7,9),false,(176733/500000)⟩, ⟨areaIndex (0,4,9),false,(269733/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[62, 32, 54, 1, 10],⟨areaIndex (0,1,7),true,(114543/1000000)⟩⟩, ⟨.polynomial 13,[7, 50, 62, 53, 22],⟨areaIndex (0,3,8),true,(74183/500000)⟩⟩,
    ⟨.polynomial 14,[63, 31, 58, 42, 10],⟨areaIndex (0,8,9),true,(33063/200000)⟩⟩, ⟨.polynomial 15,[44, 39, 43, 40, 21],⟨areaIndex (1,8,9),true,(34373/250000)⟩⟩,
    ⟨.polynomial 16,[52, 33, 49, 44, 11],⟨areaIndex (3,8,9),true,(19147/200000)⟩⟩, ⟨.polynomial 17,[53, 33, 49, 45, 24],⟨areaIndex (4,7,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 18,[26],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩, ⟨.polynomial 19,[26],⟨areaIndex (3,5,9),true,(147/500)⟩⟩,
    ⟨.polynomial 20,[27],⟨areaIndex (3,6,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[2, 70, 24, 23, 22, 21],⟨areaIndex (0,4,9),true,(299181/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 34, 25, 24, 23, 22],⟨areaIndex (0,8,9),false,(144647/500000)⟩⟩, ⟨.polynomial 21,[3, 47],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(1161/5000)⟩, ⟨areaIndex (0,8,9),false,(144647/500000)⟩, ⟨areaIndex (0,4,9),true,(299181/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(147/500)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩,
    ⟨areaIndex (4,7,9),true,(279/2500)⟩, ⟨areaIndex (3,8,9),true,(19147/200000)⟩, ⟨areaIndex (1,8,9),true,(34373/250000)⟩,
    ⟨areaIndex (0,8,9),true,(33063/200000)⟩, ⟨areaIndex (0,3,8),true,(74183/500000)⟩, ⟨areaIndex (0,1,7),true,(114543/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[3, 41],⟨areaIndex (4,6,9),true,(1161/5000)⟩⟩, ⟨.polynomial 23,[37, 75, 18],⟨areaIndex (4,7,8),false,(496793/1000000)⟩⟩,
    ⟨.polynomial 0,[38, 11, 54],⟨areaIndex (0,4,9),false,(467151/1000000)⟩⟩, ⟨.polynomial 1,[0, 77, 69],⟨areaIndex (4,7,9),false,(281151/1000000)⟩⟩,
    ⟨.polynomial 24,[15, 21, 49],⟨areaIndex (0,1,8),true,(21451/62500)⟩⟩, ⟨.polynomial 25,[74, 22, 48],⟨areaIndex (0,6,8),true,(321673/1000000)⟩⟩,
    ⟨.polynomial 26,[66, 13, 58],⟨areaIndex (3,4,8),true,(56347/200000)⟩⟩, ⟨.polynomial 27,[7, 59, 55],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 4,[7, 60, 49],⟨areaIndex (4,6,8),true,(2091/5000)⟩⟩, ⟨.polynomial 28,[15, 61, 49],⟨areaIndex (4,7,8),true,(186/625)⟩⟩,
    ⟨.polynomial 29,[61, 22, 56],⟨areaIndex (5,1,8),true,(73683/250000)⟩⟩, ⟨.polynomial 5,[89, 84, 88, 21, 50],⟨areaIndex (0,2,8),true,(133987/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(133987/1000000)⟩, ⟨areaIndex (5,1,8),true,(73683/250000)⟩, ⟨areaIndex (4,7,8),true,(186/625)⟩,
    ⟨areaIndex (4,6,8),true,(2091/5000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩, ⟨areaIndex (3,4,8),true,(56347/200000)⟩,
    ⟨areaIndex (0,6,8),true,(321673/1000000)⟩, ⟨areaIndex (0,1,8),true,(21451/62500)⟩, ⟨areaIndex (4,7,9),false,(281151/1000000)⟩,
    ⟨areaIndex (0,4,9),false,(467151/1000000)⟩, ⟨areaIndex (4,7,8),false,(496793/1000000)⟩, ⟨areaIndex (4,6,9),true,(1161/5000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 6,[86, 21, 85, 78, 9],⟨areaIndex (0,7,8),true,(171071/1000000)⟩⟩, ⟨.polynomial 30,[27, 5, 86, 68, 42],⟨areaIndex (0,4,5),true,(299923/1000000)⟩⟩,
    ⟨.polynomial 31,[69, 5, 6, 68, 43],⟨areaIndex (4,5,6),true,(21213/200000)⟩⟩, ⟨.polynomial 32,[87, 61, 10, 66, 43],⟨areaIndex (0,1,6),true,(97937/1000000)⟩⟩,
    ⟨.polynomial 33,[29, 24, 31, 61, 45],⟨areaIndex (1,7,9),true,(112187/1000000)⟩⟩, ⟨.polynomial 34,[88, 8, 11, 2, 33],⟨areaIndex (5,6,8),true,(16517/125000)⟩⟩,
    ⟨.polynomial 12,[92, 1, 84, 31, 14],⟨areaIndex (0,1,7),true,(9397/62500)⟩⟩, ⟨.polynomial 13,[7, 12, 92, 83, 52],⟨areaIndex (0,3,8),true,(157313/1000000)⟩⟩,
    ⟨.polynomial 35,[0, 10, 7, 13, 56],⟨areaIndex (3,7,8),true,(16371/125000)⟩⟩, ⟨.polynomial 36,[94, 10, 16, 13, 50],⟨areaIndex (0,5,8),true,(237313/500000)⟩⟩,
    ⟨.polynomial 37,[95, 67, 9, 75, 20],⟨areaIndex (0,1,8),true,(5764/15625)⟩⟩, ⟨.polynomial 38,[96, 31, 0, 75, 52],⟨areaIndex (0,8,9),true,(176891/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(176891/1000000)⟩, ⟨areaIndex (0,1,8),true,(5764/15625)⟩, ⟨areaIndex (0,5,8),true,(237313/500000)⟩,
    ⟨areaIndex (3,7,8),true,(16371/125000)⟩, ⟨areaIndex (0,3,8),true,(157313/1000000)⟩, ⟨areaIndex (0,1,7),true,(9397/62500)⟩,
    ⟨areaIndex (5,6,8),true,(16517/125000)⟩, ⟨areaIndex (1,7,9),true,(112187/1000000)⟩, ⟨areaIndex (0,1,6),true,(97937/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(21213/200000)⟩, ⟨areaIndex (0,4,5),true,(299923/1000000)⟩, ⟨areaIndex (0,7,8),true,(171071/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 39,[16, 69, 14, 13, 53],⟨areaIndex (5,7,8),true,(86317/500000)⟩⟩, ⟨.polynomial 15,[78, 73, 77, 14, 55],⟨areaIndex (1,8,9),true,(27943/200000)⟩⟩,
    ⟨.polynomial 40,[28, 66, 92, 78, 27],⟨areaIndex (4,7,9),true,(5043/40000)⟩⟩, ⟨.polynomial 16,[87, 68, 30, 79, 46],⟨areaIndex (3,8,9),true,(19919/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 64, 55, 54, 53, 52],⟨areaIndex (0,8,9),false,(143427/500000)⟩⟩, ⟨.polynomial 0,[65, 5, 81],⟨areaIndex (0,4,9),false,(18223/40000)⟩⟩,
    ⟨.polynomial 1,[104, 96, 3],⟨areaIndex (0,4,9),true,(12483/40000)⟩⟩, ⟨.polynomial 1,[1, 105, 97],⟨areaIndex (4,7,9),false,(10783/40000)⟩⟩,
    ⟨.polynomial 2,[103, 16, 83],⟨areaIndex (0,5,1),true,(283937/1000000)⟩⟩, ⟨.polynomial 24,[14, 20, 78],⟨areaIndex (0,1,8),true,(414423/1000000)⟩⟩,
    ⟨.polynomial 25,[103, 21, 77],⟨areaIndex (0,6,8),true,(357071/1000000)⟩⟩, ⟨.polynomial 26,[95, 7, 87],⟨areaIndex (3,4,8),true,(57119/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(57119/200000)⟩, ⟨areaIndex (0,6,8),true,(357071/1000000)⟩, ⟨areaIndex (0,1,8),true,(414423/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(283937/1000000)⟩, ⟨areaIndex (4,7,9),false,(10783/40000)⟩, ⟨areaIndex (0,4,9),true,(12483/40000)⟩,
    ⟨areaIndex (0,4,9),false,(18223/40000)⟩, ⟨areaIndex (0,8,9),false,(143427/500000)⟩, ⟨areaIndex (3,8,9),true,(19919/200000)⟩,
    ⟨areaIndex (4,7,9),true,(5043/40000)⟩, ⟨areaIndex (1,8,9),true,(27943/200000)⟩, ⟨areaIndex (5,7,8),true,(86317/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 41,[95, 15, 11],⟨areaIndex (3,5,8),true,(198301/500000)⟩⟩, ⟨.polynomial 42,[95, 16, 80],⟨areaIndex (3,6,8),true,(39621/125000)⟩⟩,
    ⟨.polynomial 28,[11, 90, 78],⟨areaIndex (4,7,8),true,(12483/40000)⟩⟩, ⟨.polynomial 29,[90, 21, 85],⟨areaIndex (5,1,8),true,(39767/125000)⟩⟩,
    ⟨.polynomial 5,[118, 113, 117, 20, 79],⟨areaIndex (0,2,8),true,(17143/125000)⟩⟩, ⟨.polynomial 43,[27, 7, 114, 8, 75],⟨areaIndex (0,4,1),true,(392621/1000000)⟩⟩,
    ⟨.polynomial 44,[28, 7, 115, 113, 76],⟨areaIndex (0,4,6),true,(26213/125000)⟩⟩, ⟨.polynomial 45,[0, 109, 117, 110, 13],⟨areaIndex (0,6,7),true,(49881/500000)⟩⟩,
    ⟨.polynomial 6,[118, 20, 117, 110, 14],⟨areaIndex (0,7,8),true,(177781/1000000)⟩⟩, ⟨.polynomial 30,[3, 37, 118, 100, 74],⟨areaIndex (0,4,5),true,(38987/125000)⟩⟩,
    ⟨.polynomial 46,[117, 6, 24, 97, 81],⟨areaIndex (5,6,8),true,(18279/125000)⟩⟩, ⟨.polynomial 32,[14, 93, 13, 98, 75],⟨areaIndex (0,1,6),true,(54961/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(54961/500000)⟩, ⟨areaIndex (5,6,8),true,(18279/125000)⟩, ⟨areaIndex (0,4,5),true,(38987/125000)⟩,
    ⟨areaIndex (0,7,8),true,(177781/1000000)⟩, ⟨areaIndex (0,6,7),true,(49881/500000)⟩, ⟨areaIndex (0,4,6),true,(26213/125000)⟩,
    ⟨areaIndex (0,4,1),true,(392621/1000000)⟩, ⟨areaIndex (0,2,8),true,(17143/125000)⟩, ⟨areaIndex (5,1,8),true,(39767/125000)⟩,
    ⟨areaIndex (4,7,8),true,(12483/40000)⟩, ⟨areaIndex (3,6,8),true,(39621/125000)⟩, ⟨areaIndex (3,5,8),true,(198301/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 33,[61, 22, 63, 93, 77],⟨areaIndex (1,7,9),true,(14153/125000)⟩⟩, ⟨.polynomial 12,[123, 0, 115, 62, 17],⟨areaIndex (0,1,7),true,(78583/500000)⟩⟩,
    ⟨.polynomial 13,[9, 14, 123, 114, 83],⟨areaIndex (0,3,8),true,(31899/200000)⟩⟩, ⟨.polynomial 35,[0, 12, 6, 15, 87],⟨areaIndex (3,7,8),true,(138597/1000000)⟩⟩,
    ⟨.polynomial 36,[125, 12, 18, 44, 81],⟨areaIndex (0,5,8),true,(537379/1000000)⟩⟩, ⟨.polynomial 38,[126, 27, 19, 105, 82],⟨areaIndex (0,8,9),true,(2887/15625)⟩⟩,
    ⟨.polynomial 47,[18, 95, 16, 106, 74],⟨areaIndex (3,8,9),true,(102377/1000000)⟩⟩, ⟨.polynomial 39,[47, 100, 16, 15, 84],⟨areaIndex (5,7,8),true,(18841/100000)⟩⟩,
    ⟨.polynomial 15,[109, 104, 108, 16, 86],⟨areaIndex (1,8,9),true,(71511/500000)⟩⟩, ⟨.polynomial 40,[26, 97, 123, 109, 28],⟨areaIndex (4,7,9),true,(2052/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[7, 94, 85, 84, 83, 82],⟨areaIndex (0,8,9),false,(286259/1000000)⟩⟩, ⟨.polynomial 48,[22, 107],⟨areaIndex (4,5,8),true,(442561/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(442561/1000000)⟩, ⟨areaIndex (0,8,9),false,(286259/1000000)⟩, ⟨areaIndex (4,7,9),true,(2052/15625)⟩,
    ⟨areaIndex (1,8,9),true,(71511/500000)⟩, ⟨areaIndex (5,7,8),true,(18841/100000)⟩, ⟨areaIndex (3,8,9),true,(102377/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(2887/15625)⟩, ⟨areaIndex (0,5,8),true,(537379/1000000)⟩, ⟨areaIndex (3,7,8),true,(138597/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(31899/200000)⟩, ⟨areaIndex (0,1,7),true,(78583/500000)⟩, ⟨areaIndex (1,7,9),true,(14153/125000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 0,[96, 6, 112],⟨areaIndex (0,4,9),false,(223849/500000)⟩⟩, ⟨.polynomial 1,[135, 127, 3],⟨areaIndex (0,4,9),true,(19833/62500)⟩⟩,
    ⟨.polynomial 1,[1, 136, 128],⟨areaIndex (4,7,9),false,(130849/500000)⟩⟩, ⟨.polynomial 2,[134, 15, 114],⟨areaIndex (0,5,1),true,(147961/500000)⟩⟩,
    ⟨.polynomial 24,[14, 19, 109],⟨areaIndex (0,1,8),true,(427947/1000000)⟩⟩, ⟨.polynomial 25,[21, 20, 108],⟨areaIndex (0,6,8),true,(370543/1000000)⟩⟩,
    ⟨.polynomial 49,[22, 132, 108],⟨areaIndex (0,6,9),true,(142881/500000)⟩⟩, ⟨.polynomial 26,[127, 12, 119],⟨areaIndex (3,4,8),true,(288377/1000000)⟩⟩,
    ⟨.polynomial 41,[127, 16, 12],⟨areaIndex (3,5,8),true,(420007/1000000)⟩⟩, ⟨.polynomial 42,[127, 17, 112],⟨areaIndex (3,6,8),true,(324597/1000000)⟩⟩,
    ⟨.polynomial 28,[12, 122, 110],⟨areaIndex (4,7,8),true,(19833/62500)⟩⟩, ⟨.polynomial 29,[122, 24, 117],⟨areaIndex (5,1,8),true,(41529/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(41529/125000)⟩, ⟨areaIndex (4,7,8),true,(19833/62500)⟩, ⟨areaIndex (3,6,8),true,(324597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(420007/1000000)⟩, ⟨areaIndex (3,4,8),true,(288377/1000000)⟩, ⟨areaIndex (0,6,9),true,(142881/500000)⟩,
    ⟨areaIndex (0,6,8),true,(370543/1000000)⟩, ⟨areaIndex (0,1,8),true,(427947/1000000)⟩, ⟨areaIndex (0,5,1),true,(147961/500000)⟩,
    ⟨areaIndex (4,7,9),false,(130849/500000)⟩, ⟨areaIndex (0,4,9),true,(19833/62500)⟩, ⟨areaIndex (0,4,9),false,(223849/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 5,[150, 145, 149, 21, 111],⟨areaIndex (0,2,8),true,(68957/500000)⟩⟩, ⟨.polynomial 43,[27, 8, 146, 9, 107],⟨areaIndex (0,4,1),true,(207/500)⟩⟩,
    ⟨.polynomial 44,[28, 8, 147, 145, 108],⟨areaIndex (0,4,6),true,(220061/1000000)⟩⟩, ⟨.polynomial 45,[0, 141, 149, 8, 14],⟨areaIndex (0,6,7),true,(52537/500000)⟩⟩,
    ⟨.polynomial 6,[150, 22, 149, 142, 15],⟨areaIndex (0,7,8),true,(36509/200000)⟩⟩, ⟨.polynomial 30,[3, 17, 150, 132, 106],⟨areaIndex (0,4,5),true,(4223/12500)⟩⟩,
    ⟨.polynomial 46,[149, 6, 25, 129, 113],⟨areaIndex (5,6,8),true,(20051/125000)⟩⟩, ⟨.polynomial 32,[15, 125, 14, 130, 107],⟨areaIndex (0,1,6),true,(56969/500000)⟩⟩,
    ⟨.polynomial 33,[93, 23, 95, 125, 109],⟨areaIndex (1,7,9),true,(7173/62500)⟩⟩, ⟨.polynomial 12,[155, 0, 147, 94, 18],⟨areaIndex (0,1,7),true,(32489/200000)⟩⟩,
    ⟨.polynomial 13,[9, 14, 155, 146, 115],⟨areaIndex (0,3,8),true,(160423/1000000)⟩⟩, ⟨.polynomial 35,[0, 12, 6, 15, 119],⟨areaIndex (3,7,8),true,(142733/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142733/1000000)⟩, ⟨areaIndex (0,3,8),true,(160423/1000000)⟩, ⟨areaIndex (0,1,7),true,(32489/200000)⟩,
    ⟨areaIndex (1,7,9),true,(7173/62500)⟩, ⟨areaIndex (0,1,6),true,(56969/500000)⟩, ⟨areaIndex (5,6,8),true,(20051/125000)⟩,
    ⟨areaIndex (0,4,5),true,(4223/12500)⟩, ⟨areaIndex (0,7,8),true,(36509/200000)⟩, ⟨areaIndex (0,6,7),true,(52537/500000)⟩,
    ⟨areaIndex (0,4,6),true,(220061/1000000)⟩, ⟨areaIndex (0,4,1),true,(207/500)⟩, ⟨areaIndex (0,2,8),true,(68957/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 36,[157, 12, 19, 24, 113],⟨areaIndex (0,5,8),true,(114529/200000)⟩⟩, ⟨.polynomial 38,[158, 28, 20, 137, 114],⟨areaIndex (0,8,9),true,(47403/250000)⟩⟩,
    ⟨.polynomial 47,[18, 127, 16, 138, 106],⟨areaIndex (3,8,9),true,(52073/500000)⟩⟩, ⟨.polynomial 39,[27, 132, 16, 15, 116],⟨areaIndex (5,7,8),true,(99939/500000)⟩⟩,
    ⟨.polynomial 15,[141, 136, 140, 16, 118],⟨areaIndex (1,8,9),true,(72507/500000)⟩⟩, ⟨.polynomial 50,[80, 134, 18, 135, 118],⟨areaIndex (6,7,8),true,(93273/1000000)⟩⟩,
    ⟨.polynomial 40,[28, 130, 156, 142, 31],⟨areaIndex (4,7,9),true,(133307/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[8, 127, 118, 117, 116, 115],⟨areaIndex (0,8,9),false,(143003/500000)⟩⟩,
    ⟨.polynomial 48,[23, 140],⟨areaIndex (4,5,8),true,(114151/250000)⟩⟩, ⟨.polynomial 0,[129, 7, 145],⟨areaIndex (0,4,9),false,(221427/500000)⟩⟩,
    ⟨.polynomial 1,[168, 160, 3],⟨areaIndex (0,4,9),true,(319307/1000000)⟩⟩, ⟨.polynomial 2,[166, 15, 146],⟨areaIndex (0,5,1),true,(149969/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(149969/500000)⟩, ⟨areaIndex (0,4,9),true,(319307/1000000)⟩, ⟨areaIndex (0,4,9),false,(221427/500000)⟩,
    ⟨areaIndex (4,5,8),true,(114151/250000)⟩, ⟨areaIndex (0,8,9),false,(143003/500000)⟩, ⟨areaIndex (4,7,9),true,(133307/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(93273/1000000)⟩, ⟨areaIndex (1,8,9),true,(72507/500000)⟩, ⟨areaIndex (5,7,8),true,(99939/500000)⟩,
    ⟨areaIndex (3,8,9),true,(52073/500000)⟩, ⟨areaIndex (0,8,9),true,(47403/250000)⟩, ⟨areaIndex (0,5,8),true,(114529/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 24,[14, 19, 141],⟨areaIndex (0,1,8),true,(43799/100000)⟩⟩, ⟨.polynomial 51,[15, 163, 16],⟨areaIndex (0,1,9),true,(370213/1000000)⟩⟩,
    ⟨.polynomial 25,[22, 21, 8],⟨areaIndex (0,6,8),true,(95223/250000)⟩⟩, ⟨.polynomial 49,[23, 165, 141],⟨areaIndex (0,6,9),true,(145537/500000)⟩⟩,
    ⟨.polynomial 26,[160, 13, 152],⟨areaIndex (3,4,8),true,(145073/500000)⟩⟩, ⟨.polynomial 41,[160, 17, 13],⟨areaIndex (3,5,8),true,(435611/1000000)⟩⟩,
    ⟨.polynomial 42,[160, 18, 12],⟨areaIndex (3,6,8),true,(164503/500000)⟩⟩, ⟨.polynomial 28,[12, 155, 143],⟨areaIndex (4,7,8),true,(319307/1000000)⟩⟩,
    ⟨.polynomial 29,[155, 25, 150],⟨areaIndex (5,1,8),true,(43301/125000)⟩⟩, ⟨.polynomial 5,[183, 178, 182, 22, 144],⟨areaIndex (0,2,8),true,(69121/500000)⟩⟩,
    ⟨.polynomial 43,[28, 9, 179, 10, 140],⟨areaIndex (0,4,1),true,(87023/200000)⟩⟩, ⟨.polynomial 44,[29, 8, 180, 178, 141],⟨areaIndex (0,4,6),true,(118039/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(118039/500000)⟩, ⟨areaIndex (0,4,1),true,(87023/200000)⟩, ⟨areaIndex (0,2,8),true,(69121/500000)⟩,
    ⟨areaIndex (5,1,8),true,(43301/125000)⟩, ⟨areaIndex (4,7,8),true,(319307/1000000)⟩, ⟨areaIndex (3,6,8),true,(164503/500000)⟩,
    ⟨areaIndex (3,5,8),true,(435611/1000000)⟩, ⟨areaIndex (3,4,8),true,(145073/500000)⟩, ⟨areaIndex (0,6,9),true,(145537/500000)⟩,
    ⟨areaIndex (0,6,8),true,(95223/250000)⟩, ⟨areaIndex (0,1,9),true,(370213/1000000)⟩, ⟨areaIndex (0,1,8),true,(43799/100000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 52,[1, 174, 182, 10, 14],⟨areaIndex (0,1,7),true,(1057/6250)⟩⟩, ⟨.polynomial 45,[1, 175, 183, 9, 15],⟨areaIndex (0,6,7),true,(55351/500000)⟩⟩,
    ⟨.polynomial 6,[184, 24, 183, 176, 16],⟨areaIndex (0,7,8),true,(185559/1000000)⟩⟩, ⟨.polynomial 30,[4, 18, 184, 166, 140],⟨areaIndex (0,4,5),true,(179457/500000)⟩⟩,
    ⟨.polynomial 46,[183, 7, 27, 163, 147],⟨areaIndex (5,6,8),true,(21191/125000)⟩⟩, ⟨.polynomial 32,[17, 159, 16, 164, 141],⟨areaIndex (0,1,6),true,(2323/20000)⟩⟩,
    ⟨.polynomial 33,[127, 25, 129, 159, 143],⟨areaIndex (1,7,9),true,(57849/500000)⟩⟩, ⟨.polynomial 13,[9, 14, 188, 179, 148],⟨areaIndex (0,3,8),true,(32189/200000)⟩⟩,
    ⟨.polynomial 35,[0, 12, 5, 15, 152],⟨areaIndex (3,7,8),true,(145051/1000000)⟩⟩, ⟨.polynomial 36,[190, 12, 20, 24, 146],⟨areaIndex (0,5,8),true,(150127/250000)⟩⟩,
    ⟨.polynomial 36,[152, 147, 21, 25, 191],⟨areaIndex (5,1,8),false,(576731/1000000)⟩⟩, ⟨.polynomial 38,[192, 30, 22, 171, 148],⟨areaIndex (0,8,9),true,(192771/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(192771/1000000)⟩, ⟨areaIndex (5,1,8),false,(576731/1000000)⟩, ⟨areaIndex (0,5,8),true,(150127/250000)⟩,
    ⟨areaIndex (3,7,8),true,(145051/1000000)⟩, ⟨areaIndex (0,3,8),true,(32189/200000)⟩, ⟨areaIndex (1,7,9),true,(57849/500000)⟩,
    ⟨areaIndex (0,1,6),true,(2323/20000)⟩, ⟨areaIndex (5,6,8),true,(21191/125000)⟩, ⟨areaIndex (0,4,5),true,(179457/500000)⟩,
    ⟨areaIndex (0,7,8),true,(185559/1000000)⟩, ⟨areaIndex (0,6,7),true,(55351/500000)⟩, ⟨areaIndex (0,1,7),true,(1057/6250)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 47,[19, 161, 17, 172, 140],⟨areaIndex (3,8,9),true,(21039/200000)⟩⟩, ⟨.polynomial 39,[28, 166, 17, 16, 150],⟨areaIndex (5,7,8),true,(208727/1000000)⟩⟩,
    ⟨.polynomial 15,[175, 170, 174, 17, 152],⟨areaIndex (1,8,9),true,(147017/1000000)⟩⟩, ⟨.polynomial 50,[114, 168, 19, 169, 152],⟨areaIndex (6,7,8),true,(23381/250000)⟩⟩,
    ⟨.polynomial 40,[29, 164, 190, 176, 32],⟨areaIndex (4,7,9),true,(134069/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[9, 161, 152, 151, 150, 149],⟨areaIndex (0,8,9),false,(35733/125000)⟩⟩,
    ⟨.polynomial 48,[24, 174],⟨areaIndex (4,5,8),true,(232983/500000)⟩⟩, ⟨.polynomial 0,[163, 7, 179],⟨areaIndex (0,4,9),false,(87939/200000)⟩⟩,
    ⟨.polynomial 1,[202, 194, 3],⟨areaIndex (0,4,9),true,(320069/1000000)⟩⟩, ⟨.polynomial 2,[200, 15, 180],⟨areaIndex (0,5,1),true,(6043/20000)⟩⟩,
    ⟨.polynomial 24,[21, 19, 175],⟨areaIndex (0,1,8),true,(447679/1000000)⟩⟩, ⟨.polynomial 51,[22, 197, 16],⟨areaIndex (0,1,9),true,(188909/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(188909/500000)⟩, ⟨areaIndex (0,1,8),true,(447679/1000000)⟩, ⟨areaIndex (0,5,1),true,(6043/20000)⟩,
    ⟨areaIndex (0,4,9),true,(320069/1000000)⟩, ⟨areaIndex (0,4,9),false,(87939/200000)⟩, ⟨areaIndex (4,5,8),true,(232983/500000)⟩,
    ⟨areaIndex (0,8,9),false,(35733/125000)⟩, ⟨areaIndex (4,7,9),true,(134069/1000000)⟩, ⟨areaIndex (6,7,8),true,(23381/250000)⟩,
    ⟨areaIndex (1,8,9),true,(147017/1000000)⟩, ⟨areaIndex (5,7,8),true,(208727/1000000)⟩, ⟨areaIndex (3,8,9),true,(21039/200000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 25,[22, 21, 8],⟨areaIndex (0,6,8),true,(77957/200000)⟩⟩, ⟨.polynomial 49,[23, 199, 175],⟨areaIndex (0,6,9),true,(148351/500000)⟩⟩,
    ⟨.polynomial 26,[194, 13, 186],⟨areaIndex (3,4,8),true,(58239/200000)⟩⟩, ⟨.polynomial 41,[194, 18, 13],⟨areaIndex (3,5,8),true,(223389/500000)⟩⟩,
    ⟨.polynomial 42,[194, 19, 12],⟨areaIndex (3,6,8),true,(13263/40000)⟩⟩, ⟨.polynomial 28,[12, 189, 177],⟨areaIndex (4,7,8),true,(320069/1000000)⟩⟩,
    ⟨.polynomial 29,[189, 25, 184],⟨areaIndex (5,1,8),true,(44441/125000)⟩⟩, ⟨.polynomial 5,[217, 212, 216, 23, 178],⟨areaIndex (0,2,8),true,(69213/500000)⟩⟩,
    ⟨.polynomial 43,[28, 9, 213, 10, 174],⟨areaIndex (0,4,1),true,(452517/1000000)⟩⟩, ⟨.polynomial 44,[29, 8, 214, 212, 175],⟨areaIndex (0,4,6),true,(124893/500000)⟩⟩,
    ⟨.polynomial 52,[1, 208, 216, 10, 14],⟨areaIndex (0,1,7),true,(21953/125000)⟩⟩, ⟨.polynomial 45,[1, 209, 217, 9, 15],⟨areaIndex (0,6,7),true,(115587/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(115587/1000000)⟩, ⟨areaIndex (0,1,7),true,(21953/125000)⟩, ⟨areaIndex (0,4,6),true,(124893/500000)⟩,
    ⟨areaIndex (0,4,1),true,(452517/1000000)⟩, ⟨areaIndex (0,2,8),true,(69213/500000)⟩, ⟨areaIndex (5,1,8),true,(44441/125000)⟩,
    ⟨areaIndex (4,7,8),true,(320069/1000000)⟩, ⟨areaIndex (3,6,8),true,(13263/40000)⟩, ⟨areaIndex (3,5,8),true,(223389/500000)⟩,
    ⟨areaIndex (3,4,8),true,(58239/200000)⟩, ⟨areaIndex (0,6,9),true,(148351/500000)⟩, ⟨areaIndex (0,6,8),true,(77957/200000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 6,[218, 24, 217, 210, 16],⟨areaIndex (0,7,8),true,(187561/1000000)⟩⟩, ⟨.polynomial 30,[4, 18, 218, 200, 174],⟨areaIndex (0,4,5),true,(15021/40000)⟩⟩,
    ⟨.polynomial 46,[217, 7, 28, 197, 181],⟨areaIndex (5,6,8),true,(3527/20000)⟩⟩, ⟨.polynomial 32,[17, 193, 16, 198, 28],⟨areaIndex (0,1,6),true,(7557/62500)⟩⟩,
    ⟨.polynomial 10,[203, 193, 201, 198, 29],⟨areaIndex (4,1,7),true,(175363/500000)⟩⟩, ⟨.polynomial 33,[0, 26, 164, 194, 178],⟨areaIndex (1,7,9),true,(118313/1000000)⟩⟩,
    ⟨.polynomial 13,[10, 15, 223, 214, 183],⟨areaIndex (0,3,8),true,(129/800)⟩⟩, ⟨.polynomial 35,[0, 13, 6, 16, 187],⟨areaIndex (3,7,8),true,(146427/1000000)⟩⟩,
    ⟨.polynomial 36,[225, 13, 21, 25, 181],⟨areaIndex (0,5,8),true,(124177/200000)⟩⟩, ⟨.polynomial 36,[187, 182, 22, 26, 226],⟨areaIndex (5,1,8),false,(564317/1000000)⟩⟩,
    ⟨.polynomial 38,[227, 31, 23, 206, 183],⟨areaIndex (0,8,9),true,(39179/200000)⟩⟩, ⟨.polynomial 47,[20, 196, 18, 207, 175],⟨areaIndex (3,8,9),true,(10581/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10581/100000)⟩, ⟨areaIndex (0,8,9),true,(39179/200000)⟩, ⟨areaIndex (5,1,8),false,(564317/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(124177/200000)⟩, ⟨areaIndex (3,7,8),true,(146427/1000000)⟩, ⟨areaIndex (0,3,8),true,(129/800)⟩,
    ⟨areaIndex (1,7,9),true,(118313/1000000)⟩, ⟨areaIndex (4,1,7),true,(175363/500000)⟩, ⟨areaIndex (0,1,6),true,(7557/62500)⟩,
    ⟨areaIndex (5,6,8),true,(3527/20000)⟩, ⟨areaIndex (0,4,5),true,(15021/40000)⟩, ⟨areaIndex (0,7,8),true,(187561/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 39,[29, 201, 18, 17, 185],⟨areaIndex (5,7,8),true,(107127/500000)⟩⟩, ⟨.polynomial 15,[210, 205, 209, 18, 187],⟨areaIndex (1,8,9),true,(74153/500000)⟩⟩,
    ⟨.polynomial 50,[149, 203, 20, 204, 187],⟨areaIndex (6,7,8),true,(93621/1000000)⟩⟩, ⟨.polynomial 40,[30, 199, 225, 211, 33],⟨areaIndex (4,7,9),true,(134383/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[9, 196, 187, 186, 185, 184],⟨areaIndex (0,8,9),false,(14289/50000)⟩⟩, ⟨.polynomial 48,[25, 209],⟨areaIndex (4,5,8),true,(236333/500000)⟩⟩,
    ⟨.polynomial 0,[198, 7, 214],⟨areaIndex (0,4,9),false,(436571/1000000)⟩⟩, ⟨.polynomial 1,[237, 229, 3],⟨areaIndex (0,4,9),true,(320383/1000000)⟩⟩,
    ⟨.polynomial 2,[235, 16, 215],⟨areaIndex (0,5,1),true,(9591/31250)⟩⟩, ⟨.polynomial 24,[22, 20, 210],⟨areaIndex (0,1,8),true,(91237/200000)⟩⟩,
    ⟨.polynomial 51,[23, 232, 16],⟨areaIndex (0,1,9),true,(386937/1000000)⟩⟩, ⟨.polynomial 25,[23, 22, 8],⟨areaIndex (0,6,8),true,(396769/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(396769/1000000)⟩, ⟨areaIndex (0,1,9),true,(386937/1000000)⟩, ⟨areaIndex (0,1,8),true,(91237/200000)⟩,
    ⟨areaIndex (0,5,1),true,(9591/31250)⟩, ⟨areaIndex (0,4,9),true,(320383/1000000)⟩, ⟨areaIndex (0,4,9),false,(436571/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(236333/500000)⟩, ⟨areaIndex (0,8,9),false,(14289/50000)⟩, ⟨areaIndex (4,7,9),true,(134383/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(93621/1000000)⟩, ⟨areaIndex (1,8,9),true,(74153/500000)⟩, ⟨areaIndex (5,7,8),true,(107127/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 49,[24, 234, 210],⟨areaIndex (0,6,9),true,(301587/1000000)⟩⟩, ⟨.polynomial 26,[229, 13, 221],⟨areaIndex (3,4,8),true,(29181/100000)⟩⟩,
    ⟨.polynomial 41,[229, 18, 13],⟨areaIndex (3,5,8),true,(453681/1000000)⟩⟩, ⟨.polynomial 42,[229, 19, 12],⟨areaIndex (3,6,8),true,(41631/125000)⟩⟩,
    ⟨.polynomial 28,[12, 224, 212],⟨areaIndex (4,7,8),true,(320383/1000000)⟩⟩, ⟨.polynomial 29,[224, 26, 219],⟨areaIndex (5,1,8),true,(7247/20000)⟩⟩,
    ⟨.polynomial 5,[252, 247, 251, 23, 213],⟨areaIndex (0,2,8),true,(138533/1000000)⟩⟩, ⟨.polynomial 43,[29, 9, 248, 10, 209],⟨areaIndex (0,4,1),true,(58693/125000)⟩⟩,
    ⟨.polynomial 44,[30, 8, 249, 247, 210],⟨areaIndex (0,4,6),true,(260901/1000000)⟩⟩, ⟨.polynomial 52,[1, 243, 251, 10, 14],⟨areaIndex (0,1,7),true,(3649/20000)⟩⟩,
    ⟨.polynomial 45,[1, 244, 252, 9, 15],⟨areaIndex (0,6,7),true,(119823/1000000)⟩⟩, ⟨.polynomial 6,[253, 24, 252, 245, 16],⟨areaIndex (0,7,8),true,(2962/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2962/15625)⟩, ⟨areaIndex (0,6,7),true,(119823/1000000)⟩, ⟨areaIndex (0,1,7),true,(3649/20000)⟩,
    ⟨areaIndex (0,4,6),true,(260901/1000000)⟩, ⟨areaIndex (0,4,1),true,(58693/125000)⟩, ⟨areaIndex (0,2,8),true,(138533/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(7247/20000)⟩, ⟨areaIndex (4,7,8),true,(320383/1000000)⟩, ⟨areaIndex (3,6,8),true,(41631/125000)⟩,
    ⟨areaIndex (3,5,8),true,(453681/1000000)⟩, ⟨areaIndex (3,4,8),true,(29181/100000)⟩, ⟨areaIndex (0,6,9),true,(301587/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 30,[4, 18, 253, 235, 209],⟨areaIndex (0,4,5),true,(390633/1000000)⟩⟩, ⟨.polynomial 46,[252, 7, 28, 232, 216],⟨areaIndex (5,6,8),true,(181367/1000000)⟩⟩,
    ⟨.polynomial 32,[17, 228, 16, 233, 28],⟨areaIndex (0,1,6),true,(125759/1000000)⟩⟩, ⟨.polynomial 10,[238, 228, 236, 233, 29],⟨areaIndex (4,1,7),true,(179221/500000)⟩⟩,
    ⟨.polynomial 33,[0, 26, 199, 229, 213],⟨areaIndex (1,7,9),true,(120489/1000000)⟩⟩, ⟨.polynomial 13,[10, 15, 258, 249, 218],⟨areaIndex (0,3,8),true,(161429/1000000)⟩⟩,
    ⟨.polynomial 35,[0, 13, 6, 16, 222],⟨areaIndex (3,7,8),true,(73771/500000)⟩⟩, ⟨.polynomial 36,[260, 13, 21, 25, 216],⟨areaIndex (0,5,8),true,(636913/1000000)⟩⟩,
    ⟨.polynomial 36,[222, 217, 22, 26, 261],⟨areaIndex (5,1,8),false,(277101/500000)⟩⟩, ⟨.polynomial 38,[262, 31, 23, 241, 218],⟨areaIndex (0,8,9),true,(198193/1000000)⟩⟩,
    ⟨.polynomial 47,[20, 231, 18, 242, 210],⟨areaIndex (3,8,9),true,(21233/200000)⟩⟩, ⟨.polynomial 39,[29, 236, 18, 17, 220],⟨areaIndex (5,7,8),true,(218237/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(218237/1000000)⟩, ⟨areaIndex (3,8,9),true,(21233/200000)⟩, ⟨areaIndex (0,8,9),true,(198193/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(277101/500000)⟩, ⟨areaIndex (0,5,8),true,(636913/1000000)⟩, ⟨areaIndex (3,7,8),true,(73771/500000)⟩,
    ⟨areaIndex (0,3,8),true,(161429/1000000)⟩, ⟨areaIndex (1,7,9),true,(120489/1000000)⟩, ⟨areaIndex (4,1,7),true,(179221/500000)⟩,
    ⟨areaIndex (0,1,6),true,(125759/1000000)⟩, ⟨areaIndex (5,6,8),true,(181367/1000000)⟩, ⟨areaIndex (0,4,5),true,(390633/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 15,[245, 240, 244, 18, 222],⟨areaIndex (1,8,9),true,(14927/100000)⟩⟩, ⟨.polynomial 50,[184, 238, 20, 239, 222],⟨areaIndex (6,7,8),true,(4683/50000)⟩⟩,
    ⟨.polynomial 40,[30, 234, 260, 246, 33],⟨areaIndex (4,7,9),true,(5381/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[273, 272, 20, 222, 221, 220, 219],⟨areaIndex (0,2,9),true,(31229/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[10, 232, 223, 222, 221, 220],⟨areaIndex (0,8,9),false,(71433/250000)⟩⟩, ⟨.polynomial 48,[26, 245],⟨areaIndex (4,5,8),true,(59601/125000)⟩⟩,
    ⟨.polynomial 0,[234, 8, 250],⟨areaIndex (0,4,9),false,(434273/1000000)⟩⟩, ⟨.polynomial 1,[273, 265, 4],⟨areaIndex (0,4,9),true,(12821/40000)⟩⟩,
    ⟨.polynomial 2,[271, 17, 251],⟨areaIndex (0,5,1),true,(311759/1000000)⟩⟩, ⟨.polynomial 53,[235, 21, 9],⟨areaIndex (0,5,7),false,(410661/1000000)⟩⟩,
    ⟨.polynomial 24,[24, 22, 247],⟨areaIndex (0,1,8),true,(232509/500000)⟩⟩, ⟨.polynomial 51,[25, 269, 18],⟨areaIndex (0,1,9),true,(395939/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(395939/1000000)⟩, ⟨areaIndex (0,1,8),true,(232509/500000)⟩, ⟨areaIndex (0,5,7),false,(410661/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(311759/1000000)⟩, ⟨areaIndex (0,4,9),true,(12821/40000)⟩, ⟨areaIndex (0,4,9),false,(434273/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(59601/125000)⟩, ⟨areaIndex (0,8,9),false,(71433/250000)⟩, ⟨areaIndex (0,2,9),true,(31229/200000)⟩,
    ⟨areaIndex (4,7,9),true,(5381/40000)⟩, ⟨areaIndex (6,7,8),true,(4683/50000)⟩, ⟨areaIndex (1,8,9),true,(14927/100000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 25,[25, 24, 10],⟨areaIndex (0,6,8),true,(403051/1000000)⟩⟩, ⟨.polynomial 49,[26, 271, 247],⟨areaIndex (0,6,9),true,(305823/1000000)⟩⟩,
    ⟨.polynomial 26,[266, 15, 258],⟨areaIndex (3,4,8),true,(58433/200000)⟩⟩, ⟨.polynomial 41,[266, 20, 15],⟨areaIndex (3,5,8),true,(458779/1000000)⟩⟩,
    ⟨.polynomial 42,[266, 21, 14],⟨areaIndex (3,6,8),true,(167101/500000)⟩⟩, ⟨.polynomial 28,[14, 261, 249],⟨areaIndex (4,7,8),true,(12821/40000)⟩⟩,
    ⟨.polynomial 29,[261, 28, 256],⟨areaIndex (5,1,8),true,(367367/1000000)⟩⟩, ⟨.polynomial 5,[289, 284, 288, 25, 250],⟨areaIndex (0,2,8),true,(34649/250000)⟩⟩,
    ⟨.polynomial 54,[289, 278, 16, 286, 13],⟨areaIndex (0,2,7),true,(46593/500000)⟩⟩, ⟨.polynomial 55,[218, 33, 27, 287, 249],⟨areaIndex (0,3,7),true,(63/500)⟩⟩,
    ⟨.polynomial 43,[33, 11, 287, 13, 248],⟨areaIndex (0,4,1),true,(48629/100000)⟩⟩, ⟨.polynomial 44,[34, 10, 288, 286, 249],⟨areaIndex (0,4,6),true,(271223/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(271223/1000000)⟩, ⟨areaIndex (0,4,1),true,(48629/100000)⟩, ⟨areaIndex (0,3,7),true,(63/500)⟩,
    ⟨areaIndex (0,2,7),true,(46593/500000)⟩, ⟨areaIndex (0,2,8),true,(34649/250000)⟩, ⟨areaIndex (5,1,8),true,(367367/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(12821/40000)⟩, ⟨areaIndex (3,6,8),true,(167101/500000)⟩, ⟨areaIndex (3,5,8),true,(458779/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(58433/200000)⟩, ⟨areaIndex (0,6,9),true,(305823/1000000)⟩, ⟨areaIndex (0,6,8),true,(403051/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 52,[1, 282, 290, 12, 17],⟨areaIndex (0,1,7),true,(18893/100000)⟩⟩, ⟨.polynomial 45,[1, 283, 291, 11, 18],⟨areaIndex (0,6,7),true,(61787/500000)⟩⟩,
    ⟨.polynomial 6,[292, 28, 291, 284, 19],⟨areaIndex (0,7,8),true,(23883/125000)⟩⟩, ⟨.polynomial 30,[4, 21, 292, 274, 248],⟨areaIndex (0,4,5),true,(404173/1000000)⟩⟩,
    ⟨.polynomial 46,[291, 9, 32, 271, 255],⟨areaIndex (5,6,8),true,(185249/1000000)⟩⟩, ⟨.polynomial 32,[20, 267, 18, 272, 32],⟨areaIndex (0,1,6),true,(2607/20000)⟩⟩,
    ⟨.polynomial 10,[277, 267, 275, 272, 33],⟨areaIndex (4,1,7),true,(45623/125000)⟩⟩, ⟨.polynomial 33,[0, 30, 238, 268, 252],⟨areaIndex (1,7,9),true,(30573/250000)⟩⟩,
    ⟨.polynomial 56,[10, 274, 7, 283, 22],⟨areaIndex (3,1,7),true,(128389/1000000)⟩⟩, ⟨.polynomial 13,[13, 18, 298, 289, 258],⟨areaIndex (0,3,8),true,(161533/1000000)⟩⟩,
    ⟨.polynomial 57,[0, 34, 7, 18, 260],⟨areaIndex (3,7,8),true,(150169/1000000)⟩⟩, ⟨.polynomial 36,[300, 16, 24, 29, 256],⟨areaIndex (0,5,8),true,(32499/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32499/50000)⟩, ⟨areaIndex (3,7,8),true,(150169/1000000)⟩, ⟨areaIndex (0,3,8),true,(161533/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(128389/1000000)⟩, ⟨areaIndex (1,7,9),true,(30573/250000)⟩, ⟨areaIndex (4,1,7),true,(45623/125000)⟩,
    ⟨areaIndex (0,1,6),true,(2607/20000)⟩, ⟨areaIndex (5,6,8),true,(185249/1000000)⟩, ⟨areaIndex (0,4,5),true,(404173/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(23883/125000)⟩, ⟨areaIndex (0,6,7),true,(61787/500000)⟩, ⟨areaIndex (0,1,7),true,(18893/100000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 36,[262, 257, 25, 30, 301],⟨areaIndex (5,1,8),false,(54541/100000)⟩⟩, ⟨.polynomial 38,[302, 36, 26, 281, 258],⟨areaIndex (0,8,9),true,(100113/500000)⟩⟩,
    ⟨.polynomial 47,[23, 271, 21, 282, 250],⟨areaIndex (3,8,9),true,(106421/1000000)⟩⟩, ⟨.polynomial 39,[33, 276, 21, 20, 260],⟨areaIndex (5,7,8),true,(8841/40000)⟩⟩,
    ⟨.polynomial 15,[285, 280, 284, 21, 262],⟨areaIndex (1,8,9),true,(74989/500000)⟩⟩, ⟨.polynomial 50,[224, 278, 23, 279, 262],⟨areaIndex (6,7,8),true,(46839/500000)⟩⟩,
    ⟨.polynomial 40,[34, 274, 300, 286, 37],⟨areaIndex (4,7,9),true,(67297/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[313, 312, 23, 262, 261, 260, 259],⟨areaIndex (0,2,9),true,(78081/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[10, 272, 263, 262, 261, 260],⟨areaIndex (0,8,9),false,(285703/1000000)⟩⟩, ⟨.polynomial 48,[29, 285],⟨areaIndex (4,5,8),true,(479867/1000000)⟩⟩,
    ⟨.polynomial 58,[25, 312, 301],⟨areaIndex (0,2,4),true,(139593/500000)⟩⟩, ⟨.polynomial 0,[275, 9, 291],⟨areaIndex (0,4,9),false,(5403/12500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(5403/12500)⟩, ⟨areaIndex (0,2,4),true,(139593/500000)⟩, ⟨areaIndex (4,5,8),true,(479867/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(285703/1000000)⟩, ⟨areaIndex (0,2,9),true,(78081/500000)⟩, ⟨areaIndex (4,7,9),true,(67297/500000)⟩,
    ⟨areaIndex (6,7,8),true,(46839/500000)⟩, ⟨areaIndex (1,8,9),true,(74989/500000)⟩, ⟨areaIndex (5,7,8),true,(8841/40000)⟩,
    ⟨areaIndex (3,8,9),true,(106421/1000000)⟩, ⟨areaIndex (0,8,9),true,(100113/500000)⟩, ⟨areaIndex (5,1,8),false,(54541/100000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 1,[314, 306, 5],⟨areaIndex (0,4,9),true,(160297/500000)⟩⟩, ⟨.polynomial 2,[312, 19, 292],⟨areaIndex (0,5,1),true,(6327/20000)⟩⟩,
    ⟨.polynomial 24,[25, 23, 287],⟨areaIndex (0,1,8),true,(236497/500000)⟩⟩, ⟨.polynomial 51,[26, 309, 19],⟨areaIndex (0,1,9),true,(202111/500000)⟩⟩,
    ⟨.polynomial 25,[26, 25, 10],⟨areaIndex (0,6,8),true,(102079/250000)⟩⟩, ⟨.polynomial 49,[27, 311, 287],⟨areaIndex (0,6,9),true,(154787/500000)⟩⟩,
    ⟨.polynomial 26,[306, 15, 298],⟨areaIndex (3,4,8),true,(292421/1000000)⟩⟩, ⟨.polynomial 41,[306, 20, 15],⟨areaIndex (3,5,8),true,(232097/500000)⟩⟩,
    ⟨.polynomial 59,[23, 21, 293],⟨areaIndex (3,1,8),true,(185779/500000)⟩⟩, ⟨.polynomial 28,[14, 301, 289],⟨areaIndex (4,7,8),true,(160297/500000)⟩⟩,
    ⟨.polynomial 29,[301, 29, 296],⟨areaIndex (5,1,8),true,(371249/1000000)⟩⟩, ⟨.polynomial 5,[329, 324, 12, 25, 290],⟨areaIndex (0,2,8),true,(138671/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(138671/1000000)⟩, ⟨areaIndex (5,1,8),true,(371249/1000000)⟩, ⟨areaIndex (4,7,8),true,(160297/500000)⟩,
    ⟨areaIndex (3,1,8),true,(185779/500000)⟩, ⟨areaIndex (3,5,8),true,(232097/500000)⟩, ⟨areaIndex (3,4,8),true,(292421/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(154787/500000)⟩, ⟨areaIndex (0,6,8),true,(102079/250000)⟩, ⟨areaIndex (0,1,9),true,(202111/500000)⟩,
    ⟨areaIndex (0,1,8),true,(236497/500000)⟩, ⟨areaIndex (0,5,1),true,(6327/20000)⟩, ⟨areaIndex (0,4,9),true,(160297/500000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 60,[13, 10, 328, 32, 289],⟨areaIndex (0,2,5),true,(76917/500000)⟩⟩, ⟨.polynomial 54,[14, 319, 17, 327, 13],⟨areaIndex (0,2,7),true,(23417/250000)⟩⟩,
    ⟨.polynomial 43,[34, 11, 327, 12, 288],⟨areaIndex (0,4,1),true,(250907/500000)⟩⟩, ⟨.polynomial 44,[35, 10, 328, 326, 289],⟨areaIndex (0,4,6),true,(280491/1000000)⟩⟩,
    ⟨.polynomial 52,[1, 322, 330, 12, 16],⟨areaIndex (0,1,7),true,(194941/1000000)⟩⟩, ⟨.polynomial 45,[1, 323, 331, 11, 17],⟨areaIndex (0,6,7),true,(126957/1000000)⟩⟩,
    ⟨.polynomial 6,[332, 28, 331, 324, 18],⟨areaIndex (0,7,8),true,(481/2500)⟩⟩, ⟨.polynomial 30,[4, 21, 332, 314, 288],⟨areaIndex (0,4,5),true,(416359/1000000)⟩⟩,
    ⟨.polynomial 46,[331, 9, 32, 311, 295],⟨areaIndex (5,6,8),true,(1507/8000)⟩⟩, ⟨.polynomial 32,[19, 307, 18, 312, 32],⟨areaIndex (0,1,6),true,(67297/500000)⟩⟩,
    ⟨.polynomial 10,[317, 307, 315, 312, 33],⟨areaIndex (4,1,7),true,(370867/1000000)⟩⟩, ⟨.polynomial 33,[0, 30, 278, 308, 292],⟨areaIndex (1,7,9),true,(15481/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(15481/125000)⟩, ⟨areaIndex (4,1,7),true,(370867/1000000)⟩, ⟨areaIndex (0,1,6),true,(67297/500000)⟩,
    ⟨areaIndex (5,6,8),true,(1507/8000)⟩, ⟨areaIndex (0,4,5),true,(416359/1000000)⟩, ⟨areaIndex (0,7,8),true,(481/2500)⟩,
    ⟨areaIndex (0,6,7),true,(126957/1000000)⟩, ⟨areaIndex (0,1,7),true,(194941/1000000)⟩, ⟨areaIndex (0,4,6),true,(280491/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(250907/500000)⟩, ⟨areaIndex (0,2,7),true,(23417/250000)⟩, ⟨areaIndex (0,2,5),true,(76917/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 13,[12, 17, 337, 328, 297],⟨areaIndex (0,3,8),true,(80811/500000)⟩⟩, ⟨.polynomial 57,[0, 33, 6, 17, 299],⟨areaIndex (3,7,8),true,(30553/200000)⟩⟩,
    ⟨.polynomial 36,[339, 15, 23, 28, 295],⟨areaIndex (0,5,8),true,(660813/1000000)⟩⟩, ⟨.polynomial 36,[301, 296, 24, 29, 340],⟨areaIndex (5,1,8),false,(268923/500000)⟩⟩,
    ⟨.polynomial 38,[341, 35, 25, 320, 297],⟨areaIndex (0,8,9),true,(201907/1000000)⟩⟩, ⟨.polynomial 61,[22, 36, 20, 321, 298],⟨areaIndex (3,8,9),true,(106919/1000000)⟩⟩,
    ⟨.polynomial 39,[32, 315, 20, 19, 299],⟨areaIndex (5,7,8),true,(27893/125000)⟩⟩, ⟨.polynomial 15,[324, 319, 323, 20, 301],⟨areaIndex (1,8,9),true,(150527/1000000)⟩⟩,
    ⟨.polynomial 50,[263, 317, 22, 318, 301],⟨areaIndex (6,7,8),true,(93687/1000000)⟩⟩, ⟨.polynomial 40,[32, 313, 339, 325, 36],⟨areaIndex (4,7,9),true,(13463/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[352, 35, 22, 301, 300, 299, 298],⟨areaIndex (0,2,9),true,(156233/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[10, 311, 302, 301, 300, 299],⟨areaIndex (0,8,9),false,(285679/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(285679/1000000)⟩, ⟨areaIndex (0,2,9),true,(156233/1000000)⟩, ⟨areaIndex (4,7,9),true,(13463/100000)⟩,
    ⟨areaIndex (6,7,8),true,(93687/1000000)⟩, ⟨areaIndex (1,8,9),true,(150527/1000000)⟩, ⟨areaIndex (5,7,8),true,(27893/125000)⟩,
    ⟨areaIndex (3,8,9),true,(106919/1000000)⟩, ⟨areaIndex (0,8,9),true,(201907/1000000)⟩, ⟨areaIndex (5,1,8),false,(268923/500000)⟩,
    ⟨areaIndex (0,5,8),true,(660813/1000000)⟩, ⟨areaIndex (3,7,8),true,(30553/200000)⟩, ⟨areaIndex (0,3,8),true,(80811/500000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 48,[28, 324],⟨areaIndex (4,5,8),true,(120779/250000)⟩⟩, ⟨.polynomial 58,[23, 351, 340],⟨areaIndex (0,2,4),true,(69917/250000)⟩⟩,
    ⟨.polynomial 0,[314, 9, 330],⟨areaIndex (0,4,9),false,(430559/1000000)⟩⟩, ⟨.polynomial 1,[353, 345, 5],⟨areaIndex (0,4,9),true,(32063/100000)⟩⟩,
    ⟨.polynomial 2,[351, 18, 331],⟨areaIndex (0,5,1),true,(160297/500000)⟩⟩, ⟨.polynomial 24,[24, 22, 326],⟨areaIndex (0,1,8),true,(480341/1000000)⟩⟩,
    ⟨.polynomial 51,[25, 348, 18],⟨areaIndex (0,1,9),true,(411789/1000000)⟩⟩, ⟨.polynomial 25,[25, 24, 10],⟨areaIndex (0,6,8),true,(103261/250000)⟩⟩,
    ⟨.polynomial 49,[26, 350, 326],⟨areaIndex (0,6,9),true,(312957/1000000)⟩⟩, ⟨.polynomial 26,[345, 15, 337],⟨areaIndex (3,4,8),true,(292919/1000000)⟩⟩,
    ⟨.polynomial 41,[345, 20, 15],⟨areaIndex (3,5,8),true,(468909/1000000)⟩⟩, ⟨.polynomial 42,[345, 21, 14],⟨areaIndex (3,6,8),true,(84863/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(84863/250000)⟩, ⟨areaIndex (3,5,8),true,(468909/1000000)⟩, ⟨areaIndex (3,4,8),true,(292919/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(312957/1000000)⟩, ⟨areaIndex (0,6,8),true,(103261/250000)⟩, ⟨areaIndex (0,1,9),true,(411789/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(480341/1000000)⟩, ⟨areaIndex (0,5,1),true,(160297/500000)⟩, ⟨areaIndex (0,4,9),true,(32063/100000)⟩,
    ⟨areaIndex (0,4,9),false,(430559/1000000)⟩, ⟨areaIndex (0,2,4),true,(69917/250000)⟩, ⟨areaIndex (4,5,8),true,(120779/250000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 28,[14, 340, 328],⟨areaIndex (4,7,8),true,(32063/100000)⟩⟩, ⟨.polynomial 29,[340, 28, 335],⟨areaIndex (5,1,8),true,(599/1600)⟩⟩,
    ⟨.polynomial 62,[368, 23, 37, 25, 328],⟨areaIndex (0,2,8),true,(140127/1000000)⟩⟩, ⟨.polynomial 60,[13, 10, 367, 31, 328],⟨areaIndex (0,2,5),true,(19607/125000)⟩⟩,
    ⟨.polynomial 54,[14, 358, 17, 366, 13],⟨areaIndex (0,2,7),true,(94153/1000000)⟩⟩, ⟨.polynomial 43,[33, 11, 366, 12, 327],⟨areaIndex (0,4,1),true,(516193/1000000)⟩⟩,
    ⟨.polynomial 44,[34, 10, 367, 365, 328],⟨areaIndex (0,4,6),true,(11559/40000)⟩⟩, ⟨.polynomial 52,[1, 361, 369, 12, 16],⟨areaIndex (0,1,7),true,(100221/500000)⟩⟩,
    ⟨.polynomial 45,[1, 362, 370, 11, 17],⟨areaIndex (0,6,7),true,(4063/31250)⟩⟩, ⟨.polynomial 6,[371, 28, 370, 363, 18],⟨areaIndex (0,7,8),true,(96757/500000)⟩⟩,
    ⟨.polynomial 30,[4, 21, 371, 353, 327],⟨areaIndex (0,4,5),true,(85611/200000)⟩⟩, ⟨.polynomial 46,[370, 9, 32, 350, 334],⟨areaIndex (5,6,8),true,(3819/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(3819/20000)⟩, ⟨areaIndex (0,4,5),true,(85611/200000)⟩, ⟨areaIndex (0,7,8),true,(96757/500000)⟩,
    ⟨areaIndex (0,6,7),true,(4063/31250)⟩, ⟨areaIndex (0,1,7),true,(100221/500000)⟩, ⟨areaIndex (0,4,6),true,(11559/40000)⟩,
    ⟨areaIndex (0,4,1),true,(516193/1000000)⟩, ⟨areaIndex (0,2,7),true,(94153/1000000)⟩, ⟨areaIndex (0,2,5),true,(19607/125000)⟩,
    ⟨areaIndex (0,2,8),true,(140127/1000000)⟩, ⟨areaIndex (5,1,8),true,(599/1600)⟩, ⟨areaIndex (4,7,8),true,(32063/100000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 32,[19, 346, 18, 351, 32],⟨areaIndex (0,1,6),true,(138491/1000000)⟩⟩, ⟨.polynomial 10,[356, 346, 354, 351, 33],⟨areaIndex (4,1,7),true,(376083/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 30, 317, 347, 331],⟨areaIndex (1,7,9),true,(31299/250000)⟩⟩, ⟨.polynomial 13,[12, 17, 376, 367, 336],⟨areaIndex (0,3,8),true,(10149/62500)⟩⟩,
    ⟨.polynomial 57,[0, 33, 6, 17, 338],⟨areaIndex (3,7,8),true,(77569/500000)⟩⟩, ⟨.polynomial 36,[378, 15, 23, 28, 334],⟨areaIndex (0,5,8),true,(335353/500000)⟩⟩,
    ⟨.polynomial 36,[340, 335, 24, 29, 379],⟨areaIndex (5,1,8),false,(530517/1000000)⟩⟩, ⟨.polynomial 38,[380, 35, 25, 359, 336],⟨areaIndex (0,8,9),true,(101679/500000)⟩⟩,
    ⟨.polynomial 63,[24, 356, 0, 8, 342],⟨areaIndex (6,8,9),true,(11797/125000)⟩⟩, ⟨.polynomial 47,[23, 0, 21, 361, 329],⟨areaIndex (3,8,9),true,(54089/500000)⟩⟩,
    ⟨.polynomial 39,[33, 355, 21, 20, 339],⟨areaIndex (5,7,8),true,(224941/1000000)⟩⟩, ⟨.polynomial 15,[364, 359, 363, 21, 341],⟨areaIndex (1,8,9),true,(150969/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(150969/1000000)⟩, ⟨areaIndex (5,7,8),true,(224941/1000000)⟩, ⟨areaIndex (3,8,9),true,(54089/500000)⟩,
    ⟨areaIndex (6,8,9),true,(11797/125000)⟩, ⟨areaIndex (0,8,9),true,(101679/500000)⟩, ⟨areaIndex (5,1,8),false,(530517/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(335353/500000)⟩, ⟨areaIndex (3,7,8),true,(77569/500000)⟩, ⟨areaIndex (0,3,8),true,(10149/62500)⟩,
    ⟨areaIndex (1,7,9),true,(31299/250000)⟩, ⟨areaIndex (4,1,7),true,(376083/1000000)⟩, ⟨areaIndex (0,1,6),true,(138491/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 50,[303, 357, 23, 358, 341],⟨areaIndex (6,7,8),true,(23423/250000)⟩⟩, ⟨.polynomial 40,[33, 353, 379, 365, 37],⟨areaIndex (4,7,9),true,(134653/1000000)⟩⟩,
    ⟨.polynomial 16,[374, 5, 317, 366, 345],⟨areaIndex (4,6,9),true,(9321/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[393, 37, 24, 342, 341, 340, 339],⟨areaIndex (0,2,9),true,(78381/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[12, 352, 343, 342, 341, 340],⟨areaIndex (0,8,9),false,(285471/1000000)⟩⟩, ⟨.polynomial 48,[30, 365],⟨areaIndex (4,5,8),true,(97189/200000)⟩⟩,
    ⟨.polynomial 58,[25, 392, 381],⟨areaIndex (0,2,4),true,(280153/1000000)⟩⟩, ⟨.polynomial 0,[355, 11, 371],⟨areaIndex (0,4,9),false,(107277/250000)⟩⟩,
    ⟨.polynomial 1,[394, 386, 6],⟨areaIndex (0,4,9),true,(320653/1000000)⟩⟩, ⟨.polynomial 2,[392, 20, 372],⟨areaIndex (0,5,1),true,(324491/1000000)⟩⟩,
    ⟨.polynomial 24,[26, 24, 367],⟨areaIndex (0,1,8),true,(121739/250000)⟩⟩, ⟨.polynomial 51,[27, 389, 20],⟨areaIndex (0,1,9),true,(209319/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(209319/500000)⟩, ⟨areaIndex (0,1,8),true,(121739/250000)⟩, ⟨areaIndex (0,5,1),true,(324491/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(320653/1000000)⟩, ⟨areaIndex (0,4,9),false,(107277/250000)⟩, ⟨areaIndex (0,2,4),true,(280153/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(97189/200000)⟩, ⟨areaIndex (0,8,9),false,(285471/1000000)⟩, ⟨areaIndex (0,2,9),true,(78381/500000)⟩,
    ⟨areaIndex (4,6,9),true,(9321/40000)⟩, ⟨areaIndex (4,7,9),true,(134653/1000000)⟩, ⟨areaIndex (6,7,8),true,(23423/250000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 25,[27, 26, 11],⟨areaIndex (0,6,8),true,(208611/500000)⟩⟩, ⟨.polynomial 49,[28, 391, 367],⟨areaIndex (0,6,9),true,(19751/62500)⟩⟩,
    ⟨.polynomial 26,[386, 16, 378],⟨areaIndex (3,4,8),true,(147089/500000)⟩⟩, ⟨.polynomial 41,[386, 22, 16],⟨areaIndex (3,5,8),true,(473079/1000000)⟩⟩,
    ⟨.polynomial 42,[386, 23, 15],⟨areaIndex (3,6,8),true,(34183/100000)⟩⟩, ⟨.polynomial 4,[14, 381, 20],⟨areaIndex (4,6,8),true,(420401/1000000)⟩⟩,
    ⟨.polynomial 28,[16, 382, 370],⟨areaIndex (4,7,8),true,(320653/1000000)⟩⟩, ⟨.polynomial 29,[382, 31, 377],⟨areaIndex (5,1,8),true,(7539/20000)⟩⟩,
    ⟨.polynomial 62,[410, 26, 40, 28, 370],⟨areaIndex (0,2,8),true,(8913/62500)⟩⟩, ⟨.polynomial 60,[14, 11, 409, 34, 370],⟨areaIndex (0,2,5),true,(39927/250000)⟩⟩,
    ⟨.polynomial 54,[15, 400, 18, 408, 14],⟨areaIndex (0,2,7),true,(23673/250000)⟩⟩, ⟨.polynomial 43,[36, 12, 408, 13, 369],⟨areaIndex (0,4,1),true,(529821/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(529821/1000000)⟩, ⟨areaIndex (0,2,7),true,(23673/250000)⟩, ⟨areaIndex (0,2,5),true,(39927/250000)⟩,
    ⟨areaIndex (0,2,8),true,(8913/62500)⟩, ⟨areaIndex (5,1,8),true,(7539/20000)⟩, ⟨areaIndex (4,7,8),true,(320653/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(420401/1000000)⟩, ⟨areaIndex (3,6,8),true,(34183/100000)⟩, ⟨areaIndex (3,5,8),true,(473079/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(147089/500000)⟩, ⟨areaIndex (0,6,9),true,(19751/62500)⟩, ⟨areaIndex (0,6,8),true,(208611/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 44,[37, 11, 409, 407, 370],⟨areaIndex (0,4,6),true,(297063/1000000)⟩⟩, ⟨.polynomial 52,[1, 403, 411, 13, 17],⟨areaIndex (0,1,7),true,(102779/500000)⟩⟩,
    ⟨.polynomial 45,[1, 404, 412, 12, 18],⟨areaIndex (0,6,7),true,(132871/1000000)⟩⟩, ⟨.polynomial 6,[413, 31, 412, 405, 19],⟨areaIndex (0,7,8),true,(194483/1000000)⟩⟩,
    ⟨.polynomial 30,[4, 22, 413, 395, 369],⟨areaIndex (0,4,5),true,(109769/250000)⟩⟩, ⟨.polynomial 46,[412, 9, 35, 392, 376],⟨areaIndex (5,6,8),true,(773/4000)⟩⟩,
    ⟨.polynomial 32,[20, 388, 19, 393, 35],⟨areaIndex (0,1,6),true,(142247/1000000)⟩⟩, ⟨.polynomial 10,[398, 388, 396, 393, 36],⟨areaIndex (4,1,7),true,(381279/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 32, 359, 389, 373],⟨areaIndex (1,7,9),true,(31623/250000)⟩⟩, ⟨.polynomial 13,[12, 18, 418, 409, 378],⟨areaIndex (0,3,8),true,(163777/1000000)⟩⟩,
    ⟨.polynomial 57,[0, 35, 6, 18, 380],⟨areaIndex (3,7,8),true,(157423/1000000)⟩⟩, ⟨.polynomial 36,[420, 15, 24, 29, 376],⟨areaIndex (0,5,8),true,(679379/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(679379/1000000)⟩, ⟨areaIndex (3,7,8),true,(157423/1000000)⟩, ⟨areaIndex (0,3,8),true,(163777/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(31623/250000)⟩, ⟨areaIndex (4,1,7),true,(381279/1000000)⟩, ⟨areaIndex (0,1,6),true,(142247/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(773/4000)⟩, ⟨areaIndex (0,4,5),true,(109769/250000)⟩, ⟨areaIndex (0,7,8),true,(194483/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(132871/1000000)⟩, ⟨areaIndex (0,1,7),true,(102779/500000)⟩, ⟨areaIndex (0,4,6),true,(297063/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 36,[382, 377, 25, 30, 421],⟨areaIndex (5,1,8),false,(523927/1000000)⟩⟩, ⟨.polynomial 38,[422, 37, 26, 401, 378],⟨areaIndex (0,8,9),true,(25577/125000)⟩⟩,
    ⟨.polynomial 63,[25, 398, 0, 8, 384],⟨areaIndex (6,8,9),true,(2393/25000)⟩⟩, ⟨.polynomial 47,[24, 0, 22, 403, 371],⟨areaIndex (3,8,9),true,(109521/1000000)⟩⟩,
    ⟨.polynomial 39,[34, 397, 21, 20, 381],⟨areaIndex (5,7,8),true,(113219/500000)⟩⟩, ⟨.polynomial 15,[406, 401, 405, 21, 383],⟨areaIndex (1,8,9),true,(151333/1000000)⟩⟩,
    ⟨.polynomial 50,[24, 399, 23, 400, 383],⟨areaIndex (6,7,8),true,(46987/500000)⟩⟩, ⟨.polynomial 40,[34, 395, 421, 407, 38],⟨areaIndex (4,7,9),true,(67379/500000)⟩⟩,
    ⟨.polynomial 16,[416, 5, 359, 408, 387],⟨areaIndex (4,6,9),true,(29229/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[435, 38, 24, 384, 383, 382, 381],⟨areaIndex (0,2,9),true,(157571/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[12, 394, 385, 384, 383, 382],⟨areaIndex (0,8,9),false,(285091/1000000)⟩⟩, ⟨.polynomial 48,[31, 407],⟨areaIndex (4,5,8),true,(488447/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(488447/1000000)⟩, ⟨areaIndex (0,8,9),false,(285091/1000000)⟩, ⟨areaIndex (0,2,9),true,(157571/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(29229/125000)⟩, ⟨areaIndex (4,7,9),true,(67379/500000)⟩, ⟨areaIndex (6,7,8),true,(46987/500000)⟩,
    ⟨areaIndex (1,8,9),true,(151333/1000000)⟩, ⟨areaIndex (5,7,8),true,(113219/500000)⟩, ⟨areaIndex (3,8,9),true,(109521/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(2393/25000)⟩, ⟨areaIndex (0,8,9),true,(25577/125000)⟩, ⟨areaIndex (5,1,8),false,(523927/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 58,[25, 434, 423],⟨areaIndex (0,2,4),true,(70173/250000)⟩⟩, ⟨.polynomial 0,[397, 11, 413],⟨areaIndex (0,4,9),false,(8557/20000)⟩⟩,
    ⟨.polynomial 1,[436, 428, 6],⟨areaIndex (0,4,9),true,(160379/500000)⟩⟩, ⟨.polynomial 2,[434, 20, 414],⟨areaIndex (0,5,1),true,(328247/1000000)⟩⟩,
    ⟨.polynomial 24,[26, 24, 409],⟨areaIndex (0,1,8),true,(493041/1000000)⟩⟩, ⟨.polynomial 51,[27, 431, 20],⟨areaIndex (0,1,9),true,(8501/20000)⟩⟩,
    ⟨.polynomial 25,[27, 26, 11],⟨areaIndex (0,6,8),true,(26333/62500)⟩⟩, ⟨.polynomial 26,[427, 15, 419],⟨areaIndex (3,4,8),true,(295521/1000000)⟩⟩,
    ⟨.polynomial 41,[427, 21, 15],⟨areaIndex (3,5,8),true,(476861/1000000)⟩⟩, ⟨.polynomial 42,[427, 22, 14],⟨areaIndex (3,6,8),true,(344397/1000000)⟩⟩,
    ⟨.polynomial 4,[13, 422, 19],⟨areaIndex (4,6,8),true,(52819/125000)⟩⟩, ⟨.polynomial 28,[15, 423, 411],⟨areaIndex (4,7,8),true,(160379/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(160379/500000)⟩, ⟨areaIndex (4,6,8),true,(52819/125000)⟩, ⟨areaIndex (3,6,8),true,(344397/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(476861/1000000)⟩, ⟨areaIndex (3,4,8),true,(295521/1000000)⟩, ⟨areaIndex (0,6,8),true,(26333/62500)⟩,
    ⟨areaIndex (0,1,9),true,(8501/20000)⟩, ⟨areaIndex (0,1,8),true,(493041/1000000)⟩, ⟨areaIndex (0,5,1),true,(328247/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(160379/500000)⟩, ⟨areaIndex (0,4,9),false,(8557/20000)⟩, ⟨areaIndex (0,2,4),true,(70173/250000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 29,[423, 30, 418],⟨areaIndex (5,1,8),true,(1517/4000)⟩⟩, ⟨.polynomial 62,[451, 25, 39, 27, 411],⟨areaIndex (0,2,8),true,(14503/100000)⟩⟩,
    ⟨.polynomial 60,[13, 10, 450, 33, 411],⟨areaIndex (0,2,5),true,(81231/500000)⟩⟩, ⟨.polynomial 54,[14, 441, 17, 449, 13],⟨areaIndex (0,2,7),true,(95263/1000000)⟩⟩,
    ⟨.polynomial 43,[35, 11, 449, 12, 410],⟨areaIndex (0,4,1),true,(542827/1000000)⟩⟩, ⟨.polynomial 44,[36, 10, 450, 448, 411],⟨areaIndex (0,4,6),true,(304883/1000000)⟩⟩,
    ⟨.polynomial 52,[1, 444, 452, 12, 16],⟨areaIndex (0,1,7),true,(210383/1000000)⟩⟩, ⟨.polynomial 64,[1, 39, 453, 12, 415],⟨areaIndex (0,6,7),true,(2121/15625)⟩⟩,
    ⟨.polynomial 6,[454, 30, 453, 446, 18],⟨areaIndex (0,7,8),true,(3052/15625)⟩⟩, ⟨.polynomial 30,[4, 21, 454, 436, 410],⟨areaIndex (0,4,5),true,(224773/500000)⟩⟩,
    ⟨.polynomial 46,[453, 9, 34, 433, 417],⟨areaIndex (5,6,8),true,(97637/500000)⟩⟩, ⟨.polynomial 32,[19, 429, 18, 434, 34],⟨areaIndex (0,1,6),true,(145783/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(145783/1000000)⟩, ⟨areaIndex (5,6,8),true,(97637/500000)⟩, ⟨areaIndex (0,4,5),true,(224773/500000)⟩,
    ⟨areaIndex (0,7,8),true,(3052/15625)⟩, ⟨areaIndex (0,6,7),true,(2121/15625)⟩, ⟨areaIndex (0,1,7),true,(210383/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(304883/1000000)⟩, ⟨areaIndex (0,4,1),true,(542827/1000000)⟩, ⟨areaIndex (0,2,7),true,(95263/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(81231/500000)⟩, ⟨areaIndex (0,2,8),true,(14503/100000)⟩, ⟨areaIndex (5,1,8),true,(1517/4000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 10,[439, 429, 437, 434, 35],⟨areaIndex (4,1,7),true,(193037/500000)⟩⟩, ⟨.polynomial 33,[0, 31, 400, 430, 414],⟨areaIndex (1,7,9),true,(127671/1000000)⟩⟩,
    ⟨.polynomial 13,[12, 18, 459, 450, 419],⟨areaIndex (0,3,8),true,(165173/1000000)⟩⟩, ⟨.polynomial 57,[0, 34, 6, 18, 421],⟨areaIndex (3,7,8),true,(319/2000)⟩⟩,
    ⟨.polynomial 36,[461, 15, 23, 28, 417],⟨areaIndex (0,5,8),true,(68727/100000)⟩⟩, ⟨.polynomial 36,[423, 418, 24, 29, 462],⟨areaIndex (5,1,8),false,(517889/1000000)⟩⟩,
    ⟨.polynomial 38,[463, 36, 25, 442, 419],⟨areaIndex (0,8,9),true,(51433/250000)⟩⟩, ⟨.polynomial 63,[24, 439, 0, 8, 425],⟨areaIndex (6,8,9),true,(48479/500000)⟩⟩,
    ⟨.polynomial 47,[24, 0, 22, 444, 412],⟨areaIndex (3,8,9),true,(5543/50000)⟩⟩, ⟨.polynomial 39,[33, 438, 21, 20, 422],⟨areaIndex (5,7,8),true,(45563/200000)⟩⟩,
    ⟨.polynomial 15,[447, 442, 446, 21, 424],⟨areaIndex (1,8,9),true,(75829/500000)⟩⟩, ⟨.polynomial 50,[24, 440, 23, 441, 424],⟨areaIndex (6,7,8),true,(4713/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(4713/50000)⟩, ⟨areaIndex (1,8,9),true,(75829/500000)⟩, ⟨areaIndex (5,7,8),true,(45563/200000)⟩,
    ⟨areaIndex (3,8,9),true,(5543/50000)⟩, ⟨areaIndex (6,8,9),true,(48479/500000)⟩, ⟨areaIndex (0,8,9),true,(51433/250000)⟩,
    ⟨areaIndex (5,1,8),false,(517889/1000000)⟩, ⟨areaIndex (0,5,8),true,(68727/100000)⟩, ⟨areaIndex (3,7,8),true,(319/2000)⟩,
    ⟨areaIndex (0,3,8),true,(165173/1000000)⟩, ⟨areaIndex (1,7,9),true,(127671/1000000)⟩, ⟨areaIndex (4,1,7),true,(193037/500000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 40,[33, 436, 462, 448, 37],⟨areaIndex (4,7,9),true,(33743/250000)⟩⟩, ⟨.polynomial 16,[457, 5, 400, 449, 428],⟨areaIndex (4,6,9),true,(117287/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[11, 434, 425, 424, 423, 422],⟨areaIndex (0,8,9),false,(28471/100000)⟩⟩, ⟨.polynomial 48,[30, 447],⟨areaIndex (4,5,8),true,(122679/250000)⟩⟩,
    ⟨.polynomial 58,[24, 474, 463],⟨areaIndex (0,2,4),true,(281263/1000000)⟩⟩, ⟨.polynomial 0,[437, 10, 453],⟨areaIndex (0,4,9),false,(213367/500000)⟩⟩,
    ⟨.polynomial 1,[476, 468, 5],⟨areaIndex (0,4,9),true,(80243/250000)⟩⟩, ⟨.polynomial 2,[474, 19, 454],⟨areaIndex (0,5,1),true,(331783/1000000)⟩⟩,
    ⟨.polynomial 24,[25, 23, 449],⟨areaIndex (0,1,8),true,(498711/1000000)⟩⟩, ⟨.polynomial 51,[26, 471, 19],⟨areaIndex (0,1,9),true,(215527/500000)⟩⟩,
    ⟨.polynomial 25,[26, 25, 10],⟨areaIndex (0,6,8),true,(106333/250000)⟩⟩, ⟨.polynomial 26,[467, 14, 459],⟨areaIndex (3,4,8),true,(14843/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(14843/50000)⟩, ⟨areaIndex (0,6,8),true,(106333/250000)⟩, ⟨areaIndex (0,1,9),true,(215527/500000)⟩,
    ⟨areaIndex (0,1,8),true,(498711/1000000)⟩, ⟨areaIndex (0,5,1),true,(331783/1000000)⟩, ⟨areaIndex (0,4,9),true,(80243/250000)⟩,
    ⟨areaIndex (0,4,9),false,(213367/500000)⟩, ⟨areaIndex (0,2,4),true,(281263/1000000)⟩, ⟨areaIndex (4,5,8),true,(122679/250000)⟩,
    ⟨areaIndex (0,8,9),false,(28471/100000)⟩, ⟨areaIndex (4,6,9),true,(117287/500000)⟩, ⟨areaIndex (4,7,9),true,(33743/250000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 41,[467, 20, 14],⟨areaIndex (3,5,8),true,(96063/200000)⟩⟩, ⟨.polynomial 42,[467, 21, 13],⟨areaIndex (3,6,8),true,(8669/25000)⟩⟩,
    ⟨.polynomial 4,[12, 462, 18],⟨areaIndex (4,6,8),true,(106133/250000)⟩⟩, ⟨.polynomial 28,[14, 463, 451],⟨areaIndex (4,7,8),true,(80243/250000)⟩⟩,
    ⟨.polynomial 29,[463, 29, 458],⟨areaIndex (5,1,8),true,(190637/500000)⟩⟩, ⟨.polynomial 62,[491, 24, 38, 26, 451],⟨areaIndex (0,2,8),true,(73661/500000)⟩⟩,
    ⟨.polynomial 60,[13, 10, 490, 32, 451],⟨areaIndex (0,2,5),true,(20637/125000)⟩⟩, ⟨.polynomial 43,[33, 10, 488, 11, 449],⟨areaIndex (0,4,1),true,(555247/1000000)⟩⟩,
    ⟨.polynomial 44,[34, 9, 489, 487, 450],⟨areaIndex (0,4,6),true,(39059/125000)⟩⟩, ⟨.polynomial 52,[1, 483, 491, 11, 15],⟨areaIndex (0,1,7),true,(53737/250000)⟩⟩,
    ⟨.polynomial 64,[1, 37, 492, 11, 454],⟨areaIndex (0,6,7),true,(4333/31250)⟩⟩, ⟨.polynomial 6,[493, 28, 492, 485, 17],⟨areaIndex (0,7,8),true,(98041/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(98041/500000)⟩, ⟨areaIndex (0,6,7),true,(4333/31250)⟩, ⟨areaIndex (0,1,7),true,(53737/250000)⟩,
    ⟨areaIndex (0,4,6),true,(39059/125000)⟩, ⟨areaIndex (0,4,1),true,(555247/1000000)⟩, ⟨areaIndex (0,2,5),true,(20637/125000)⟩,
    ⟨areaIndex (0,2,8),true,(73661/500000)⟩, ⟨areaIndex (5,1,8),true,(190637/500000)⟩, ⟨areaIndex (4,7,8),true,(80243/250000)⟩,
    ⟨areaIndex (4,6,8),true,(106133/250000)⟩, ⟨areaIndex (3,6,8),true,(8669/25000)⟩, ⟨areaIndex (3,5,8),true,(96063/200000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 30,[4, 20, 493, 475, 449],⟨areaIndex (0,4,5),true,(28721/62500)⟩⟩, ⟨.polynomial 46,[492, 8, 32, 472, 456],⟨areaIndex (5,6,8),true,(197103/1000000)⟩⟩,
    ⟨.polynomial 32,[18, 468, 17, 473, 32],⟨areaIndex (0,1,6),true,(9321/62500)⟩⟩, ⟨.polynomial 10,[478, 468, 476, 473, 33],⟨areaIndex (4,1,7),true,(15623/40000)⟩⟩,
    ⟨.polynomial 33,[0, 29, 439, 469, 453],⟨areaIndex (1,7,9),true,(128773/1000000)⟩⟩, ⟨.polynomial 13,[11, 17, 498, 489, 458],⟨areaIndex (0,3,8),true,(83259/500000)⟩⟩,
    ⟨.polynomial 57,[0, 32, 6, 17, 460],⟨areaIndex (3,7,8),true,(161419/1000000)⟩⟩, ⟨.polynomial 36,[500, 14, 22, 27, 456],⟨areaIndex (0,5,8),true,(86813/125000)⟩⟩,
    ⟨.polynomial 36,[462, 457, 23, 28, 501],⟨areaIndex (5,1,8),false,(128067/250000)⟩⟩, ⟨.polynomial 36,[463, 458, 502, 16, 29],⟨areaIndex (0,1,8),false,(68397/100000)⟩⟩,
    ⟨.polynomial 38,[503, 35, 25, 482, 459],⟨areaIndex (0,8,9),true,(103379/500000)⟩⟩, ⟨.polynomial 65,[26, 479, 0, 18, 465],⟨areaIndex (1,8,9),true,(152983/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(152983/1000000)⟩, ⟨areaIndex (0,8,9),true,(103379/500000)⟩, ⟨areaIndex (0,1,8),false,(68397/100000)⟩,
    ⟨areaIndex (5,1,8),false,(128067/250000)⟩, ⟨areaIndex (0,5,8),true,(86813/125000)⟩, ⟨areaIndex (3,7,8),true,(161419/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(83259/500000)⟩, ⟨areaIndex (1,7,9),true,(128773/1000000)⟩, ⟨areaIndex (4,1,7),true,(15623/40000)⟩,
    ⟨areaIndex (0,1,6),true,(9321/62500)⟩, ⟨areaIndex (5,6,8),true,(197103/1000000)⟩, ⟨areaIndex (0,4,5),true,(28721/62500)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 63,[25, 480, 1, 10, 466],⟨areaIndex (6,8,9),true,(2453/25000)⟩⟩, ⟨.polynomial 47,[25, 0, 23, 485, 453],⟨areaIndex (3,8,9),true,(112129/1000000)⟩⟩,
    ⟨.polynomial 39,[34, 479, 22, 21, 463],⟨areaIndex (5,7,8),true,(229099/1000000)⟩⟩, ⟨.polynomial 50,[24, 480, 23, 481, 464],⟨areaIndex (6,7,8),true,(47269/500000)⟩⟩,
    ⟨.polynomial 40,[33, 476, 502, 488, 37],⟨areaIndex (4,7,9),true,(135223/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[11, 473, 464, 463, 462, 461],⟨areaIndex (0,8,9),false,(35543/125000)⟩⟩,
    ⟨.polynomial 48,[29, 486],⟨areaIndex (4,5,8),true,(492789/1000000)⟩⟩, ⟨.polynomial 0,[475, 8, 491],⟨areaIndex (0,4,9),false,(106427/250000)⟩⟩,
    ⟨.polynomial 1,[514, 506, 3],⟨areaIndex (0,4,9),true,(321223/1000000)⟩⟩, ⟨.polynomial 2,[512, 18, 492],⟨areaIndex (0,5,1),true,(10473/31250)⟩⟩,
    ⟨.polynomial 53,[476, 22, 7],⟨areaIndex (0,5,7),false,(78657/200000)⟩⟩, ⟨.polynomial 24,[25, 23, 488],⟨areaIndex (0,1,8),true,(50403/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(50403/100000)⟩, ⟨areaIndex (0,5,7),false,(78657/200000)⟩, ⟨areaIndex (0,5,1),true,(10473/31250)⟩,
    ⟨areaIndex (0,4,9),true,(321223/1000000)⟩, ⟨areaIndex (0,4,9),false,(106427/250000)⟩, ⟨areaIndex (4,5,8),true,(492789/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(35543/125000)⟩, ⟨areaIndex (4,7,9),true,(135223/1000000)⟩, ⟨areaIndex (6,7,8),true,(47269/500000)⟩,
    ⟨areaIndex (5,7,8),true,(229099/1000000)⟩, ⟨areaIndex (3,8,9),true,(112129/1000000)⟩, ⟨areaIndex (6,8,9),true,(2453/25000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 51,[26, 510, 19],⟨areaIndex (0,1,9),true,(436721/1000000)⟩⟩, ⟨.polynomial 25,[26, 25, 9],⟨areaIndex (0,6,8),true,(107319/250000)⟩⟩,
    ⟨.polynomial 26,[506, 12, 498],⟨areaIndex (3,4,8),true,(298129/1000000)⟩⟩, ⟨.polynomial 41,[506, 20, 12],⟨areaIndex (3,5,8),true,(241759/500000)⟩⟩,
    ⟨.polynomial 42,[506, 21, 12],⟨areaIndex (3,6,8),true,(348957/1000000)⟩⟩, ⟨.polynomial 28,[12, 501, 489],⟨areaIndex (4,7,8),true,(321223/1000000)⟩⟩,
    ⟨.polynomial 29,[501, 28, 496],⟨areaIndex (5,1,8),true,(383103/1000000)⟩⟩, ⟨.polynomial 62,[529, 23, 36, 25, 489],⟨areaIndex (0,2,8),true,(149481/1000000)⟩⟩,
    ⟨.polynomial 66,[528, 24, 0, 10, 22],⟨areaIndex (0,2,5),true,(6707/40000)⟩⟩, ⟨.polynomial 55,[458, 33, 27, 527, 489],⟨areaIndex (0,3,7),true,(130271/1000000)⟩⟩,
    ⟨.polynomial 43,[33, 10, 527, 12, 488],⟨areaIndex (0,4,1),true,(141791/250000)⟩⟩, ⟨.polynomial 44,[34, 9, 528, 526, 489],⟨areaIndex (0,4,6),true,(159939/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(159939/500000)⟩, ⟨areaIndex (0,4,1),true,(141791/250000)⟩, ⟨areaIndex (0,3,7),true,(130271/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(6707/40000)⟩, ⟨areaIndex (0,2,8),true,(149481/1000000)⟩, ⟨areaIndex (5,1,8),true,(383103/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(321223/1000000)⟩, ⟨areaIndex (3,6,8),true,(348957/1000000)⟩, ⟨areaIndex (3,5,8),true,(241759/500000)⟩,
    ⟨areaIndex (3,4,8),true,(298129/1000000)⟩, ⟨areaIndex (0,6,8),true,(107319/250000)⟩, ⟨areaIndex (0,1,9),true,(436721/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 52,[1, 522, 530, 11, 16],⟨areaIndex (0,1,7),true,(54827/250000)⟩⟩, ⟨.polynomial 64,[1, 37, 531, 11, 493],⟨areaIndex (0,6,7),true,(8843/62500)⟩⟩,
    ⟨.polynomial 6,[532, 27, 531, 524, 18],⟨areaIndex (0,7,8),true,(196779/1000000)⟩⟩, ⟨.polynomial 30,[4, 20, 532, 514, 488],⟨areaIndex (0,4,5),true,(469113/1000000)⟩⟩,
    ⟨.polynomial 67,[5, 512, 19, 513, 496],⟨areaIndex (4,1,9),true,(379997/1000000)⟩⟩, ⟨.polynomial 46,[532, 10, 33, 512, 496],⟨areaIndex (5,6,8),true,(7951/40000)⟩⟩,
    ⟨.polynomial 32,[20, 508, 18, 513, 33],⟨areaIndex (0,1,6),true,(76173/500000)⟩⟩, ⟨.polynomial 10,[518, 508, 516, 513, 34],⟨areaIndex (4,1,7),true,(394861/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 32, 3, 509, 493],⟨areaIndex (1,7,9),true,(130557/1000000)⟩⟩, ⟨.polynomial 56,[11, 515, 8, 524, 22],⟨areaIndex (3,1,7),true,(5771/40000)⟩⟩,
    ⟨.polynomial 13,[14, 19, 539, 530, 499],⟨areaIndex (0,3,8),true,(33559/200000)⟩⟩, ⟨.polynomial 57,[0, 32, 8, 19, 501],⟨areaIndex (3,7,8),true,(163217/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(163217/1000000)⟩, ⟨areaIndex (0,3,8),true,(33559/200000)⟩, ⟨areaIndex (3,1,7),true,(5771/40000)⟩,
    ⟨areaIndex (1,7,9),true,(130557/1000000)⟩, ⟨areaIndex (4,1,7),true,(394861/1000000)⟩, ⟨areaIndex (0,1,6),true,(76173/500000)⟩,
    ⟨areaIndex (5,6,8),true,(7951/40000)⟩, ⟨areaIndex (4,1,9),true,(379997/1000000)⟩, ⟨areaIndex (0,4,5),true,(469113/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(196779/1000000)⟩, ⟨areaIndex (0,6,7),true,(8843/62500)⟩, ⟨areaIndex (0,1,7),true,(54827/250000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 36,[541, 17, 24, 29, 497],⟨areaIndex (0,5,8),true,(701219/1000000)⟩⟩, ⟨.polynomial 36,[503, 498, 25, 30, 542],⟨areaIndex (5,1,8),false,(507001/1000000)⟩⟩,
    ⟨.polynomial 36,[504, 499, 543, 19, 31],⟨areaIndex (0,1,8),false,(678517/1000000)⟩⟩, ⟨.polynomial 68,[544, 9, 25, 32, 505],⟨areaIndex (4,6,8),true,(427009/1000000)⟩⟩,
    ⟨.polynomial 38,[545, 40, 28, 524, 501],⟨areaIndex (0,8,9),true,(208687/1000000)⟩⟩, ⟨.polynomial 65,[29, 521, 0, 22, 507],⟨areaIndex (1,8,9),true,(19369/125000)⟩⟩,
    ⟨.polynomial 63,[28, 522, 1, 12, 508],⟨areaIndex (6,8,9),true,(99459/1000000)⟩⟩, ⟨.polynomial 47,[28, 0, 26, 527, 495],⟨areaIndex (3,8,9),true,(113459/1000000)⟩⟩,
    ⟨.polynomial 39,[37, 521, 26, 25, 505],⟨areaIndex (5,7,8),true,(230293/1000000)⟩⟩, ⟨.polynomial 50,[5, 522, 27, 523, 506],⟨areaIndex (6,7,8),true,(23721/250000)⟩⟩,
    ⟨.polynomial 40,[37, 518, 544, 530, 40],⟨areaIndex (4,7,9),true,(135479/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[12, 515, 506, 505, 504, 503],⟨areaIndex (0,8,9),false,(56799/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(56799/200000)⟩, ⟨areaIndex (4,7,9),true,(135479/1000000)⟩, ⟨areaIndex (6,7,8),true,(23721/250000)⟩,
    ⟨areaIndex (5,7,8),true,(230293/1000000)⟩, ⟨areaIndex (3,8,9),true,(113459/1000000)⟩, ⟨areaIndex (6,8,9),true,(99459/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(19369/125000)⟩, ⟨areaIndex (0,8,9),true,(208687/1000000)⟩, ⟨areaIndex (4,6,8),true,(427009/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(678517/1000000)⟩, ⟨areaIndex (5,1,8),false,(507001/1000000)⟩, ⟨areaIndex (0,5,8),true,(701219/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 48,[32, 528],⟨areaIndex (4,5,8),true,(49471/100000)⟩⟩, ⟨.polynomial 0,[517, 8, 533],⟨areaIndex (0,4,9),false,(423779/1000000)⟩⟩,
    ⟨.polynomial 1,[556, 548, 3],⟨areaIndex (0,4,9),true,(321479/1000000)⟩⟩, ⟨.polynomial 2,[554, 20, 534],⟨areaIndex (0,5,1),true,(169173/500000)⟩⟩,
    ⟨.polynomial 53,[518, 25, 7],⟨areaIndex (0,5,7),false,(195697/500000)⟩⟩, ⟨.polynomial 24,[28, 26, 530],⟨areaIndex (0,1,8),true,(509087/1000000)⟩⟩,
    ⟨.polynomial 51,[29, 552, 21],⟨areaIndex (0,1,9),true,(88573/200000)⟩⟩, ⟨.polynomial 25,[29, 28, 9],⟨areaIndex (0,6,8),true,(433151/1000000)⟩⟩,
    ⟨.polynomial 26,[548, 12, 540],⟨areaIndex (3,4,8),true,(299459/1000000)⟩⟩, ⟨.polynomial 41,[548, 21, 12],⟨areaIndex (3,5,8),true,(48651/100000)⟩⟩,
    ⟨.polynomial 59,[24, 22, 535],⟨areaIndex (3,1,8),true,(100123/250000)⟩⟩, ⟨.polynomial 28,[12, 543, 531],⟨areaIndex (4,7,8),true,(321479/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(321479/1000000)⟩, ⟨areaIndex (3,1,8),true,(100123/250000)⟩, ⟨areaIndex (3,5,8),true,(48651/100000)⟩,
    ⟨areaIndex (3,4,8),true,(299459/1000000)⟩, ⟨areaIndex (0,6,8),true,(433151/1000000)⟩, ⟨areaIndex (0,1,9),true,(88573/200000)⟩,
    ⟨areaIndex (0,1,8),true,(509087/1000000)⟩, ⟨areaIndex (0,5,7),false,(195697/500000)⟩, ⟨areaIndex (0,5,1),true,(169173/500000)⟩,
    ⟨areaIndex (0,4,9),true,(321479/1000000)⟩, ⟨areaIndex (0,4,9),false,(423779/1000000)⟩, ⟨areaIndex (4,5,8),true,(49471/100000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 29,[543, 30, 538],⟨areaIndex (5,1,8),true,(15391/40000)⟩⟩, ⟨.polynomial 62,[571, 24, 40, 26, 531],⟨areaIndex (0,2,8),true,(151539/1000000)⟩⟩,
    ⟨.polynomial 66,[570, 25, 0, 10, 23],⟨areaIndex (0,2,5),true,(171677/1000000)⟩⟩, ⟨.polynomial 55,[500, 36, 28, 569, 531],⟨areaIndex (0,3,7),true,(130821/1000000)⟩⟩,
    ⟨.polynomial 43,[36, 10, 569, 12, 530],⟨areaIndex (0,4,1),true,(289341/500000)⟩⟩, ⟨.polynomial 44,[37, 9, 570, 568, 531],⟨areaIndex (0,4,6),true,(163561/500000)⟩⟩,
    ⟨.polynomial 52,[1, 564, 572, 11, 16],⟨areaIndex (0,1,7),true,(112091/500000)⟩⟩, ⟨.polynomial 64,[1, 40, 573, 11, 535],⟨areaIndex (0,6,7),true,(144257/1000000)⟩⟩,
    ⟨.polynomial 6,[574, 27, 573, 566, 18],⟨areaIndex (0,7,8),true,(99049/500000)⟩⟩, ⟨.polynomial 30,[4, 20, 574, 556, 530],⟨areaIndex (0,4,5),true,(14949/31250)⟩⟩,
    ⟨.polynomial 67,[5, 554, 19, 555, 538],⟨areaIndex (4,1,9),true,(190859/500000)⟩⟩, ⟨.polynomial 46,[574, 10, 34, 554, 538],⟨areaIndex (5,6,8),true,(100161/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(100161/500000)⟩, ⟨areaIndex (4,1,9),true,(190859/500000)⟩, ⟨areaIndex (0,4,5),true,(14949/31250)⟩,
    ⟨areaIndex (0,7,8),true,(99049/500000)⟩, ⟨areaIndex (0,6,7),true,(144257/1000000)⟩, ⟨areaIndex (0,1,7),true,(112091/500000)⟩,
    ⟨areaIndex (0,4,6),true,(163561/500000)⟩, ⟨areaIndex (0,4,1),true,(289341/500000)⟩, ⟨areaIndex (0,3,7),true,(130821/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(171677/1000000)⟩, ⟨areaIndex (0,2,8),true,(151539/1000000)⟩, ⟨areaIndex (5,1,8),true,(15391/40000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 32,[20, 550, 18, 555, 34],⟨areaIndex (0,1,6),true,(31089/200000)⟩⟩, ⟨.polynomial 10,[560, 550, 558, 555, 35],⟨areaIndex (4,1,7),true,(398963/1000000)⟩⟩,
    ⟨.polynomial 33,[0, 32, 3, 551, 535],⟨areaIndex (1,7,9),true,(66351/500000)⟩⟩, ⟨.polynomial 56,[11, 557, 8, 566, 22],⟨areaIndex (3,1,7),true,(73261/500000)⟩⟩,
    ⟨.polynomial 13,[14, 19, 581, 572, 541],⟨areaIndex (0,3,8),true,(169049/1000000)⟩⟩, ⟨.polynomial 57,[0, 32, 8, 19, 543],⟨areaIndex (3,7,8),true,(82659/500000)⟩⟩,
    ⟨.polynomial 36,[583, 17, 24, 29, 539],⟨areaIndex (0,5,8),true,(707533/1000000)⟩⟩, ⟨.polynomial 36,[545, 540, 25, 30, 584],⟨areaIndex (5,1,8),false,(502001/1000000)⟩⟩,
    ⟨.polynomial 36,[546, 541, 585, 19, 31],⟨areaIndex (0,1,8),false,(10524/15625)⟩⟩, ⟨.polynomial 68,[586, 9, 25, 32, 547],⟨areaIndex (4,6,8),true,(43167/100000)⟩⟩,
    ⟨.polynomial 38,[587, 40, 28, 566, 543],⟨areaIndex (0,8,9),true,(211191/1000000)⟩⟩, ⟨.polynomial 65,[29, 563, 0, 22, 549],⟨areaIndex (1,8,9),true,(15713/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(15713/100000)⟩, ⟨areaIndex (0,8,9),true,(211191/1000000)⟩, ⟨areaIndex (4,6,8),true,(43167/100000)⟩,
    ⟨areaIndex (0,1,8),false,(10524/15625)⟩, ⟨areaIndex (5,1,8),false,(502001/1000000)⟩, ⟨areaIndex (0,5,8),true,(707533/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(82659/500000)⟩, ⟨areaIndex (0,3,8),true,(169049/1000000)⟩, ⟨areaIndex (3,1,7),true,(73261/500000)⟩,
    ⟨areaIndex (1,7,9),true,(66351/500000)⟩, ⟨areaIndex (4,1,7),true,(398963/1000000)⟩, ⟨areaIndex (0,1,6),true,(31089/200000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 61,[27, 0, 25, 568, 545],⟨areaIndex (3,8,9),true,(28737/250000)⟩⟩, ⟨.polynomial 39,[36, 562, 25, 24, 546],⟨areaIndex (5,7,8),true,(57851/250000)⟩⟩,
    ⟨.polynomial 50,[4, 563, 26, 564, 547],⟨areaIndex (6,7,8),true,(23877/250000)⟩⟩, ⟨.polynomial 40,[36, 559, 585, 571, 39],⟨areaIndex (4,7,9),true,(135729/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[11, 556, 547, 546, 545, 544],⟨areaIndex (0,8,9),false,(283653/1000000)⟩⟩, ⟨.polynomial 48,[31, 569],⟨areaIndex (4,5,8),true,(248253/500000)⟩⟩,
    ⟨.polynomial 0,[558, 7, 574],⟨areaIndex (0,4,9),false,(16851/40000)⟩⟩, ⟨.polynomial 1,[597, 589, 3],⟨areaIndex (0,4,9),true,(321729/1000000)⟩⟩,
    ⟨.polynomial 2,[595, 19, 575],⟨areaIndex (0,5,1),true,(68289/200000)⟩⟩, ⟨.polynomial 53,[559, 24, 7],⟨areaIndex (0,5,7),false,(97241/250000)⟩⟩,
    ⟨.polynomial 24,[27, 25, 571],⟨areaIndex (0,1,8),true,(6441/12500)⟩⟩, ⟨.polynomial 51,[28, 593, 20],⟨areaIndex (0,1,9),true,(112471/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(112471/250000)⟩, ⟨areaIndex (0,1,8),true,(6441/12500)⟩, ⟨areaIndex (0,5,7),false,(97241/250000)⟩,
    ⟨areaIndex (0,5,1),true,(68289/200000)⟩, ⟨areaIndex (0,4,9),true,(321729/1000000)⟩, ⟨areaIndex (0,4,9),false,(16851/40000)⟩,
    ⟨areaIndex (4,5,8),true,(248253/500000)⟩, ⟨areaIndex (0,8,9),false,(283653/1000000)⟩, ⟨areaIndex (4,7,9),true,(135729/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(23877/250000)⟩, ⟨areaIndex (5,7,8),true,(57851/250000)⟩, ⟨areaIndex (3,8,9),true,(28737/250000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 25,[28, 27, 9],⟨areaIndex (0,6,8),true,(437863/1000000)⟩⟩, ⟨.polynomial 26,[589, 12, 581],⟨areaIndex (3,4,8),true,(75237/250000)⟩⟩,
    ⟨.polynomial 41,[589, 20, 12],⟨areaIndex (3,5,8),true,(244861/500000)⟩⟩, ⟨.polynomial 59,[23, 21, 576],⟨areaIndex (3,1,8),true,(10121/25000)⟩⟩,
    ⟨.polynomial 28,[12, 584, 572],⟨areaIndex (4,7,8),true,(321729/1000000)⟩⟩, ⟨.polynomial 29,[584, 29, 579],⟨areaIndex (5,1,8),true,(193161/500000)⟩⟩,
    ⟨.polynomial 62,[612, 23, 39, 25, 572],⟨areaIndex (0,2,8),true,(38483/250000)⟩⟩, ⟨.polynomial 66,[611, 24, 0, 10, 22],⟨areaIndex (0,2,5),true,(175729/1000000)⟩⟩,
    ⟨.polynomial 55,[541, 35, 27, 610, 572],⟨areaIndex (0,3,7),true,(26343/200000)⟩⟩, ⟨.polynomial 43,[35, 10, 610, 12, 571],⟨areaIndex (0,4,1),true,(295343/500000)⟩⟩,
    ⟨.polynomial 44,[36, 9, 611, 609, 572],⟨areaIndex (0,4,6),true,(167387/500000)⟩⟩, ⟨.polynomial 52,[1, 605, 613, 11, 16],⟨areaIndex (0,1,7),true,(114857/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114857/500000)⟩, ⟨areaIndex (0,4,6),true,(167387/500000)⟩, ⟨areaIndex (0,4,1),true,(295343/500000)⟩,
    ⟨areaIndex (0,3,7),true,(26343/200000)⟩, ⟨areaIndex (0,2,5),true,(175729/1000000)⟩, ⟨areaIndex (0,2,8),true,(38483/250000)⟩,
    ⟨areaIndex (5,1,8),true,(193161/500000)⟩, ⟨areaIndex (4,7,8),true,(321729/1000000)⟩, ⟨areaIndex (3,1,8),true,(10121/25000)⟩,
    ⟨areaIndex (3,5,8),true,(244861/500000)⟩, ⟨areaIndex (3,4,8),true,(75237/250000)⟩, ⟨areaIndex (0,6,8),true,(437863/1000000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 64,[1, 39, 614, 11, 576],⟨areaIndex (0,6,7),true,(29509/200000)⟩⟩, ⟨.polynomial 6,[615, 26, 614, 607, 18],⟨areaIndex (0,7,8),true,(49957/250000)⟩⟩,
    ⟨.polynomial 30,[4, 20, 615, 597, 571],⟨areaIndex (0,4,5),true,(487913/1000000)⟩⟩, ⟨.polynomial 67,[5, 595, 19, 596, 579],⟨areaIndex (4,1,9),true,(47937/125000)⟩⟩,
    ⟨.polynomial 46,[615, 10, 33, 595, 579],⟨areaIndex (5,6,8),true,(50443/250000)⟩⟩, ⟨.polynomial 32,[20, 591, 18, 596, 33],⟨areaIndex (0,1,6),true,(31743/200000)⟩⟩,
    ⟨.polynomial 10,[601, 591, 599, 596, 34],⟨areaIndex (4,1,7),true,(402937/1000000)⟩⟩, ⟨.polynomial 33,[0, 31, 3, 592, 576],⟨areaIndex (1,7,9),true,(134963/1000000)⟩⟩,
    ⟨.polynomial 56,[11, 598, 8, 607, 22],⟨areaIndex (3,1,7),true,(149401/1000000)⟩⟩, ⟨.polynomial 13,[14, 19, 622, 613, 582],⟨areaIndex (0,3,8),true,(170503/1000000)⟩⟩,
    ⟨.polynomial 57,[0, 32, 8, 19, 584],⟨areaIndex (3,7,8),true,(167771/1000000)⟩⟩, ⟨.polynomial 36,[624, 17, 24, 29, 580],⟨areaIndex (0,5,8),true,(178609/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(178609/250000)⟩, ⟨areaIndex (3,7,8),true,(167771/1000000)⟩, ⟨areaIndex (0,3,8),true,(170503/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(149401/1000000)⟩, ⟨areaIndex (1,7,9),true,(134963/1000000)⟩, ⟨areaIndex (4,1,7),true,(402937/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(31743/200000)⟩, ⟨areaIndex (5,6,8),true,(50443/250000)⟩, ⟨areaIndex (4,1,9),true,(47937/125000)⟩,
    ⟨areaIndex (0,4,5),true,(487913/1000000)⟩, ⟨areaIndex (0,7,8),true,(49957/250000)⟩, ⟨areaIndex (0,6,7),true,(29509/200000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 36,[586, 581, 25, 30, 625],⟨areaIndex (5,1,8),false,(496253/1000000)⟩⟩, ⟨.polynomial 36,[587, 582, 626, 19, 31],⟨areaIndex (0,1,8),false,(334469/500000)⟩⟩,
    ⟨.polynomial 68,[627, 9, 25, 32, 588],⟨areaIndex (4,6,8),true,(436709/1000000)⟩⟩, ⟨.polynomial 38,[628, 39, 28, 607, 584],⟨areaIndex (0,8,9),true,(107019/500000)⟩⟩,
    ⟨.polynomial 65,[29, 604, 0, 22, 590],⟨areaIndex (1,8,9),true,(159577/1000000)⟩⟩, ⟨.polynomial 61,[27, 0, 25, 609, 586],⟨areaIndex (3,8,9),true,(58411/500000)⟩⟩,
    ⟨.polynomial 39,[36, 603, 25, 24, 587],⟨areaIndex (5,7,8),true,(232441/1000000)⟩⟩, ⟨.polynomial 50,[4, 604, 26, 605, 588],⟨areaIndex (6,7,8),true,(48089/500000)⟩⟩,
    ⟨.polynomial 40,[36, 600, 626, 612, 39],⟨areaIndex (4,7,9),true,(5439/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[11, 597, 588, 587, 586, 585],⟨areaIndex (0,8,9),false,(283257/1000000)⟩⟩,
    ⟨.polynomial 48,[31, 610],⟨areaIndex (4,5,8),true,(498433/1000000)⟩⟩, ⟨.polynomial 0,[599, 7, 615],⟨areaIndex (0,4,9),false,(104607/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(104607/250000)⟩, ⟨areaIndex (4,5,8),true,(498433/1000000)⟩, ⟨areaIndex (0,8,9),false,(283257/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(5439/40000)⟩, ⟨areaIndex (6,7,8),true,(48089/500000)⟩, ⟨areaIndex (5,7,8),true,(232441/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(58411/500000)⟩, ⟨areaIndex (1,8,9),true,(159577/1000000)⟩, ⟨areaIndex (0,8,9),true,(107019/500000)⟩,
    ⟨areaIndex (4,6,8),true,(436709/1000000)⟩, ⟨areaIndex (0,1,8),false,(334469/500000)⟩, ⟨areaIndex (5,1,8),false,(496253/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 1,[638, 630, 3],⟨areaIndex (0,4,9),true,(12879/40000)⟩⟩, ⟨.polynomial 2,[636, 19, 616],⟨areaIndex (0,5,1),true,(68943/200000)⟩⟩,
    ⟨.polynomial 53,[600, 24, 7],⟨areaIndex (0,5,7),false,(386197/1000000)⟩⟩, ⟨.polynomial 24,[27, 25, 612],⟨areaIndex (0,1,8),true,(261271/500000)⟩⟩,
    ⟨.polynomial 51,[28, 634, 20],⟨areaIndex (0,1,9),true,(457677/1000000)⟩⟩, ⟨.polynomial 25,[28, 27, 9],⟨areaIndex (0,6,8),true,(443551/1000000)⟩⟩,
    ⟨.polynomial 26,[630, 12, 622],⟨areaIndex (3,4,8),true,(151411/500000)⟩⟩, ⟨.polynomial 41,[630, 20, 12],⟨areaIndex (3,5,8),true,(123303/250000)⟩⟩,
    ⟨.polynomial 59,[23, 21, 617],⟨areaIndex (3,1,8),true,(102543/250000)⟩⟩, ⟨.polynomial 28,[12, 625, 613],⟨areaIndex (4,7,8),true,(12879/40000)⟩⟩,
    ⟨.polynomial 29,[625, 29, 620],⟨areaIndex (5,1,8),true,(96943/250000)⟩⟩, ⟨.polynomial 62,[653, 23, 39, 25, 613],⟨areaIndex (0,2,8),true,(156501/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(156501/1000000)⟩, ⟨areaIndex (5,1,8),true,(96943/250000)⟩, ⟨areaIndex (4,7,8),true,(12879/40000)⟩,
    ⟨areaIndex (3,1,8),true,(102543/250000)⟩, ⟨areaIndex (3,5,8),true,(123303/250000)⟩, ⟨areaIndex (3,4,8),true,(151411/500000)⟩,
    ⟨areaIndex (0,6,8),true,(443551/1000000)⟩, ⟨areaIndex (0,1,9),true,(457677/1000000)⟩, ⟨areaIndex (0,1,8),true,(261271/500000)⟩,
    ⟨areaIndex (0,5,7),false,(386197/1000000)⟩, ⟨areaIndex (0,5,1),true,(68943/200000)⟩, ⟨areaIndex (0,4,9),true,(12879/40000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 66,[652, 24, 0, 10, 22],⟨areaIndex (0,2,5),true,(179973/1000000)⟩⟩, ⟨.polynomial 55,[582, 35, 27, 651, 613],⟨areaIndex (0,3,7),true,(66431/500000)⟩⟩,
    ⟨.polynomial 43,[35, 10, 651, 12, 612],⟨areaIndex (0,4,1),true,(603797/1000000)⟩⟩, ⟨.polynomial 44,[36, 9, 652, 650, 613],⟨areaIndex (0,4,6),true,(343271/1000000)⟩⟩,
    ⟨.polynomial 69,[37, 38, 654, 28, 616],⟨areaIndex (0,5,7),true,(11299/50000)⟩⟩, ⟨.polynomial 52,[2, 647, 655, 12, 17],⟨areaIndex (0,1,7),true,(235923/1000000)⟩⟩,
    ⟨.polynomial 64,[2, 40, 656, 12, 618],⟨areaIndex (0,6,7),true,(151413/1000000)⟩⟩, ⟨.polynomial 6,[657, 27, 656, 649, 19],⟨areaIndex (0,7,8),true,(10091/50000)⟩⟩,
    ⟨.polynomial 30,[5, 21, 657, 639, 613],⟨areaIndex (0,4,5),true,(3987/8000)⟩⟩, ⟨.polynomial 67,[6, 637, 20, 638, 621],⟨areaIndex (4,1,9),true,(96353/250000)⟩⟩,
    ⟨.polynomial 70,[657, 636, 5, 637, 621],⟨areaIndex (5,6,7),true,(23287/250000)⟩⟩, ⟨.polynomial 46,[658, 12, 35, 638, 622],⟨areaIndex (5,6,8),true,(203313/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(203313/1000000)⟩, ⟨areaIndex (5,6,7),true,(23287/250000)⟩, ⟨areaIndex (4,1,9),true,(96353/250000)⟩,
    ⟨areaIndex (0,4,5),true,(3987/8000)⟩, ⟨areaIndex (0,7,8),true,(10091/50000)⟩, ⟨areaIndex (0,6,7),true,(151413/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(235923/1000000)⟩, ⟨areaIndex (0,5,7),true,(11299/50000)⟩, ⟨areaIndex (0,4,6),true,(343271/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(603797/1000000)⟩, ⟨areaIndex (0,3,7),true,(66431/500000)⟩, ⟨areaIndex (0,2,5),true,(179973/1000000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 32,[22, 634, 20, 639, 35],⟨areaIndex (0,1,6),true,(162527/1000000)⟩⟩, ⟨.polynomial 10,[644, 634, 642, 639, 36],⟨areaIndex (4,1,7),true,(101901/250000)⟩⟩,
    ⟨.polynomial 33,[0, 33, 4, 635, 619],⟨areaIndex (1,7,9),true,(68783/500000)⟩⟩, ⟨.polynomial 56,[13, 641, 9, 650, 24],⟨areaIndex (3,1,7),true,(30559/200000)⟩⟩,
    ⟨.polynomial 13,[16, 21, 665, 656, 625],⟨areaIndex (0,3,8),true,(172143/1000000)⟩⟩, ⟨.polynomial 57,[0, 34, 9, 21, 627],⟨areaIndex (3,7,8),true,(34101/200000)⟩⟩,
    ⟨.polynomial 36,[667, 19, 26, 31, 623],⟨areaIndex (0,5,8),true,(361049/500000)⟩⟩, ⟨.polynomial 36,[629, 624, 27, 32, 668],⟨areaIndex (5,1,8),false,(489607/1000000)⟩⟩,
    ⟨.polynomial 36,[630, 625, 669, 21, 33],⟨areaIndex (0,1,8),false,(664333/1000000)⟩⟩, ⟨.polynomial 68,[670, 9, 27, 34, 631],⟨areaIndex (4,6,8),true,(44251/100000)⟩⟩,
    ⟨.polynomial 38,[671, 41, 30, 650, 627],⟨areaIndex (0,8,9),true,(108637/500000)⟩⟩, ⟨.polynomial 65,[31, 647, 0, 24, 633],⟨areaIndex (1,8,9),true,(81157/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(81157/500000)⟩, ⟨areaIndex (0,8,9),true,(108637/500000)⟩, ⟨areaIndex (4,6,8),true,(44251/100000)⟩,
    ⟨areaIndex (0,1,8),false,(664333/1000000)⟩, ⟨areaIndex (5,1,8),false,(489607/1000000)⟩, ⟨areaIndex (0,5,8),true,(361049/500000)⟩,
    ⟨areaIndex (3,7,8),true,(34101/200000)⟩, ⟨areaIndex (0,3,8),true,(172143/1000000)⟩, ⟨areaIndex (3,1,7),true,(30559/200000)⟩,
    ⟨areaIndex (1,7,9),true,(68783/500000)⟩, ⟨areaIndex (4,1,7),true,(101901/250000)⟩, ⟨areaIndex (0,1,6),true,(162527/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 61,[29, 0, 27, 652, 629],⟨areaIndex (3,8,9),true,(29759/250000)⟩⟩, ⟨.polynomial 39,[38, 646, 27, 26, 630],⟨areaIndex (5,7,8),true,(58363/250000)⟩⟩,
    ⟨.polynomial 50,[4, 647, 28, 648, 631],⟨areaIndex (6,7,8),true,(19389/200000)⟩⟩, ⟨.polynomial 40,[38, 643, 669, 655, 41],⟨areaIndex (4,7,9),true,(68123/500000)⟩⟩,
    ⟨.polynomial 48,[32, 652],⟨areaIndex (4,5,8),true,(500527/1000000)⟩⟩, ⟨.polynomial 0,[641, 6, 657],⟨areaIndex (0,4,9),false,(51899/125000)⟩⟩,
    ⟨.polynomial 1,[680, 672, 2],⟨areaIndex (0,4,9),true,(161123/500000)⟩⟩, ⟨.polynomial 2,[678, 18, 658],⟨areaIndex (0,5,1),true,(348527/1000000)⟩⟩,
    ⟨.polynomial 53,[642, 24, 6],⟨areaIndex (0,5,7),false,(191597/500000)⟩⟩, ⟨.polynomial 24,[27, 25, 654],⟨areaIndex (0,1,8),true,(530743/1000000)⟩⟩,
    ⟨.polynomial 24,[13, 26, 655],⟨areaIndex (0,1,7),false,(369513/1000000)⟩⟩, ⟨.polynomial 51,[29, 677, 20],⟨areaIndex (0,1,9),true,(466489/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(466489/1000000)⟩, ⟨areaIndex (0,1,7),false,(369513/1000000)⟩, ⟨areaIndex (0,1,8),true,(530743/1000000)⟩,
    ⟨areaIndex (0,5,7),false,(191597/500000)⟩, ⟨areaIndex (0,5,1),true,(348527/1000000)⟩, ⟨areaIndex (0,4,9),true,(161123/500000)⟩,
    ⟨areaIndex (0,4,9),false,(51899/125000)⟩, ⟨areaIndex (4,5,8),true,(500527/1000000)⟩, ⟨areaIndex (4,7,9),true,(68123/500000)⟩,
    ⟨areaIndex (6,7,8),true,(19389/200000)⟩, ⟨areaIndex (5,7,8),true,(58363/250000)⟩, ⟨areaIndex (3,8,9),true,(29759/250000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 25,[29, 28, 9],⟨areaIndex (0,6,8),true,(225089/500000)⟩⟩, ⟨.polynomial 26,[673, 12, 665],⟨areaIndex (3,4,8),true,(76259/250000)⟩⟩,
    ⟨.polynomial 41,[673, 20, 12],⟨areaIndex (3,5,8),true,(496957/1000000)⟩⟩, ⟨.polynomial 59,[23, 21, 660],⟨areaIndex (3,1,8),true,(4163/10000)⟩⟩,
    ⟨.polynomial 71,[667, 29, 663],⟨areaIndex (5,1,7),true,(69787/250000)⟩⟩, ⟨.polynomial 29,[668, 29, 663],⟨areaIndex (5,1,8),true,(389313/1000000)⟩⟩,
    ⟨.polynomial 62,[696, 23, 41, 25, 656],⟨areaIndex (0,2,8),true,(9957/62500)⟩⟩, ⟨.polynomial 66,[695, 24, 0, 11, 22],⟨areaIndex (0,2,5),true,(36933/200000)⟩⟩,
    ⟨.polynomial 55,[625, 36, 27, 694, 656],⟨areaIndex (0,3,7),true,(134179/1000000)⟩⟩, ⟨.polynomial 43,[36, 11, 694, 13, 655],⟨areaIndex (0,4,1),true,(309351/500000)⟩⟩,
    ⟨.polynomial 44,[37, 9, 695, 693, 656],⟨areaIndex (0,4,6),true,(22061/62500)⟩⟩, ⟨.polynomial 69,[38, 39, 697, 28, 659],⟨areaIndex (0,5,7),true,(231213/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(231213/1000000)⟩, ⟨areaIndex (0,4,6),true,(22061/62500)⟩, ⟨areaIndex (0,4,1),true,(309351/500000)⟩,
    ⟨areaIndex (0,3,7),true,(134179/1000000)⟩, ⟨areaIndex (0,2,5),true,(36933/200000)⟩, ⟨areaIndex (0,2,8),true,(9957/62500)⟩,
    ⟨areaIndex (5,1,8),true,(389313/1000000)⟩, ⟨areaIndex (5,1,7),true,(69787/250000)⟩, ⟨areaIndex (3,1,8),true,(4163/10000)⟩,
    ⟨areaIndex (3,5,8),true,(496957/1000000)⟩, ⟨areaIndex (3,4,8),true,(76259/250000)⟩, ⟨areaIndex (0,6,8),true,(225089/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 52,[2, 690, 698, 12, 18],⟨areaIndex (0,1,7),true,(121537/500000)⟩⟩, ⟨.polynomial 64,[2, 41, 699, 12, 661],⟨areaIndex (0,6,7),true,(31181/200000)⟩⟩,
    ⟨.polynomial 6,[700, 27, 699, 692, 20],⟨areaIndex (0,7,8),true,(102059/500000)⟩⟩, ⟨.polynomial 30,[5, 22, 700, 682, 656],⟨areaIndex (0,4,5),true,(7973/15625)⟩⟩,
    ⟨.polynomial 67,[6, 680, 21, 681, 664],⟨areaIndex (4,1,9),true,(193791/500000)⟩⟩, ⟨.polynomial 70,[700, 12, 5, 680, 664],⟨areaIndex (5,6,7),true,(94141/1000000)⟩⟩,
    ⟨.polynomial 46,[701, 12, 35, 681, 665],⟨areaIndex (5,6,8),true,(20501/100000)⟩⟩, ⟨.polynomial 32,[23, 677, 21, 682, 35],⟨areaIndex (0,1,6),true,(33403/200000)⟩⟩,
    ⟨.polynomial 10,[687, 677, 685, 15, 36],⟨areaIndex (4,1,7),true,(413347/1000000)⟩⟩, ⟨.polynomial 33,[0, 33, 4, 678, 662],⟨areaIndex (1,7,9),true,(70317/500000)⟩⟩,
    ⟨.polynomial 56,[13, 17, 9, 693, 25],⟨areaIndex (3,1,7),true,(156739/1000000)⟩⟩, ⟨.polynomial 12,[709, 1, 701, 2, 24],⟨areaIndex (4,7,9),true,(139427/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(139427/1000000)⟩, ⟨areaIndex (3,1,7),true,(156739/1000000)⟩, ⟨areaIndex (1,7,9),true,(70317/500000)⟩,
    ⟨areaIndex (4,1,7),true,(413347/1000000)⟩, ⟨areaIndex (0,1,6),true,(33403/200000)⟩, ⟨areaIndex (5,6,8),true,(20501/100000)⟩,
    ⟨areaIndex (5,6,7),true,(94141/1000000)⟩, ⟨areaIndex (4,1,9),true,(193791/500000)⟩, ⟨areaIndex (0,4,5),true,(7973/15625)⟩,
    ⟨areaIndex (0,7,8),true,(102059/500000)⟩, ⟨areaIndex (0,6,7),true,(31181/200000)⟩, ⟨areaIndex (0,1,7),true,(121537/500000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 13,[17, 22, 709, 700, 669],⟨areaIndex (0,3,8),true,(34799/200000)⟩⟩, ⟨.polynomial 57,[0, 35, 10, 22, 671],⟨areaIndex (3,7,8),true,(34713/200000)⟩⟩,
    ⟨.polynomial 36,[711, 20, 28, 33, 667],⟨areaIndex (0,5,8),true,(365323/500000)⟩⟩, ⟨.polynomial 36,[673, 668, 29, 34, 712],⟨areaIndex (5,1,8),false,(96423/200000)⟩⟩,
    ⟨.polynomial 36,[674, 669, 713, 22, 35],⟨areaIndex (0,1,8),false,(659417/1000000)⟩⟩, ⟨.polynomial 68,[714, 10, 28, 36, 675],⟨areaIndex (4,6,8),true,(28071/62500)⟩⟩,
    ⟨.polynomial 72,[715, 40, 15, 37, 676],⟨areaIndex (4,7,8),true,(322777/1000000)⟩⟩, ⟨.polynomial 38,[716, 43, 33, 695, 672],⟨areaIndex (0,8,9),true,(27613/125000)⟩⟩,
    ⟨.polynomial 65,[34, 692, 0, 26, 678],⟨areaIndex (1,8,9),true,(82691/500000)⟩⟩, ⟨.polynomial 61,[31, 0, 29, 697, 674],⟨areaIndex (3,8,9),true,(6079/50000)⟩⟩,
    ⟨.polynomial 39,[41, 691, 3, 28, 675],⟨areaIndex (5,7,8),true,(11741/50000)⟩⟩, ⟨.polynomial 50,[5, 692, 4, 693, 676],⟨areaIndex (6,7,8),true,(97887/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(97887/1000000)⟩, ⟨areaIndex (5,7,8),true,(11741/50000)⟩, ⟨areaIndex (3,8,9),true,(6079/50000)⟩,
    ⟨areaIndex (1,8,9),true,(82691/500000)⟩, ⟨areaIndex (0,8,9),true,(27613/125000)⟩, ⟨areaIndex (4,7,8),true,(322777/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(28071/62500)⟩, ⟨areaIndex (0,1,8),false,(659417/1000000)⟩, ⟨areaIndex (5,1,8),false,(96423/200000)⟩,
    ⟨areaIndex (0,5,8),true,(365323/500000)⟩, ⟨areaIndex (3,7,8),true,(34713/200000)⟩, ⟨areaIndex (0,3,8),true,(34799/200000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 48,[33, 696],⟨areaIndex (4,5,8),true,(251387/500000)⟩⟩, ⟨.polynomial 0,[685, 5, 701],⟨areaIndex (0,4,9),false,(205781/500000)⟩⟩,
    ⟨.polynomial 1,[724, 716, 14],⟨areaIndex (0,4,9),true,(325427/1000000)⟩⟩, ⟨.polynomial 2,[722, 19, 702],⟨areaIndex (0,5,1),true,(70603/200000)⟩⟩,
    ⟨.polynomial 24,[27, 25, 697],⟨areaIndex (0,1,8),true,(16881/31250)⟩⟩, ⟨.polynomial 24,[12, 26, 698],⟨areaIndex (0,1,7),false,(362299/1000000)⟩⟩,
    ⟨.polynomial 51,[29, 720, 20],⟨areaIndex (0,1,9),true,(119177/250000)⟩⟩, ⟨.polynomial 25,[29, 28, 7],⟨areaIndex (0,6,8),true,(45791/100000)⟩⟩,
    ⟨.polynomial 26,[716, 10, 708],⟨areaIndex (3,4,8),true,(15379/50000)⟩⟩, ⟨.polynomial 41,[716, 19, 10],⟨areaIndex (3,5,8),true,(100277/200000)⟩⟩,
    ⟨.polynomial 59,[23, 20, 703],⟨areaIndex (3,1,8),true,(52913/125000)⟩⟩, ⟨.polynomial 71,[710, 29, 706],⟨areaIndex (5,1,7),true,(280141/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(280141/1000000)⟩, ⟨areaIndex (3,1,8),true,(52913/125000)⟩, ⟨areaIndex (3,5,8),true,(100277/200000)⟩,
    ⟨areaIndex (3,4,8),true,(15379/50000)⟩, ⟨areaIndex (0,6,8),true,(45791/100000)⟩, ⟨areaIndex (0,1,9),true,(119177/250000)⟩,
    ⟨areaIndex (0,1,7),false,(362299/1000000)⟩, ⟨areaIndex (0,1,8),true,(16881/31250)⟩, ⟨areaIndex (0,5,1),true,(70603/200000)⟩,
    ⟨areaIndex (0,4,9),true,(325427/1000000)⟩, ⟨areaIndex (0,4,9),false,(205781/500000)⟩, ⟨areaIndex (4,5,8),true,(251387/500000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 29,[711, 29, 706],⟨areaIndex (5,1,8),true,(39101/100000)⟩⟩, ⟨.polynomial 29,[21, 712, 707],⟨areaIndex (5,6,8),false,(59223/200000)⟩⟩,
    ⟨.polynomial 62,[740, 23, 42, 25, 700],⟨areaIndex (0,2,8),true,(40617/250000)⟩⟩, ⟨.polynomial 66,[739, 24, 0, 11, 22],⟨areaIndex (0,2,5),true,(190021/1000000)⟩⟩,
    ⟨.polynomial 43,[36, 11, 737, 12, 698],⟨areaIndex (0,4,1),true,(636113/1000000)⟩⟩, ⟨.polynomial 44,[37, 9, 738, 736, 699],⟨areaIndex (0,4,6),true,(364341/1000000)⟩⟩,
    ⟨.polynomial 69,[38, 39, 740, 27, 702],⟨areaIndex (0,5,7),true,(118617/500000)⟩⟩, ⟨.polynomial 52,[2, 733, 741, 12, 17],⟨areaIndex (0,1,7),true,(125731/500000)⟩⟩,
    ⟨.polynomial 64,[2, 41, 742, 12, 704],⟨areaIndex (0,6,7),true,(40303/250000)⟩⟩, ⟨.polynomial 6,[743, 25, 742, 735, 19],⟨areaIndex (0,7,8),true,(206739/1000000)⟩⟩,
    ⟨.polynomial 30,[5, 21, 743, 725, 699],⟨areaIndex (0,4,5),true,(65513/125000)⟩⟩, ⟨.polynomial 67,[6, 723, 20, 724, 707],⟨areaIndex (4,1,9),true,(392857/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(392857/1000000)⟩, ⟨areaIndex (0,4,5),true,(65513/125000)⟩, ⟨areaIndex (0,7,8),true,(206739/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(40303/250000)⟩, ⟨areaIndex (0,1,7),true,(125731/500000)⟩, ⟨areaIndex (0,5,7),true,(118617/500000)⟩,
    ⟨areaIndex (0,4,6),true,(364341/1000000)⟩, ⟨areaIndex (0,4,1),true,(636113/1000000)⟩, ⟨areaIndex (0,2,5),true,(190021/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(40617/250000)⟩, ⟨areaIndex (5,6,8),false,(59223/200000)⟩, ⟨areaIndex (5,1,8),true,(39101/100000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 70,[743, 12, 5, 723, 707],⟨areaIndex (5,6,7),true,(47717/500000)⟩⟩, ⟨.polynomial 46,[744, 12, 34, 724, 708],⟨areaIndex (5,6,8),true,(2069/10000)⟩⟩,
    ⟨.polynomial 9,[711, 34, 21, 729, 727],⟨areaIndex (0,5,1),false,(7753/15625)⟩⟩, ⟨.polynomial 10,[730, 720, 728, 15, 35],⟨areaIndex (4,1,7),true,(1053/2500)⟩⟩,
    ⟨.polynomial 33,[0, 31, 4, 721, 705],⟨areaIndex (1,7,9),true,(144803/1000000)⟩⟩, ⟨.polynomial 11,[748, 723, 21, 728, 15],⟨areaIndex (0,1,6),true,(86511/500000)⟩⟩,
    ⟨.polynomial 12,[752, 1, 744, 2, 24],⟨areaIndex (4,7,9),true,(145289/1000000)⟩⟩, ⟨.polynomial 13,[16, 22, 752, 743, 712],⟨areaIndex (0,3,8),true,(176111/1000000)⟩⟩,
    ⟨.polynomial 57,[0, 33, 10, 22, 714],⟨areaIndex (3,7,8),true,(177173/1000000)⟩⟩, ⟨.polynomial 36,[754, 20, 28, 32, 710],⟨areaIndex (0,5,8),true,(185089/250000)⟩⟩,
    ⟨.polynomial 36,[716, 711, 29, 33, 755],⟨areaIndex (5,1,8),false,(473551/1000000)⟩⟩, ⟨.polynomial 36,[717, 712, 756, 22, 34],⟨areaIndex (0,1,8),false,(654127/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(654127/1000000)⟩, ⟨areaIndex (5,1,8),false,(473551/1000000)⟩, ⟨areaIndex (0,5,8),true,(185089/250000)⟩,
    ⟨areaIndex (3,7,8),true,(177173/1000000)⟩, ⟨areaIndex (0,3,8),true,(176111/1000000)⟩, ⟨areaIndex (4,7,9),true,(145289/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(86511/500000)⟩, ⟨areaIndex (1,7,9),true,(144803/1000000)⟩, ⟨areaIndex (4,1,7),true,(1053/2500)⟩,
    ⟨areaIndex (0,5,1),false,(7753/15625)⟩, ⟨areaIndex (5,6,8),true,(2069/10000)⟩, ⟨areaIndex (5,6,7),true,(47717/500000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 68,[757, 10, 28, 35, 718],⟨areaIndex (4,6,8),true,(18269/40000)⟩⟩, ⟨.polynomial 72,[758, 38, 15, 36, 719],⟨areaIndex (4,7,8),true,(326107/1000000)⟩⟩,
    ⟨.polynomial 38,[759, 41, 33, 738, 715],⟨areaIndex (0,8,9),true,(112503/500000)⟩⟩, ⟨.polynomial 65,[34, 735, 0, 26, 721],⟨areaIndex (1,8,9),true,(168873/1000000)⟩⟩,
    ⟨.polynomial 61,[31, 0, 29, 740, 717],⟨areaIndex (3,8,9),true,(62253/500000)⟩⟩, ⟨.polynomial 39,[40, 734, 3, 28, 718],⟨areaIndex (5,7,8),true,(237627/1000000)⟩⟩,
    ⟨.polynomial 50,[5, 735, 4, 736, 719],⟨areaIndex (6,7,8),true,(12409/125000)⟩⟩, ⟨.polynomial 48,[33, 739],⟨areaIndex (4,5,8),true,(505431/1000000)⟩⟩,
    ⟨.polynomial 0,[728, 5, 744],⟨areaIndex (0,4,9),false,(20373/50000)⟩⟩, ⟨.polynomial 1,[767, 759, 14],⟨areaIndex (0,4,9),true,(331289/1000000)⟩⟩,
    ⟨.polynomial 2,[765, 16, 745],⟨areaIndex (0,5,1),true,(179511/500000)⟩⟩, ⟨.polynomial 24,[27, 25, 740],⟨areaIndex (0,1,8),true,(551201/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(551201/1000000)⟩, ⟨areaIndex (0,5,1),true,(179511/500000)⟩, ⟨areaIndex (0,4,9),true,(331289/1000000)⟩,
    ⟨areaIndex (0,4,9),false,(20373/50000)⟩, ⟨areaIndex (4,5,8),true,(505431/1000000)⟩, ⟨areaIndex (6,7,8),true,(12409/125000)⟩,
    ⟨areaIndex (5,7,8),true,(237627/1000000)⟩, ⟨areaIndex (3,8,9),true,(62253/500000)⟩, ⟨areaIndex (1,8,9),true,(168873/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(112503/500000)⟩, ⟨areaIndex (4,7,8),true,(326107/1000000)⟩, ⟨areaIndex (4,6,8),true,(18269/40000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 24,[12, 26, 741],⟨areaIndex (0,1,7),false,(88597/250000)⟩⟩, ⟨.polynomial 51,[29, 763, 20],⟨areaIndex (0,1,9),true,(97853/200000)⟩⟩,
    ⟨.polynomial 25,[29, 28, 7],⟨areaIndex (0,6,8),true,(467223/1000000)⟩⟩, ⟨.polynomial 26,[759, 10, 751],⟨areaIndex (3,4,8),true,(155253/500000)⟩⟩,
    ⟨.polynomial 41,[759, 19, 10],⟨areaIndex (3,5,8),true,(2539/5000)⟩⟩, ⟨.polynomial 28,[22, 753, 741],⟨areaIndex (4,7,8),true,(331289/1000000)⟩⟩,
    ⟨.polynomial 71,[753, 29, 749],⟨areaIndex (5,1,7),true,(140717/500000)⟩⟩, ⟨.polynomial 29,[754, 29, 749],⟨areaIndex (5,1,8),true,(3929/10000)⟩⟩,
    ⟨.polynomial 29,[21, 755, 750],⟨areaIndex (5,6,8),false,(287551/1000000)⟩⟩, ⟨.polynomial 62,[783, 23, 41, 25, 743],⟨areaIndex (0,2,8),true,(1661/10000)⟩⟩,
    ⟨.polynomial 43,[35, 10, 779, 11, 740],⟨areaIndex (0,4,1),true,(131477/200000)⟩⟩, ⟨.polynomial 69,[36, 37, 781, 25, 743],⟨areaIndex (0,5,7),true,(30533/125000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(30533/125000)⟩, ⟨areaIndex (0,4,1),true,(131477/200000)⟩, ⟨areaIndex (0,2,8),true,(1661/10000)⟩,
    ⟨areaIndex (5,6,8),false,(287551/1000000)⟩, ⟨areaIndex (5,1,8),true,(3929/10000)⟩, ⟨areaIndex (5,1,7),true,(140717/500000)⟩,
    ⟨areaIndex (4,7,8),true,(331289/1000000)⟩, ⟨areaIndex (3,5,8),true,(2539/5000)⟩, ⟨areaIndex (3,4,8),true,(155253/500000)⟩,
    ⟨areaIndex (0,6,8),true,(467223/1000000)⟩, ⟨areaIndex (0,1,9),true,(97853/200000)⟩, ⟨areaIndex (0,1,7),false,(88597/250000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 52,[1, 774, 782, 10, 15],⟨areaIndex (0,1,7),true,(52343/200000)⟩⟩, ⟨.polynomial 6,[783, 22, 782, 775, 16],⟨areaIndex (0,7,8),true,(52439/250000)⟩⟩,
    ⟨.polynomial 30,[3, 18, 783, 765, 739],⟨areaIndex (0,4,5),true,(541069/1000000)⟩⟩, ⟨.polynomial 67,[4, 763, 17, 764, 747],⟨areaIndex (4,1,9),true,(50149/125000)⟩⟩,
    ⟨.polynomial 70,[783, 9, 4, 763, 37],⟨areaIndex (5,6,7),true,(9853/100000)⟩⟩, ⟨.polynomial 46,[784, 9, 31, 764, 38],⟨areaIndex (5,6,8),true,(212403/1000000)⟩⟩,
    ⟨.polynomial 9,[751, 31, 18, 769, 767],⟨areaIndex (0,5,1),false,(484617/1000000)⟩⟩, ⟨.polynomial 10,[770, 760, 768, 12, 32],⟨areaIndex (4,1,7),true,(53839/125000)⟩⟩,
    ⟨.polynomial 33,[0, 28, 4, 761, 745],⟨areaIndex (1,7,9),true,(30011/200000)⟩⟩, ⟨.polynomial 11,[788, 763, 18, 768, 12],⟨areaIndex (0,1,6),true,(181187/1000000)⟩⟩,
    ⟨.polynomial 12,[792, 1, 784, 2, 21],⟨areaIndex (4,7,9),true,(152407/1000000)⟩⟩, ⟨.polynomial 13,[13, 19, 792, 783, 752],⟨areaIndex (0,3,8),true,(178577/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(178577/1000000)⟩, ⟨areaIndex (4,7,9),true,(152407/1000000)⟩, ⟨areaIndex (0,1,6),true,(181187/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(30011/200000)⟩, ⟨areaIndex (4,1,7),true,(53839/125000)⟩, ⟨areaIndex (0,5,1),false,(484617/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(212403/1000000)⟩, ⟨areaIndex (5,6,7),true,(9853/100000)⟩, ⟨areaIndex (4,1,9),true,(50149/125000)⟩,
    ⟨areaIndex (0,4,5),true,(541069/1000000)⟩, ⟨areaIndex (0,7,8),true,(52439/250000)⟩, ⟨areaIndex (0,1,7),true,(52343/200000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
  decide +kernel

def areaSteps62 : List Step :=
  [⟨.polynomial 57,[0, 30, 10, 19, 754],⟨areaIndex (3,7,8),true,(36397/200000)⟩⟩, ⟨.polynomial 36,[794, 17, 25, 29, 750],⟨areaIndex (0,5,8),true,(93961/125000)⟩⟩,
    ⟨.polynomial 36,[756, 751, 26, 30, 795],⟨areaIndex (5,1,8),false,(231733/500000)⟩⟩, ⟨.polynomial 38,[796, 35, 27, 775, 752],⟨areaIndex (0,8,9),true,(45941/200000)⟩⟩,
    ⟨.polynomial 65,[28, 772, 0, 20, 758],⟨areaIndex (1,8,9),true,(1729/10000)⟩⟩, ⟨.polynomial 39,[33, 770, 23, 21, 754],⟨areaIndex (5,7,8),true,(241581/1000000)⟩⟩,
    ⟨.polynomial 48,[25, 774],⟨areaIndex (4,5,8),true,(3183/6250)⟩⟩, ⟨.polynomial 0,[763, 3, 779],⟨areaIndex (0,4,9),false,(402761/1000000)⟩⟩,
    ⟨.polynomial 1,[802, 794, 9],⟨areaIndex (0,4,9),true,(338407/1000000)⟩⟩, ⟨.polynomial 2,[800, 11, 780],⟨areaIndex (0,5,1),true,(367187/1000000)⟩⟩,
    ⟨.polynomial 24,[21, 20, 775],⟨areaIndex (0,1,8),true,(564471/1000000)⟩⟩, ⟨.polynomial 51,[22, 797, 14],⟨areaIndex (0,1,9),true,(50477/100000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(50477/100000)⟩, ⟨areaIndex (0,1,8),true,(564471/1000000)⟩, ⟨areaIndex (0,5,1),true,(367187/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(338407/1000000)⟩, ⟨areaIndex (0,4,9),false,(402761/1000000)⟩, ⟨areaIndex (4,5,8),true,(3183/6250)⟩,
    ⟨areaIndex (5,7,8),true,(241581/1000000)⟩, ⟨areaIndex (1,8,9),true,(1729/10000)⟩, ⟨areaIndex (0,8,9),true,(45941/200000)⟩,
    ⟨areaIndex (5,1,8),false,(231733/500000)⟩, ⟨areaIndex (0,5,8),true,(93961/125000)⟩, ⟨areaIndex (3,7,8),true,(36397/200000)⟩] ++ state61

theorem areaSteps62_checked : replay facts clauses state61 areaSteps62 = some state62 := by
  decide +kernel

def areaSteps63 : List Step :=
  [⟨.polynomial 41,[791, 11, 6],⟨areaIndex (3,5,8),true,(258283/500000)⟩⟩, ⟨.polynomial 71,[784, 20, 780],⟨areaIndex (5,1,7),true,(28453/100000)⟩⟩,
    ⟨.polynomial 29,[785, 20, 780],⟨areaIndex (5,1,8),true,(398403/1000000)⟩⟩, ⟨.polynomial 29,[12, 786, 781],⟨areaIndex (5,6,8),false,(138733/500000)⟩⟩,
    ⟨.polynomial 43,[25, 5, 809, 6, 770],⟨areaIndex (0,4,1),true,(684507/1000000)⟩⟩, ⟨.polynomial 52,[0, 803, 811, 5, 9],⟨areaIndex (0,1,7),true,(274611/1000000)⟩⟩,
    ⟨.polynomial 6,[812, 14, 811, 804, 10],⟨areaIndex (0,7,8),true,(213289/1000000)⟩⟩, ⟨.polynomial 30,[2, 12, 812, 794, 768],⟨areaIndex (0,4,5),true,(281677/500000)⟩⟩,
    ⟨.polynomial 67,[3, 792, 11, 793, 776],⟨areaIndex (4,1,9),true,(205739/500000)⟩⟩, ⟨.polynomial 46,[812, 6, 19, 792, 5],⟨areaIndex (0,5,1),true,(385483/1000000)⟩⟩,
    ⟨.polynomial 46,[813, 7, 20, 793, 27],⟨areaIndex (5,6,8),true,(220707/1000000)⟩⟩, ⟨.polynomial 10,[798, 788, 796, 9, 20],⟨areaIndex (4,1,7),true,(5559/12500)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(5559/12500)⟩, ⟨areaIndex (5,6,8),true,(220707/1000000)⟩, ⟨areaIndex (0,5,1),true,(385483/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(205739/500000)⟩, ⟨areaIndex (0,4,5),true,(281677/500000)⟩, ⟨areaIndex (0,7,8),true,(213289/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(274611/1000000)⟩, ⟨areaIndex (0,4,1),true,(684507/1000000)⟩, ⟨areaIndex (5,6,8),false,(138733/500000)⟩,
    ⟨areaIndex (5,1,8),true,(398403/1000000)⟩, ⟨areaIndex (5,1,7),true,(28453/100000)⟩, ⟨areaIndex (3,5,8),true,(258283/500000)⟩] ++ state62

theorem areaSteps63_checked : replay facts clauses state62 areaSteps63 = some state63 := by
  decide +kernel

def areaSteps64 : List Step :=
  [⟨.polynomial 33,[0, 19, 3, 789, 773],⟨areaIndex (1,7,9),true,(157027/1000000)⟩⟩, ⟨.polynomial 36,[818, 10, 14, 18, 774],⟨areaIndex (0,5,8),true,(192251/250000)⟩⟩,
    ⟨.polynomial 36,[780, 775, 15, 19, 819],⟨areaIndex (5,1,8),false,(450671/1000000)⟩⟩, ⟨.polynomial 36,[781, 776, 820, 12, 16],⟨areaIndex (4,5,8),false,(573541/1000000)⟩⟩,
    ⟨.polynomial 73,[821, 796, 2, 800, 0],⟨areaIndex (0,8,9),true,(118613/500000)⟩⟩, ⟨.polynomial 48,[16, 797],⟨areaIndex (4,5,8),true,(514539/1000000)⟩⟩,
    ⟨.polynomial 0,[786, 1, 802],⟨areaIndex (0,4,9),false,(9881/25000)⟩⟩, ⟨.polynomial 24,[13, 12, 796],⟨areaIndex (0,1,8),true,(5809/10000)⟩⟩,
    ⟨.polynomial 51,[14, 818, 7],⟨areaIndex (0,1,9),true,(262319/500000)⟩⟩, ⟨.polynomial 29,[804, 10, 799],⟨areaIndex (5,1,8),true,(406707/1000000)⟩⟩,
    ⟨.polynomial 29,[7, 805, 800],⟨areaIndex (5,6,8),false,(264671/1000000)⟩⟩, ⟨.polynomial 43,[15, 3, 828, 13, 789],⟨areaIndex (0,4,1),true,(363349/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(363349/500000)⟩, ⟨areaIndex (5,6,8),false,(264671/1000000)⟩, ⟨areaIndex (5,1,8),true,(406707/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(262319/500000)⟩, ⟨areaIndex (0,1,8),true,(5809/10000)⟩, ⟨areaIndex (0,4,9),false,(9881/25000)⟩,
    ⟨areaIndex (4,5,8),true,(514539/1000000)⟩, ⟨areaIndex (0,8,9),true,(118613/500000)⟩, ⟨areaIndex (4,5,8),false,(573541/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(450671/1000000)⟩, ⟨areaIndex (0,5,8),true,(192251/250000)⟩, ⟨areaIndex (1,7,9),true,(157027/1000000)⟩] ++ state63

theorem areaSteps64_checked : replay facts clauses state63 areaSteps64 = some state64 := by
  decide +kernel

def areaSteps65 : List Step :=
  [⟨.polynomial 52,[0, 822, 830, 3, 5],⟨areaIndex (0,1,7),true,(294439/1000000)⟩⟩, ⟨.polynomial 6,[831, 8, 830, 823, 6],⟨areaIndex (0,7,8),true,(219117/1000000)⟩⟩,
    ⟨.polynomial 46,[829, 4, 12, 809, 3],⟨areaIndex (0,5,1),true,(1291/3125)⟩⟩, ⟨.polynomial 9,[0, 812, 7, 814, 796],⟨areaIndex (5,1,8),true,(208151/500000)⟩⟩,
    ⟨.polynomial 36,[794, 789, 833, 0, 10],⟨areaIndex (0,1,8),false,(605057/1000000)⟩⟩, ⟨.polynomial 24,[4, 3, 806],⟨areaIndex (0,1,8),true,(151639/250000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(151639/250000)⟩, ⟨areaIndex (0,1,8),false,(605057/1000000)⟩, ⟨areaIndex (5,1,8),true,(208151/500000)⟩,
    ⟨areaIndex (0,5,1),true,(1291/3125)⟩, ⟨areaIndex (0,7,8),true,(219117/1000000)⟩, ⟨areaIndex (0,1,7),true,(294439/1000000)⟩] ++ state64

theorem areaSteps65_checked : replay facts clauses state64 areaSteps65 = some state65 := by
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
  have hb59 := replay_sound hs hx hrel hb58 areaSteps59_checked
  have hb60 := replay_sound hs hx hrel hb59 areaSteps60_checked
  have hb61 := replay_sound hs hx hrel hb60 areaSteps61_checked
  have hb62 := replay_sound hs hx hrel hb61 areaSteps62_checked
  have hb63 := replay_sound hs hx hrel hb62 areaSteps63_checked
  have hb64 := replay_sound hs hx hrel hb63 areaSteps64_checked
  have hb65 := replay_sound hs hx hrel hb64 areaSteps65_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,1,8)) (low := (151639/250000)) (high := (605057/1000000)) hb65
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmmmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
