module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmm

/-! Scalar-area row `rmm` of the six-contact BIRR proof. -/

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

namespace rmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (1,8,9),false,(82452851856455649001/413089442311150000000)⟩, ⟨areaIndex (3,6,8),false,(66213614666233493/146644594250000000)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (2,6,8),false,(1614143075756399/2526093666250000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (1,8,9) false ((82452851856455649001/413089442311150000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,6,8) false ((66213614666233493/146644594250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,6,8) false ((1614143075756399/2526093666250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.originalDomain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,1,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,6,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨1,2,3,6,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨6,2,3,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨8,2,1,6,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨8,3,4,1,6⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨9,3,1,6,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.affine (2,3,1,6))

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.affine (3,4,6,9))

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.affine (3,4,8,9))

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.affine (3,1,8,9))

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.affine (3,6,8,9))

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.affine (4,6,8,9))

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.affine (1,6,8,9))

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.quad (4,1,9,8) [7] false)

def clause24 : Clause := [(rel24.index facts true).getD []]

def terms25 : SignedPoly := [(1,[(4,5,8)]), (1,[(3,4,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause25.Holds (areaVars W) := by
  apply signed_clause hs terms25 _ (by decide +kernel)
  simpa [terms25,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.1

def terms26 : SignedPoly := [(1,[(4,1,8)]), (1,[(3,4,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : clause26.Holds (areaVars W) := by
  apply signed_clause hs terms26 _ (by decide +kernel)
  simpa [terms26,SignedPoly.evaluate,Bracket.eval,TwoLowerSide.vertices,sixConfig,nConfig]
    using p.right_comparison.2

def terms27 : SignedPoly := [(-5,[(5,8,3)]), (-3,[(5,8,4)]), (11,[(5,8,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply signed_clause hs terms27 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).1
  change min (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + min (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + min (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) ≤ 11*sarea (W 5) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms28 : SignedPoly := [(-5,[(1,8,3)]), (-3,[(1,8,4)]), (11,[(1,8,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply signed_clause hs terms28 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).1
  change min (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + min (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + min (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) ≤ 11*sarea (W 1) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel29 : Relation := (.fan (2,1,8) 9)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨1,3,5,6,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨6,3,4,5,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨6,3,5,1,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,2,3,5,1⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨8,2,5,1,6⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨8,3,4,5,6⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,2,1,6,8⟩)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.affine (2,1,6,8))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (2,1,6,9))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (2,1,8,9))

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.affine (2,6,8,9))

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.affine (4,5,8,9))

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.affine (4,1,8,9))

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨3,4,5,6,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨3,4,1,6,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨5,3,4,1,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨8,2,4,5,6⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨9,3,5,6,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.affine (3,4,5,8))

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (3,4,1,8))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.affine (3,4,1,9))

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.affine (3,4,6,8))

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.affine (3,5,6,9))

def clause66 : Clause := [(rel66.index facts false).getD []]

def terms67 : SignedPoly := [(-5,[(1,9,3)]), (-3,[(1,9,4)]), (-3,[(1,9,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply signed_clause hs terms67 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 9)).1
  change min (3*sarea (W 1) (W 9) (W 3)) (5*sarea (W 1) (W 9) (W 3)) + min (3*sarea (W 1) (W 9) (W 4)) (5*sarea (W 1) (W 9) (W 4)) + min (3*sarea (W 1) (W 9) (W 8)) (5*sarea (W 1) (W 9) (W 8)) ≤ 11*sarea (W 1) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 9) (W 3) ≤ 3*sarea (W 1) (W 9) (W 3) := by
    have hd : sarea (W 1) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 9) (W 4) ≤ 5*sarea (W 1) (W 9) (W 4) := by
    have hd : 0 < sarea (W 1) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (1,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 1) (W 9) (W 8) ≤ 5*sarea (W 1) (W 9) (W 8) := by
    have hd : 0 < sarea (W 1) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (1,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms68 : SignedPoly := [(-5,[(6,9,3)]), (-3,[(6,9,4)]), (-3,[(6,9,8)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply signed_clause hs terms68 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 9)).1
  change min (3*sarea (W 6) (W 9) (W 3)) (5*sarea (W 6) (W 9) (W 3)) + min (3*sarea (W 6) (W 9) (W 4)) (5*sarea (W 6) (W 9) (W 4)) + min (3*sarea (W 6) (W 9) (W 8)) (5*sarea (W 6) (W 9) (W 8)) ≤ 11*sarea (W 6) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 6) (W 9) (W 3) ≤ 3*sarea (W 6) (W 9) (W 3) := by
    have hd : sarea (W 6) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 9) (W 4) ≤ 5*sarea (W 6) (W 9) (W 4) := by
    have hd : 0 < sarea (W 6) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (6,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 6) (W 9) (W 8) ≤ 5*sarea (W 6) (W 9) (W 8) := by
    have hd : 0 < sarea (W 6) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (6,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel69 : Relation := (.fan (3,1,8) 9)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨3,4,5,1,6⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨4,3,5,6,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨5,2,3,4,8⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨5,3,4,1,6⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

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
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (4,1,9,8) [7] false (by decide +kernel),
    clause25_holds p hs,
    clause26_holds p hs,
    clause27_holds p hs,
    clause28_holds p hs,
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    clause67_holds p hs,
    clause68_holds p hs,
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[14, 33, 25],⟨areaIndex (2,3,6),false,(3263/10000)⟩⟩, ⟨.polynomial 1,[11, 34, 32],⟨areaIndex (1,6,8),false,(111037/200000)⟩⟩,
    ⟨.polynomial 2,[10, 29, 24],⟨areaIndex (4,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[8, 25, 18],⟨areaIndex (3,6,9),false,(10621/40000)⟩⟩,
    ⟨.polynomial 4,[41, 32, 40, 33, 10],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 5,[0, 25, 40, 33, 17],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩,
    ⟨.polynomial 6,[41, 31, 39, 0, 20],⟨areaIndex (4,1,6),true,(193093/1000000)⟩⟩, ⟨.polynomial 7,[40, 31, 39, 32, 21],⟨areaIndex (1,6,8),true,(22079/125000)⟩⟩,
    ⟨.polynomial 8,[41, 31, 39, 33, 6],⟨areaIndex (2,3,6),true,(93471/1000000)⟩⟩, ⟨.polynomial 9,[41, 24, 39, 1, 13],⟨areaIndex (2,6,8),true,(202827/500000)⟩⟩,
    ⟨.polynomial 9,[42, 25, 40, 2, 19],⟨areaIndex (1,8,9),true,(63357/500000)⟩⟩, ⟨.polynomial 10,[39, 3, 34, 31, 17],⟨areaIndex (4,6,8),true,(205227/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(205227/1000000)⟩, ⟨areaIndex (1,8,9),true,(63357/500000)⟩, ⟨areaIndex (2,6,8),true,(202827/500000)⟩,
    ⟨areaIndex (2,3,6),true,(93471/1000000)⟩, ⟨areaIndex (1,6,8),true,(22079/125000)⟩, ⟨areaIndex (4,1,6),true,(193093/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (3,6,9),false,(10621/40000)⟩,
    ⟨areaIndex (4,8,9),false,(146261/1000000)⟩, ⟨areaIndex (1,6,8),false,(111037/200000)⟩, ⟨areaIndex (2,3,6),false,(3263/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[40, 27, 34, 0, 17],⟨areaIndex (4,8,9),true,(19947/200000)⟩⟩, ⟨.polynomial 12,[33, 28, 0, 5, 17],⟨areaIndex (4,6,8),true,(54563/250000)⟩⟩,
    ⟨.polynomial 13,[41, 3, 36, 33, 11],⟨areaIndex (3,1,9),true,(257973/1000000)⟩⟩, ⟨.polynomial 14,[11, 12, 42, 30, 37],⟨areaIndex (4,6,9),false,(324591/1000000)⟩⟩,
    ⟨.polynomial 15,[1, 31, 38, 32, 20],⟨areaIndex (3,6,9),true,(163529/1000000)⟩⟩, ⟨.polynomial 15,[13, 21, 2, 32, 39],⟨areaIndex (1,6,9),false,(77977/250000)⟩⟩,
    ⟨.polynomial 16,[9, 51, 43],⟨areaIndex (2,3,1),true,(279471/1000000)⟩⟩, ⟨.polynomial 17,[46, 15, 3],⟨areaIndex (3,4,6),false,(124279/250000)⟩⟩,
    ⟨.polynomial 18,[47, 42, 7],⟨areaIndex (3,4,8),true,(57147/200000)⟩⟩, ⟨.polynomial 19,[6, 43, 10],⟨areaIndex (3,1,8),true,(477687/1000000)⟩⟩,
    ⟨.polynomial 19,[28, 44, 11],⟨areaIndex (3,1,9),false,(79941/200000)⟩⟩, ⟨.polynomial 20,[6, 45, 38],⟨areaIndex (3,6,8),true,(349529/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(349529/1000000)⟩, ⟨areaIndex (3,1,9),false,(79941/200000)⟩, ⟨areaIndex (3,1,8),true,(477687/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(57147/200000)⟩, ⟨areaIndex (3,4,6),false,(124279/250000)⟩, ⟨areaIndex (2,3,1),true,(279471/1000000)⟩,
    ⟨areaIndex (1,6,9),false,(77977/250000)⟩, ⟨areaIndex (3,6,9),true,(163529/1000000)⟩, ⟨areaIndex (4,6,9),false,(324591/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(257973/1000000)⟩, ⟨areaIndex (4,6,8),true,(54563/250000)⟩, ⟨areaIndex (4,8,9),true,(19947/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[8, 21, 39],⟨areaIndex (4,6,8),false,(94463/250000)⟩⟩, ⟨.polynomial 22,[7, 29, 40],⟨areaIndex (1,6,8),false,(418509/1000000)⟩⟩,
    ⟨.polynomial 23,[34],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩, ⟨.polynomial 24,[24],⟨areaIndex (4,1,9),true,(302739/1000000)⟩⟩,
    ⟨.polynomial 25,[7],⟨areaIndex (4,5,8),true,(57147/200000)⟩⟩, ⟨.polynomial 26,[8],⟨areaIndex (4,1,8),true,(57147/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[11, 65, 62, 33, 32, 31, 30],⟨areaIndex (2,1,9),true,(505577/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[38, 2, 34, 33, 32, 31],⟨areaIndex (5,8,9),false,(47397/250000)⟩⟩,
    ⟨.polynomial 27,[3, 49],⟨areaIndex (3,5,8),true,(376041/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[58, 26, 25, 36, 35, 34, 33],⟨areaIndex (1,6,9),true,(71553/500000)⟩⟩,
    ⟨.polynomial 28,[40, 23],⟨areaIndex (4,1,8),false,(283873/500000)⟩⟩, ⟨.polynomial 29,[4, 65, 24],⟨areaIndex (2,1,8),true,(725291/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(725291/1000000)⟩, ⟨areaIndex (4,1,8),false,(283873/500000)⟩, ⟨areaIndex (1,6,9),true,(71553/500000)⟩,
    ⟨areaIndex (3,5,8),true,(376041/1000000)⟩, ⟨areaIndex (5,8,9),false,(47397/250000)⟩, ⟨areaIndex (2,1,9),true,(505577/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(57147/200000)⟩, ⟨areaIndex (4,5,8),true,(57147/200000)⟩, ⟨areaIndex (4,1,9),true,(302739/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(411739/1000000)⟩, ⟨areaIndex (1,6,8),false,(418509/1000000)⟩, ⟨areaIndex (4,6,8),false,(94463/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 30,[62, 12, 3, 61, 42],⟨areaIndex (3,5,6),true,(108937/1000000)⟩⟩, ⟨.polynomial 31,[58, 23, 8, 30, 2],⟨areaIndex (4,5,6),true,(13293/100000)⟩⟩,
    ⟨.polynomial 6,[73, 63, 71, 11, 52],⟨areaIndex (4,1,6),true,(200729/1000000)⟩⟩, ⟨.polynomial 7,[72, 17, 3, 64, 53],⟨areaIndex (1,6,8),true,(218381/1000000)⟩⟩,
    ⟨.polynomial 32,[74, 10, 4, 61, 53],⟨areaIndex (5,1,8),true,(94941/1000000)⟩⟩, ⟨.polynomial 33,[66, 0, 19, 59, 15],⟨areaIndex (3,5,1),true,(127247/1000000)⟩⟩,
    ⟨.polynomial 8,[75, 18, 32, 67, 16],⟨areaIndex (2,3,6),true,(83907/500000)⟩⟩, ⟨.polynomial 34,[6, 29, 19, 5, 23],⟨areaIndex (5,6,8),true,(35323/250000)⟩⟩,
    ⟨.polynomial 35,[69, 0, 20, 62, 18],⟨areaIndex (3,5,6),true,(27267/250000)⟩⟩, ⟨.polynomial 36,[81, 4, 9, 12, 51],⟨areaIndex (2,5,8),true,(454569/1000000)⟩⟩,
    ⟨.polynomial 37,[0, 6, 36, 5, 56],⟨areaIndex (5,6,8),true,(148603/1000000)⟩⟩, ⟨.polynomial 38,[26, 0, 23, 18, 22],⟨areaIndex (3,5,8),true,(376691/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(376691/1000000)⟩, ⟨areaIndex (5,6,8),true,(148603/1000000)⟩, ⟨areaIndex (2,5,8),true,(454569/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(27267/250000)⟩, ⟨areaIndex (5,6,8),true,(35323/250000)⟩, ⟨areaIndex (2,3,6),true,(83907/500000)⟩,
    ⟨areaIndex (3,5,1),true,(127247/1000000)⟩, ⟨areaIndex (5,1,8),true,(94941/1000000)⟩, ⟨areaIndex (1,6,8),true,(218381/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(200729/1000000)⟩, ⟨areaIndex (4,5,6),true,(13293/100000)⟩, ⟨areaIndex (3,5,6),true,(108937/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 10,[27, 8, 24, 18, 54],⟨areaIndex (4,6,8),true,(130987/500000)⟩⟩, ⟨.polynomial 11,[28, 64, 71, 0, 54],⟨areaIndex (4,8,9),true,(112811/1000000)⟩⟩,
    ⟨.polynomial 39,[2, 10, 26, 9, 56],⟨areaIndex (5,6,8),true,(186379/1000000)⟩⟩, ⟨.polynomial 40,[29, 66, 73, 11, 56],⟨areaIndex (1,8,9),true,(17921/125000)⟩⟩,
    ⟨.polynomial 41,[23, 67, 2, 1, 27],⟨areaIndex (5,8,9),true,(31493/250000)⟩⟩, ⟨.polynomial 41,[28, 21, 24, 68, 3],⟨areaIndex (5,6,8),false,(79891/200000)⟩⟩,
    ⟨.polynomial 42,[23, 69, 84, 20, 58],⟨areaIndex (2,6,9),true,(302241/1000000)⟩⟩, ⟨.polynomial 13,[82, 3, 77, 27, 52],⟨areaIndex (3,1,9),true,(35457/125000)⟩⟩,
    ⟨.polynomial 13,[33, 53, 83, 4, 78],⟨areaIndex (4,1,9),false,(7582/15625)⟩⟩, ⟨.polynomial 15,[1, 72, 79, 23, 61],⟨areaIndex (3,6,9),true,(198841/1000000)⟩⟩,
    ⟨.polynomial 15,[2, 73, 80, 24, 54],⟨areaIndex (1,8,9),true,(149473/1000000)⟩⟩, ⟨.polynomial 16,[16, 92, 84],⟨areaIndex (2,3,1),true,(176907/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(176907/500000)⟩, ⟨areaIndex (1,8,9),true,(149473/1000000)⟩, ⟨areaIndex (3,6,9),true,(198841/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(7582/15625)⟩, ⟨areaIndex (3,1,9),true,(35457/125000)⟩, ⟨areaIndex (2,6,9),true,(302241/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(79891/200000)⟩, ⟨areaIndex (5,8,9),true,(31493/250000)⟩, ⟨areaIndex (1,8,9),true,(17921/125000)⟩,
    ⟨areaIndex (5,6,8),true,(186379/1000000)⟩, ⟨areaIndex (4,8,9),true,(112811/1000000)⟩, ⟨areaIndex (4,6,8),true,(130987/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 43,[93, 70, 20],⟨areaIndex (2,6,8),false,(153951/250000)⟩⟩, ⟨.polynomial 44,[94, 6, 27],⟨areaIndex (2,1,9),true,(538347/1000000)⟩⟩,
    ⟨.polynomial 45,[0, 92, 3],⟨areaIndex (2,1,8),true,(39041/50000)⟩⟩, ⟨.polynomial 46,[8, 93, 78],⟨areaIndex (2,6,8),true,(488241/1000000)⟩⟩,
    ⟨.polynomial 18,[91, 86, 14],⟨areaIndex (3,4,8),true,(298811/1000000)⟩⟩, ⟨.polynomial 19,[9, 87, 6],⟨areaIndex (3,1,8),true,(526129/1000000)⟩⟩,
    ⟨.polynomial 19,[72, 88, 7],⟨areaIndex (3,1,9),false,(188473/500000)⟩⟩, ⟨.polynomial 20,[9, 89, 82],⟨areaIndex (3,6,8),true,(384841/1000000)⟩⟩,
    ⟨.polynomial 47,[39, 65, 15],⟨areaIndex (4,5,9),true,(132723/500000)⟩⟩, ⟨.polynomial 48,[12, 66, 10],⟨areaIndex (4,1,8),false,(120509/250000)⟩⟩,
    ⟨.polynomial 25,[5],⟨areaIndex (4,5,8),true,(298811/1000000)⟩⟩, ⟨.polynomial 26,[6],⟨areaIndex (4,1,8),true,(298811/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(298811/1000000)⟩, ⟨areaIndex (4,5,8),true,(298811/1000000)⟩, ⟨areaIndex (4,1,8),false,(120509/250000)⟩,
    ⟨areaIndex (4,5,9),true,(132723/500000)⟩, ⟨areaIndex (3,6,8),true,(384841/1000000)⟩, ⟨areaIndex (3,1,9),false,(188473/500000)⟩,
    ⟨areaIndex (3,1,8),true,(526129/1000000)⟩, ⟨areaIndex (3,4,8),true,(298811/1000000)⟩, ⟨areaIndex (2,6,8),true,(488241/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(39041/50000)⟩, ⟨areaIndex (2,1,9),true,(538347/1000000)⟩, ⟨areaIndex (2,6,8),false,(153951/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[12, 107, 9, 75, 74, 73, 72],⟨areaIndex (2,1,9),true,(70381/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[80, 2, 76, 75, 74, 73],⟨areaIndex (5,8,9),false,(93011/500000)⟩⟩,
    ⟨.polynomial 27,[3, 21],⟨areaIndex (3,5,8),true,(18257/40000)⟩⟩, ⟨.polynomial 1,[85, 108, 11],⟨areaIndex (1,6,8),false,(43243/125000)⟩⟩,
    ⟨.polynomial 29,[3, 106, 17],⟨areaIndex (2,1,8),true,(805521/1000000)⟩⟩, ⟨.polynomial 49,[57, 84, 12, 32, 9],⟨areaIndex (3,4,5),false,(675549/1000000)⟩⟩,
    ⟨.polynomial 50,[58, 84, 13, 103, 10],⟨areaIndex (3,4,1),false,(9099/12500)⟩⟩, ⟨.polynomial 30,[37, 11, 4, 104, 85],⟨areaIndex (3,5,6),true,(29517/200000)⟩⟩,
    ⟨.polynomial 31,[101, 31, 9, 41, 10],⟨areaIndex (4,5,6),true,(174973/1000000)⟩⟩, ⟨.polynomial 51,[39, 10, 6, 102, 3],⟨areaIndex (5,1,8),true,(59559/500000)⟩⟩,
    ⟨.polynomial 52,[2, 0, 7, 100, 28],⟨areaIndex (3,5,1),true,(150273/1000000)⟩⟩, ⟨.polynomial 53,[0, 11, 17, 104, 4],⟨areaIndex (5,1,8),true,(25781/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(25781/200000)⟩, ⟨areaIndex (3,5,1),true,(150273/1000000)⟩, ⟨areaIndex (5,1,8),true,(59559/500000)⟩,
    ⟨areaIndex (4,5,6),true,(174973/1000000)⟩, ⟨areaIndex (3,5,6),true,(29517/200000)⟩, ⟨areaIndex (3,4,1),false,(9099/12500)⟩,
    ⟨areaIndex (3,4,5),false,(675549/1000000)⟩, ⟨areaIndex (2,1,8),true,(805521/1000000)⟩, ⟨areaIndex (1,6,8),false,(43243/125000)⟩,
    ⟨areaIndex (3,5,8),true,(18257/40000)⟩, ⟨areaIndex (5,8,9),false,(93011/500000)⟩, ⟨areaIndex (2,1,9),true,(70381/125000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 33,[109, 0, 18, 102, 8],⟨areaIndex (3,5,1),true,(44023/250000)⟩⟩, ⟨.polynomial 8,[118, 17, 21, 110, 9],⟨areaIndex (2,3,6),true,(23471/100000)⟩⟩,
    ⟨.polynomial 8,[119, 18, 22, 111, 85],⟨areaIndex (1,6,8),true,(6221/25000)⟩⟩, ⟨.polynomial 34,[7, 38, 19, 6, 67],⟨areaIndex (5,6,8),true,(21323/100000)⟩⟩,
    ⟨.polynomial 54,[124, 16, 11, 23, 94],⟨areaIndex (2,4,8),true,(433451/1000000)⟩⟩, ⟨.polynomial 55,[0, 1, 25, 18, 64],⟨areaIndex (2,5,8),true,(630713/1000000)⟩⟩,
    ⟨.polynomial 37,[0, 3, 26, 6, 100],⟨areaIndex (5,6,8),true,(237151/1000000)⟩⟩, ⟨.polynomial 9,[14, 106, 121, 4, 30],⟨areaIndex (1,8,9),true,(159231/1000000)⟩⟩,
    ⟨.polynomial 56,[27, 8, 26, 21, 99],⟨areaIndex (4,1,8),true,(166287/500000)⟩⟩, ⟨.polynomial 38,[28, 2, 25, 22, 68],⟨areaIndex (3,5,8),true,(12297/25000)⟩⟩,
    ⟨.polynomial 10,[29, 7, 26, 1, 100],⟨areaIndex (4,6,8),true,(81667/250000)⟩⟩, ⟨.polynomial 10,[101, 70, 30, 8, 27],⟨areaIndex (4,1,8),false,(414957/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(414957/1000000)⟩, ⟨areaIndex (4,6,8),true,(81667/250000)⟩, ⟨areaIndex (3,5,8),true,(12297/25000)⟩,
    ⟨areaIndex (4,1,8),true,(166287/500000)⟩, ⟨areaIndex (1,8,9),true,(159231/1000000)⟩, ⟨areaIndex (5,6,8),true,(237151/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(630713/1000000)⟩, ⟨areaIndex (2,4,8),true,(433451/1000000)⟩, ⟨areaIndex (5,6,8),true,(21323/100000)⟩,
    ⟨areaIndex (1,6,8),true,(6221/25000)⟩, ⟨areaIndex (2,3,6),true,(23471/100000)⟩, ⟨areaIndex (3,5,1),true,(44023/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 57,[31, 4, 118, 3, 93],⟨areaIndex (3,1,8),true,(21471/40000)⟩⟩, ⟨.polynomial 11,[32, 112, 119, 2, 94],⟨areaIndex (3,6,8),true,(39771/100000)⟩⟩,
    ⟨.polynomial 11,[33, 113, 120, 3, 103],⟨areaIndex (4,8,9),true,(128829/1000000)⟩⟩, ⟨.polynomial 40,[2, 114, 121, 12, 104],⟨areaIndex (1,8,9),true,(40453/250000)⟩⟩,
    ⟨.polynomial 58,[29, 13, 5, 16, 4],⟨areaIndex (5,6,8),true,(70167/250000)⟩⟩, ⟨.polynomial 59,[30, 1, 2, 17, 27],⟨areaIndex (4,1,8),true,(174597/500000)⟩⟩,
    ⟨.polynomial 41,[31, 117, 3, 1, 28],⟨areaIndex (4,6,8),true,(343763/1000000)⟩⟩, ⟨.polynomial 41,[32, 118, 4, 2, 78],⟨areaIndex (5,8,9),true,(169239/1000000)⟩⟩,
    ⟨.polynomial 12,[2, 119, 5, 17, 79],⟨areaIndex (1,8,9),true,(42697/250000)⟩⟩, ⟨.polynomial 60,[132, 1, 127, 36, 102],⟨areaIndex (3,5,9),true,(138197/500000)⟩⟩,
    ⟨.polynomial 13,[39, 103, 133, 1, 128],⟨areaIndex (4,1,9),false,(84407/200000)⟩⟩, ⟨.polynomial 61,[103, 33, 1, 122, 129],⟨areaIndex (5,6,9),false,(254719/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(254719/1000000)⟩, ⟨areaIndex (4,1,9),false,(84407/200000)⟩, ⟨areaIndex (3,5,9),true,(138197/500000)⟩,
    ⟨areaIndex (1,8,9),true,(42697/250000)⟩, ⟨areaIndex (5,8,9),true,(169239/1000000)⟩, ⟨areaIndex (4,6,8),true,(343763/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(174597/500000)⟩, ⟨areaIndex (5,6,8),true,(70167/250000)⟩, ⟨areaIndex (1,8,9),true,(40453/250000)⟩,
    ⟨areaIndex (4,8,9),true,(128829/1000000)⟩, ⟨areaIndex (3,6,8),true,(39771/100000)⟩, ⟨areaIndex (3,1,8),true,(21471/40000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 16,[22, 141, 133],⟨areaIndex (2,3,1),true,(42071/100000)⟩⟩, ⟨.polynomial 62,[117, 15, 38],⟨areaIndex (3,4,5),true,(45843/100000)⟩⟩,
    ⟨.polynomial 63,[118, 13, 8],⟨areaIndex (3,4,1),true,(138427/250000)⟩⟩, ⟨.polynomial 64,[138, 44, 4],⟨areaIndex (3,4,1),false,(705981/1000000)⟩⟩,
    ⟨.polynomial 65,[120, 14, 9],⟨areaIndex (3,4,6),true,(102303/250000)⟩⟩, ⟨.polynomial 18,[140, 135, 14],⟨areaIndex (3,4,8),true,(314829/1000000)⟩⟩,
    ⟨.polynomial 66,[8, 110, 6],⟨areaIndex (3,5,6),false,(4877/20000)⟩⟩, ⟨.polynomial 48,[8, 112, 10],⟨areaIndex (4,1,8),false,(99377/250000)⟩⟩,
    ⟨.polynomial 48,[14, 113, 11],⟨areaIndex (4,1,9),true,(373721/1000000)⟩⟩, ⟨.polynomial 21,[14, 114, 132],⟨areaIndex (4,6,9),true,(145251/500000)⟩⟩,
    ⟨.polynomial 25,[4],⟨areaIndex (4,5,8),true,(314829/1000000)⟩⟩, ⟨.polynomial 27,[0, 15],⟨areaIndex (3,5,8),true,(561223/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(561223/1000000)⟩, ⟨areaIndex (4,5,8),true,(314829/1000000)⟩, ⟨areaIndex (4,6,9),true,(145251/500000)⟩,
    ⟨areaIndex (4,1,9),true,(373721/1000000)⟩, ⟨areaIndex (4,1,8),false,(99377/250000)⟩, ⟨areaIndex (3,5,6),false,(4877/20000)⟩,
    ⟨areaIndex (3,4,8),true,(314829/1000000)⟩, ⟨areaIndex (3,4,6),true,(102303/250000)⟩, ⟨areaIndex (3,4,1),false,(705981/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(138427/250000)⟩, ⟨areaIndex (3,4,5),true,(45843/100000)⟩, ⟨areaIndex (2,3,1),true,(42071/100000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 67,[3, 15],⟨areaIndex (3,1,9),true,(65341/200000)⟩⟩, ⟨.polynomial 68,[3, 136],⟨areaIndex (3,6,9),true,(230101/1000000)⟩⟩,
    ⟨.polynomial 69,[1, 144, 17],⟨areaIndex (3,1,8),true,(590493/1000000)⟩⟩, ⟨.polynomial 3,[1, 145, 138],⟨areaIndex (3,6,8),true,(416101/1000000)⟩⟩,
    ⟨.polynomial 4,[15, 10, 160, 13, 130],⟨areaIndex (2,3,4),true,(148483/500000)⟩⟩, ⟨.polynomial 70,[16, 5, 161, 40, 131],⟨areaIndex (2,3,5),true,(203811/500000)⟩⟩,
    ⟨.polynomial 71,[16, 151, 13, 41, 14],⟨areaIndex (3,5,6),true,(81229/500000)⟩⟩, ⟨.polynomial 72,[17, 4, 13, 42, 134],⟨areaIndex (3,4,1),true,(277077/500000)⟩⟩,
    ⟨.polynomial 49,[108, 135, 14, 1, 4],⟨areaIndex (3,4,5),false,(580203/1000000)⟩⟩, ⟨.polynomial 50,[1, 5, 15, 154, 135],⟨areaIndex (3,4,6),true,(419527/1000000)⟩⟩,
    ⟨.polynomial 50,[110, 136, 16, 155, 6],⟨areaIndex (3,4,1),false,(334827/500000)⟩⟩, ⟨.polynomial 30,[46, 7, 11, 156, 137],⟨areaIndex (3,5,6),true,(101277/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(101277/500000)⟩, ⟨areaIndex (3,4,1),false,(334827/500000)⟩, ⟨areaIndex (3,4,6),true,(419527/1000000)⟩,
    ⟨areaIndex (3,4,5),false,(580203/1000000)⟩, ⟨areaIndex (3,4,1),true,(277077/500000)⟩, ⟨areaIndex (3,5,6),true,(81229/500000)⟩,
    ⟨areaIndex (2,3,5),true,(203811/500000)⟩, ⟨areaIndex (2,3,4),true,(148483/500000)⟩, ⟨areaIndex (3,6,8),true,(416101/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(590493/1000000)⟩, ⟨areaIndex (3,6,9),true,(230101/1000000)⟩, ⟨areaIndex (3,1,9),true,(65341/200000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 30,[17, 138, 12, 157, 8],⟨areaIndex (3,5,1),false,(118783/500000)⟩⟩, ⟨.polynomial 5,[8, 31, 168, 19, 2],⟨areaIndex (2,4,8),true,(481129/1000000)⟩⟩,
    ⟨.polynomial 73,[169, 15, 0, 155, 18],⟨areaIndex (2,4,5),true,(82777/125000)⟩⟩, ⟨.polynomial 74,[6, 110, 5, 16, 21],⟨areaIndex (4,5,6),false,(276823/1000000)⟩⟩,
    ⟨.polynomial 75,[10, 17, 1, 16, 147],⟨areaIndex (3,4,5),true,(139457/250000)⟩⟩, ⟨.polynomial 76,[0, 155, 5, 158, 1],⟨areaIndex (3,5,1),true,(255453/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(255453/1000000)⟩, ⟨areaIndex (3,4,5),true,(139457/250000)⟩, ⟨areaIndex (4,5,6),false,(276823/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(82777/125000)⟩, ⟨areaIndex (2,4,8),true,(481129/1000000)⟩, ⟨areaIndex (3,5,1),false,(118783/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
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
  exact false_of_endpoints (l := 0) (u := 5)
    (index := areaIndex (3,5,1)) (low := (255453/1000000)) (high := (118783/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
