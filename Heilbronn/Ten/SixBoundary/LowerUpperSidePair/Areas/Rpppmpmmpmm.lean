module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmpmmpmm

/-! Scalar-area row `rpppmpmmpmm` of the six-contact BIRR proof. -/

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

namespace rpppmpmmpmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (3,6,8),false,(66213614666233493/146644594250000000)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩, ⟨areaIndex (2,6,9),false,(19982096006443189661/35579307548083750000)⟩, ⟨areaIndex (2,6,8),false,(1614143075756399/2526093666250000)⟩,
    ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩,
    ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
    ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
    ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,6,8) false ((66213614666233493/146644594250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,6,9) false ((19982096006443189661/35579307548083750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
    cap_seed hs (2,6,8) false ((1614143075756399/2526093666250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,4,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,5,9) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,5,8) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,6,8) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨2,4,5,7,9⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨2,5,1,6,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨5,0,2,1,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨1,2,3,6,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨1,2,3,6,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨6,2,3,5,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,2,5,6,7⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,2,5,1,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,2,5,6,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.affine (2,3,5,6))

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (2,3,1,6))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (2,3,8,9))

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.affine (2,4,6,7))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (2,5,6,7))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (2,1,6,8))

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.affine (2,6,7,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (3,5,7,8))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (3,5,7,9))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (3,6,7,8))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (4,7,8,9))

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.quad (3,8,9,6) [7] false)

def clause40 : Clause := [(rel40.index facts true).getD []]

def terms41 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply signed_clause hs terms41 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 2) (W 9)).2
  change 11*sarea (W 2) (W 9) (W 9) ≤ max (3*sarea (W 2) (W 9) (W 3)) (5*sarea (W 2) (W 9) (W 3)) + max (3*sarea (W 2) (W 9) (W 4)) (5*sarea (W 2) (W 9) (W 4)) + max (3*sarea (W 2) (W 9) (W 8)) (5*sarea (W 2) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 2) (W 9) (W 3) ≤ 3*sarea (W 2) (W 9) (W 3) := by
    have hd : sarea (W 2) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (2,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 2) (W 9) (W 4) ≤ 5*sarea (W 2) (W 9) (W 4) := by
    have hd : 0 < sarea (W 2) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (2,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 2) (W 9) (W 8) ≤ 3*sarea (W 2) (W 9) (W 8) := by
    have hd : sarea (W 2) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (2,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms42 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply signed_clause hs terms42 _ (by decide +kernel)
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
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms43 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply signed_clause hs terms43 _ (by decide +kernel)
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
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel44 : Relation := (.fan (2,4,5) 6)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (2,4,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (2,5,8) 6)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (2,6,9) 7)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (4,6,8) 9)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.plucker ⟨2,3,4,1,8⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨2,4,5,7,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨3,5,1,6,9⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨4,2,3,5,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨5,2,7,8,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨5,3,4,1,6⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨5,4,1,6,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨6,2,3,1,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨6,2,5,1,8⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨8,2,5,1,6⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.affine (2,4,8,9))

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.fan (2,1,8) 6)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨6,2,3,4,5⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨6,2,3,5,1⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨6,2,3,5,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨6,2,1,7,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨6,3,5,1,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,6) [7] false (by decide +kernel),
    clause41_holds p hs,
    clause42_holds p hs,
    clause43_holds p hs,
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[17, 59, 55],⟨areaIndex (4,5,7),false,(5243/10000)⟩⟩, ⟨.polynomial 1,[15, 57, 51],⟨areaIndex (5,6,9),false,(419573/1000000)⟩⟩,
    ⟨.polynomial 2,[10, 48, 33],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[10, 46, 39],⟨areaIndex (5,7,8),false,(201267/500000)⟩⟩,
    ⟨.polynomial 4,[9, 42, 28],⟨areaIndex (3,7,8),false,(10621/40000)⟩⟩, ⟨.polynomial 5,[9, 36, 31],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 6,[70, 55, 68, 59, 21],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩, ⟨.polynomial 7,[66, 60, 65, 62, 24],⟨areaIndex (2,7,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 8,[65, 58, 64, 59, 22],⟨areaIndex (2,1,6),true,(22863/200000)⟩⟩, ⟨.polynomial 9,[73, 56, 71, 57, 16],⟨areaIndex (2,3,4),true,(3527/20000)⟩⟩,
    ⟨.polynomial 10,[0, 42, 69, 57, 26],⟨areaIndex (3,4,7),true,(115571/1000000)⟩⟩, ⟨.polynomial 11,[77, 40, 76, 64, 31],⟨areaIndex (2,5,1),true,(12627/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,1),true,(12627/125000)⟩, ⟨areaIndex (3,4,7),true,(115571/1000000)⟩, ⟨areaIndex (2,3,4),true,(3527/20000)⟩,
    ⟨areaIndex (2,1,6),true,(22863/200000)⟩, ⟨areaIndex (2,7,9),true,(50479/500000)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,7,8),false,(10621/40000)⟩, ⟨areaIndex (5,7,8),false,(201267/500000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (5,6,9),false,(419573/1000000)⟩, ⟨areaIndex (4,5,7),false,(5243/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[68, 54, 66, 56, 31],⟨areaIndex (5,6,8),true,(22079/125000)⟩⟩, ⟨.polynomial 13,[4, 53, 65, 54, 31],⟨areaIndex (1,6,8),true,(188241/1000000)⟩⟩,
    ⟨.polynomial 14,[5, 53, 65, 55, 32],⟨areaIndex (1,6,9),true,(188241/1000000)⟩⟩, ⟨.polynomial 15,[71, 52, 65, 59, 13],⟨areaIndex (2,3,6),true,(61841/500000)⟩⟩,
    ⟨.polynomial 16,[75, 43, 71, 48, 15],⟨areaIndex (2,7,8),true,(82481/500000)⟩⟩, ⟨.polynomial 17,[72, 41, 0, 45, 13],⟨areaIndex (2,6,7),true,(102571/1000000)⟩⟩,
    ⟨.polynomial 18,[7, 42, 56, 50, 13],⟨areaIndex (4,6,7),true,(69099/500000)⟩⟩, ⟨.polynomial 19,[81, 52, 73, 66, 26],⟨areaIndex (2,4,8),true,(93271/250000)⟩⟩,
    ⟨.polynomial 20,[82, 52, 3, 67, 36],⟨areaIndex (3,7,8),true,(22137/200000)⟩⟩, ⟨.polynomial 21,[1, 47, 75, 52, 25],⟨areaIndex (2,8,9),true,(75393/500000)⟩⟩,
    ⟨.polynomial 22,[76, 46, 5, 9, 33],⟨areaIndex (5,7,8),true,(73303/500000)⟩⟩, ⟨.polynomial 23,[16, 54, 1, 69, 20],⟨areaIndex (2,4,9),true,(160071/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(160071/1000000)⟩, ⟨areaIndex (5,7,8),true,(73303/500000)⟩, ⟨areaIndex (2,8,9),true,(75393/500000)⟩,
    ⟨areaIndex (3,7,8),true,(22137/200000)⟩, ⟨areaIndex (2,4,8),true,(93271/250000)⟩, ⟨areaIndex (4,6,7),true,(69099/500000)⟩,
    ⟨areaIndex (2,6,7),true,(102571/1000000)⟩, ⟨areaIndex (2,7,8),true,(82481/500000)⟩, ⟨areaIndex (2,3,6),true,(61841/500000)⟩,
    ⟨areaIndex (1,6,9),true,(188241/1000000)⟩, ⟨areaIndex (1,6,8),true,(188241/1000000)⟩, ⟨areaIndex (5,6,8),true,(22079/125000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[0, 50, 77, 55, 18],⟨areaIndex (2,8,9),true,(168231/1000000)⟩⟩, ⟨.polynomial 25,[78, 10, 75, 54, 37],⟨areaIndex (5,6,9),true,(46451/250000)⟩⟩,
    ⟨.polynomial 26,[79, 49, 18, 0, 36],⟨areaIndex (5,7,9),true,(148321/1000000)⟩⟩, ⟨.polynomial 27,[73, 48, 62, 58, 24],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 28,[12, 84, 72],⟨areaIndex (2,3,5),true,(154841/500000)⟩⟩, ⟨.polynomial 29,[13, 20, 70],⟨areaIndex (2,3,1),true,(330997/1000000)⟩⟩,
    ⟨.polynomial 29,[48, 21, 71],⟨areaIndex (2,3,6),false,(60997/200000)⟩⟩, ⟨.polynomial 30,[93, 6, 28],⟨areaIndex (2,3,9),true,(11497/100000)⟩⟩,
    ⟨.polynomial 31,[91, 14, 13],⟨areaIndex (2,4,6),true,(333769/1000000)⟩⟩, ⟨.polynomial 32,[89, 15, 61],⟨areaIndex (2,5,7),true,(288571/1000000)⟩⟩,
    ⟨.polynomial 33,[25, 47, 20],⟨areaIndex (2,6,8),false,(624629/1000000)⟩⟩, ⟨.polynomial 34,[17, 18, 59],⟨areaIndex (2,6,8),true,(360533/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(360533/1000000)⟩, ⟨areaIndex (2,6,8),false,(624629/1000000)⟩, ⟨areaIndex (2,5,7),true,(288571/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(333769/1000000)⟩, ⟨areaIndex (2,3,9),true,(11497/100000)⟩, ⟨areaIndex (2,3,6),false,(60997/200000)⟩,
    ⟨areaIndex (2,3,1),true,(330997/1000000)⟩, ⟨areaIndex (2,3,5),true,(154841/500000)⟩, ⟨areaIndex (4,7,9),true,(29567/250000)⟩,
    ⟨areaIndex (5,7,9),true,(148321/1000000)⟩, ⟨areaIndex (5,6,9),true,(46451/250000)⟩, ⟨areaIndex (2,8,9),true,(168231/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[79, 15, 13],⟨areaIndex (3,5,8),true,(350291/1000000)⟩⟩, ⟨.polynomial 35,[80, 44, 16],⟨areaIndex (5,7,8),false,(384849/1000000)⟩⟩,
    ⟨.polynomial 36,[81, 73, 11],⟨areaIndex (3,5,9),true,(334321/1000000)⟩⟩, ⟨.polynomial 37,[77, 18, 63],⟨areaIndex (3,6,8),true,(59337/200000)⟩⟩,
    ⟨.polynomial 38,[12, 71, 61],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 39,[49],⟨areaIndex (3,4,6),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 40,[39],⟨areaIndex (3,6,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[106, 102, 26, 46, 45, 44, 43],⟨areaIndex (2,7,9),true,(56313/500000)⟩⟩,
    ⟨.polynomial 41,[12, 19],⟨areaIndex (2,4,9),true,(531/3125)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[54, 51, 48, 47, 46, 45],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, true⟩,[89, 45, 8, 49, 48, 47, 46],⟨areaIndex (5,7,9),false,(158957/500000)⟩⟩, ⟨.polynomial 42,[8, 73],⟨areaIndex (4,5,9),true,(32049/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(32049/125000)⟩, ⟨areaIndex (5,7,9),false,(158957/500000)⟩, ⟨areaIndex (3,1,9),false,(300283/500000)⟩,
    ⟨areaIndex (2,4,9),true,(531/3125)⟩, ⟨areaIndex (2,7,9),true,(56313/500000)⟩, ⟨areaIndex (3,6,9),true,(302739/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(411739/1000000)⟩, ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (3,6,8),true,(59337/200000)⟩,
    ⟨areaIndex (3,5,9),true,(334321/1000000)⟩, ⟨areaIndex (5,7,8),false,(384849/1000000)⟩, ⟨areaIndex (3,5,8),true,(350291/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 43,[5, 70],⟨areaIndex (4,6,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 44,[66, 16, 105],⟨areaIndex (4,5,6),false,(469531/1000000)⟩⟩,
    ⟨.polynomial 45,[5, 25, 81],⟨areaIndex (2,4,8),true,(431151/1000000)⟩⟩, ⟨.polynomial 46,[66, 107, 15],⟨areaIndex (5,6,8),false,(442767/1000000)⟩⟩,
    ⟨.polynomial 47,[34, 8, 75],⟨areaIndex (2,6,9),true,(308197/1000000)⟩⟩, ⟨.polynomial 5,[5, 84, 79],⟨areaIndex (4,5,8),true,(55299/125000)⟩⟩,
    ⟨.polynomial 48,[5, 85, 76],⟨areaIndex (4,6,8),true,(423443/1000000)⟩⟩, ⟨.polynomial 49,[25, 4, 117, 115, 68],⟨areaIndex (2,3,4),true,(27941/125000)⟩⟩,
    ⟨.polynomial 6,[27, 31, 118, 109, 71],⟨areaIndex (2,3,9),true,(26027/200000)⟩⟩, ⟨.polynomial 50,[116, 111, 6, 23, 74],⟨areaIndex (2,7,8),true,(210821/1000000)⟩⟩,
    ⟨.polynomial 8,[46, 5, 114, 109, 72],⟨areaIndex (2,1,6),true,(60433/500000)⟩⟩, ⟨.polynomial 51,[104, 16, 20, 100, 13],⟨areaIndex (3,5,6),true,(98651/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(98651/1000000)⟩, ⟨areaIndex (2,1,6),true,(60433/500000)⟩, ⟨areaIndex (2,7,8),true,(210821/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(26027/200000)⟩, ⟨areaIndex (2,3,4),true,(27941/125000)⟩, ⟨areaIndex (4,6,8),true,(423443/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(55299/125000)⟩, ⟨areaIndex (2,6,9),true,(308197/1000000)⟩, ⟨areaIndex (5,6,8),false,(442767/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(431151/1000000)⟩, ⟨areaIndex (4,5,6),false,(469531/1000000)⟩, ⟨areaIndex (4,6,9),true,(237443/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 52,[4, 6, 121, 107, 76],⟨areaIndex (3,4,5),true,(449857/1000000)⟩⟩, ⟨.polynomial 12,[117, 24, 115, 1, 80],⟨areaIndex (5,6,8),true,(197229/1000000)⟩⟩,
    ⟨.polynomial 53,[77, 15, 28, 88, 115],⟨areaIndex (5,7,8),false,(92979/250000)⟩⟩, ⟨.polynomial 54,[2, 93, 3, 97, 13],⟨areaIndex (3,5,1),true,(54321/500000)⟩⟩,
    ⟨.polynomial 55,[98, 2, 10, 94, 14],⟨areaIndex (5,1,8),true,(126689/1000000)⟩⟩, ⟨.polynomial 56,[6, 25, 29, 106, 34],⟨areaIndex (1,6,8),true,(45503/200000)⟩⟩,
    ⟨.polynomial 57,[122, 0, 30, 96, 14],⟨areaIndex (2,1,6),true,(24703/200000)⟩⟩, ⟨.polynomial 58,[25, 91, 105, 12, 72],⟨areaIndex (4,6,7),true,(172021/1000000)⟩⟩,
    ⟨.polynomial 17,[34, 92, 10, 96, 5],⟨areaIndex (2,6,7),true,(31219/250000)⟩⟩, ⟨.polynomial 20,[131, 28, 11, 116, 85],⟨areaIndex (3,7,8),true,(16747/125000)⟩⟩,
    ⟨.polynomial 59,[124, 4, 34, 5, 83],⟨areaIndex (5,6,8),true,(109779/500000)⟩⟩, ⟨.polynomial 22,[125, 95, 13, 0, 36],⟨areaIndex (5,7,8),true,(22179/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(22179/125000)⟩, ⟨areaIndex (5,6,8),true,(109779/500000)⟩, ⟨areaIndex (3,7,8),true,(16747/125000)⟩,
    ⟨areaIndex (2,6,7),true,(31219/250000)⟩, ⟨areaIndex (4,6,7),true,(172021/1000000)⟩, ⟨areaIndex (2,1,6),true,(24703/200000)⟩,
    ⟨areaIndex (1,6,8),true,(45503/200000)⟩, ⟨areaIndex (5,1,8),true,(126689/1000000)⟩, ⟨areaIndex (3,5,1),true,(54321/500000)⟩,
    ⟨areaIndex (5,7,8),false,(92979/250000)⟩, ⟨areaIndex (5,6,8),true,(197229/1000000)⟩, ⟨areaIndex (3,4,5),true,(449857/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 23,[15, 103, 47, 118, 69],⟨areaIndex (2,4,9),true,(37943/200000)⟩⟩, ⟨.polynomial 24,[0, 99, 126, 104, 67],⟨areaIndex (2,8,9),true,(17407/100000)⟩⟩,
    ⟨.polynomial 29,[92, 7, 115],⟨areaIndex (2,3,6),false,(59157/200000)⟩⟩, ⟨.polynomial 31,[134, 6, 7],⟨areaIndex (2,4,6),true,(389897/1000000)⟩⟩,
    ⟨.polynomial 60,[3, 2, 107],⟨areaIndex (2,4,8),true,(91357/200000)⟩⟩, ⟨.polynomial 32,[133, 8, 105],⟨areaIndex (2,5,7),true,(77719/250000)⟩⟩,
    ⟨.polynomial 34,[9, 20, 102],⟨areaIndex (2,6,8),true,(428697/1000000)⟩⟩, ⟨.polynomial 35,[122, 9, 7],⟨areaIndex (3,5,8),true,(50551/125000)⟩⟩,
    ⟨.polynomial 37,[118, 10, 104],⟨areaIndex (3,6,8),true,(39997/125000)⟩⟩, ⟨.polynomial 44,[98, 5, 137],⟨areaIndex (4,5,6),false,(413403/1000000)⟩⟩,
    ⟨.polynomial 46,[138, 3, 11],⟨areaIndex (2,5,8),true,(148251/200000)⟩⟩, ⟨.polynomial 46,[98, 139, 4],⟨areaIndex (5,6,8),false,(374603/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,8),false,(374603/1000000)⟩, ⟨areaIndex (2,5,8),true,(148251/200000)⟩, ⟨areaIndex (4,5,6),false,(413403/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(39997/125000)⟩, ⟨areaIndex (3,5,8),true,(50551/125000)⟩, ⟨areaIndex (2,6,8),true,(428697/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(77719/250000)⟩, ⟨areaIndex (2,4,8),true,(91357/200000)⟩, ⟨areaIndex (2,4,6),true,(389897/1000000)⟩,
    ⟨areaIndex (2,3,6),false,(59157/200000)⟩, ⟨areaIndex (2,8,9),true,(17407/100000)⟩, ⟨areaIndex (2,4,9),true,(37943/200000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 61,[97, 17, 5],⟨areaIndex (1,6,8),false,(374973/1000000)⟩⟩, ⟨.polynomial 50,[144, 2, 8, 7, 102],⟨areaIndex (2,7,8),true,(47069/200000)⟩⟩,
    ⟨.polynomial 62,[22, 5, 6, 127, 92],⟨areaIndex (3,5,6),true,(116839/1000000)⟩⟩, ⟨.polynomial 12,[106, 3, 143, 7, 4],⟨areaIndex (3,5,6),false,(1301/6250)⟩⟩,
    ⟨.polynomial 63,[12, 1, 144, 46, 6],⟨areaIndex (2,3,6),true,(202821/1000000)⟩⟩, ⟨.polynomial 64,[0, 119, 145, 130, 1],⟨areaIndex (2,1,6),true,(33041/250000)⟩⟩,
    ⟨.polynomial 65,[15, 6, 146, 9, 11],⟨areaIndex (3,5,6),false,(23631/125000)⟩⟩, ⟨.polynomial 56,[1, 10, 12, 132, 16],⟨areaIndex (1,6,8),true,(277763/1000000)⟩⟩,
    ⟨.polynomial 56,[17, 7, 13, 133, 11],⟨areaIndex (2,1,6),false,(8881/40000)⟩⟩, ⟨.polynomial 57,[149, 1, 14, 123, 9],⟨areaIndex (2,1,6),true,(175387/1000000)⟩⟩,
    ⟨.polynomial 57,[150, 2, 15, 124, 1],⟨areaIndex (5,6,8),true,(73979/250000)⟩⟩, ⟨.polynomial 66,[1, 119, 16, 120, 10],⟨areaIndex (2,6,7),true,(149823/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(149823/1000000)⟩, ⟨areaIndex (5,6,8),true,(73979/250000)⟩, ⟨areaIndex (2,1,6),true,(175387/1000000)⟩,
    ⟨areaIndex (2,1,6),false,(8881/40000)⟩, ⟨areaIndex (1,6,8),true,(277763/1000000)⟩, ⟨areaIndex (3,5,6),false,(23631/125000)⟩,
    ⟨areaIndex (2,1,6),true,(33041/250000)⟩, ⟨areaIndex (2,3,6),true,(202821/1000000)⟩, ⟨areaIndex (3,5,6),false,(1301/6250)⟩,
    ⟨areaIndex (3,5,6),true,(116839/1000000)⟩, ⟨areaIndex (2,7,8),true,(47069/200000)⟩, ⟨areaIndex (1,6,8),false,(374973/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 67,[137, 1, 15, 126, 5],⟨areaIndex (1,6,8),true,(302981/1000000)⟩⟩, ⟨.polynomial 33,[3, 110, 0],⟨areaIndex (2,6,8),false,(448817/1000000)⟩⟩,
    ⟨.polynomial 34,[0, 12, 122],⟨areaIndex (2,6,7),false,(15059/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,6,7),false,(15059/125000)⟩, ⟨areaIndex (2,6,8),false,(448817/1000000)⟩, ⟨areaIndex (1,6,8),true,(302981/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,6,7)) (low := (149823/1000000)) (high := (15059/125000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpppmpmmpmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
