module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmpmpp

/-! Scalar-area row `rppmpmpmpp` of the six-contact BIRR proof. -/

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

namespace rppmpmpmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩,
    ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(279/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(347/500)⟩,
    ⟨areaIndex (0,1,8),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,4,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,1,8) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (0,1,9) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,1,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨0,4,1,7,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,5,1,6,9⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨1,0,2,6,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,0,4,5,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨1,0,4,7,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨1,0,7,8,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨7,0,4,1,6⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨7,0,4,1,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,0,4,6,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,0,2,3,1⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨8,2,3,4,9⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨9,0,2,3,1⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨9,0,4,1,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,5,1,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.affine (0,4,5,7))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (0,1,6,7))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (0,1,6,9))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (0,1,7,8))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (0,1,7,9))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (4,1,6,7))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (4,1,8,9))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (4,7,8,9))

def clause48 : Clause := [(rel48.index facts true).getD []]

def terms49 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply signed_clause hs terms49 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).2
  change 11*sarea (W 0) (W 9) (W 9) ≤ max (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + max (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + max (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 5*sarea (W 0) (W 9) (W 8) ≤ 3*sarea (W 0) (W 9) (W 8) := by
    have hd : sarea (W 0) (W 9) (W 8) < 0 := (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, max_eq_left hhC, max_eq_right hhE, max_eq_left hhR] at hb
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel50 : Relation := (.fan (2,4,1) 6)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.fan (1,6,9) 7)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨6,0,2,4,1⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.affine (0,4,1,7))

def clause53 : Clause := [(rel53.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    clause49_holds p hs,
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[16, 58, 50],⟨areaIndex (4,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 1,[17, 58, 50],⟨areaIndex (4,1,7),false,(223233/500000)⟩⟩,
    ⟨.polynomial 2,[14, 51, 24],⟨areaIndex (0,7,8),false,(223233/500000)⟩⟩, ⟨.polynomial 3,[14, 52, 24],⟨areaIndex (0,7,9),false,(360751/1000000)⟩⟩,
    ⟨.polynomial 4,[10, 40, 29],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 5,[9, 30, 25],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 6,[71, 54, 70, 68, 24],⟨areaIndex (0,2,8),true,(145169/1000000)⟩⟩, ⟨.polynomial 7,[72, 54, 71, 68, 25],⟨areaIndex (0,2,9),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 8,[68, 58, 67, 61, 23],⟨areaIndex (0,4,6),true,(179479/1000000)⟩⟩, ⟨.polynomial 9,[25, 5, 64, 58, 56],⟨areaIndex (0,4,7),false,(388063/1000000)⟩⟩,
    ⟨.polynomial 10,[63, 57, 61, 60, 25],⟨areaIndex (0,6,9),true,(179479/1000000)⟩⟩, ⟨.polynomial 11,[56, 50, 55, 51, 19],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(19519/200000)⟩, ⟨areaIndex (0,6,9),true,(179479/1000000)⟩, ⟨areaIndex (0,4,7),false,(388063/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(179479/1000000)⟩, ⟨areaIndex (0,2,9),true,(145169/1000000)⟩, ⟨areaIndex (0,2,8),true,(145169/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (0,7,9),false,(360751/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(223233/500000)⟩, ⟨areaIndex (4,1,7),false,(223233/500000)⟩, ⟨areaIndex (4,1,6),false,(316233/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[57, 49, 56, 50, 17],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 13,[72, 42, 69, 44, 30],⟨areaIndex (4,1,8),true,(145029/500000)⟩⟩,
    ⟨.polynomial 14,[73, 41, 5, 42, 13],⟨areaIndex (0,4,7),true,(128439/1000000)⟩⟩, ⟨.polynomial 15,[2, 1, 58, 52, 24],⟨areaIndex (3,4,1),true,(186261/500000)⟩⟩,
    ⟨.polynomial 16,[0, 41, 52, 2, 22],⟨areaIndex (4,1,9),true,(11591/62500)⟩⟩, ⟨.polynomial 17,[81, 40, 64, 59, 24],⟨areaIndex (0,1,6),true,(107373/1000000)⟩⟩,
    ⟨.polynomial 18,[72, 4, 66, 49, 34],⟨areaIndex (5,1,8),true,(44433/250000)⟩⟩, ⟨.polynomial 19,[73, 2, 66, 50, 35],⟨areaIndex (5,1,9),true,(5683/40000)⟩⟩,
    ⟨.polynomial 20,[79, 42, 69, 6, 32],⟨areaIndex (4,1,7),true,(44433/250000)⟩⟩, ⟨.polynomial 21,[70, 41, 68, 43, 33],⟨areaIndex (1,7,9),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 22,[71, 49, 68, 1, 12],⟨areaIndex (1,6,7),true,(6841/62500)⟩⟩, ⟨.polynomial 23,[8, 45, 72, 49, 21],⟨areaIndex (0,7,8),true,(201103/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(201103/1000000)⟩, ⟨areaIndex (1,6,7),true,(6841/62500)⟩, ⟨areaIndex (1,7,9),true,(110559/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(44433/250000)⟩, ⟨areaIndex (5,1,9),true,(5683/40000)⟩, ⟨areaIndex (5,1,8),true,(44433/250000)⟩,
    ⟨areaIndex (0,1,6),true,(107373/1000000)⟩, ⟨areaIndex (4,1,9),true,(11591/62500)⟩, ⟨areaIndex (3,4,1),true,(186261/500000)⟩,
    ⟨areaIndex (0,4,7),true,(128439/1000000)⟩, ⟨areaIndex (4,1,8),true,(145029/500000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[9, 46, 73, 50, 21],⟨areaIndex (4,1,7),true,(201103/1000000)⟩⟩, ⟨.polynomial 24,[71, 51, 1, 52, 15],⟨areaIndex (6,7,8),true,(115057/1000000)⟩⟩,
    ⟨.polynomial 25,[19, 61, 74, 70, 34],⟨areaIndex (0,3,8),true,(113293/1000000)⟩⟩, ⟨.polynomial 26,[0, 13, 75, 64, 32],⟨areaIndex (0,4,8),true,(73129/200000)⟩⟩,
    ⟨.polynomial 27,[0, 9, 76, 57, 42],⟨areaIndex (4,1,8),true,(78993/250000)⟩⟩, ⟨.polynomial 28,[1, 49, 77, 54, 33],⟨areaIndex (0,8,9),true,(43/320)⟩⟩,
    ⟨.polynomial 29,[78, 54, 0, 11, 44],⟨areaIndex (1,8,9),true,(108037/1000000)⟩⟩, ⟨.polynomial 30,[75, 2, 72, 68, 36],⟨areaIndex (2,4,8),true,(360033/1000000)⟩⟩,
    ⟨.polynomial 31,[41, 27, 76, 57, 69],⟨areaIndex (2,8,9),false,(2479/8000)⟩⟩, ⟨.polynomial 32,[1, 2, 74, 58, 37],⟨areaIndex (2,8,9),true,(28209/200000)⟩⟩,
    ⟨.polynomial 33,[26, 68, 81, 22, 41],⟨areaIndex (0,3,9),true,(32107/250000)⟩⟩, ⟨.polynomial 34,[27, 4, 82, 1, 42],⟨areaIndex (0,8,9),true,(3369/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3369/25000)⟩, ⟨areaIndex (0,3,9),true,(32107/250000)⟩, ⟨areaIndex (2,8,9),true,(28209/200000)⟩,
    ⟨areaIndex (2,8,9),false,(2479/8000)⟩, ⟨areaIndex (2,4,8),true,(360033/1000000)⟩, ⟨areaIndex (1,8,9),true,(108037/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(43/320)⟩, ⟨areaIndex (4,1,8),true,(78993/250000)⟩, ⟨areaIndex (0,4,8),true,(73129/200000)⟩,
    ⟨areaIndex (0,3,8),true,(113293/1000000)⟩, ⟨areaIndex (6,7,8),true,(115057/1000000)⟩, ⟨areaIndex (4,1,7),true,(201103/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[1, 61, 0, 72, 31],⟨areaIndex (0,4,9),true,(167347/1000000)⟩⟩, ⟨.polynomial 36,[0, 6, 84, 62, 31],⟨areaIndex (0,8,9),true,(75471/500000)⟩⟩,
    ⟨.polynomial 37,[85, 62, 0, 18, 51],⟨areaIndex (1,8,9),true,(118677/1000000)⟩⟩, ⟨.polynomial 38,[27, 64, 5, 75, 34],⟨areaIndex (2,4,9),true,(151739/1000000)⟩⟩,
    ⟨.polynomial 39,[0, 1, 80, 65, 7],⟨areaIndex (4,1,9),true,(266397/1000000)⟩⟩, ⟨.polynomial 40,[77, 60, 73, 66, 36],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 41,[27, 94, 72],⟨areaIndex (0,4,5),true,(314439/1000000)⟩⟩, ⟨.polynomial 42,[25, 89, 20],⟨areaIndex (0,1,7),true,(309829/1000000)⟩⟩,
    ⟨.polynomial 43,[26, 55, 33],⟨areaIndex (1,6,9),false,(445899/1000000)⟩⟩, ⟨.polynomial 44,[1, 57, 67],⟨areaIndex (0,7,8),false,(415637/1000000)⟩⟩,
    ⟨.polynomial 45,[2, 57, 24],⟨areaIndex (0,7,9),false,(312363/1000000)⟩⟩, ⟨.polynomial 46,[22, 74, 24],⟨areaIndex (4,1,6),true,(403559/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(403559/1000000)⟩, ⟨areaIndex (0,7,9),false,(312363/1000000)⟩, ⟨areaIndex (0,7,8),false,(415637/1000000)⟩,
    ⟨areaIndex (1,6,9),false,(445899/1000000)⟩, ⟨areaIndex (0,1,7),true,(309829/1000000)⟩, ⟨areaIndex (0,4,5),true,(314439/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (4,1,9),true,(266397/1000000)⟩, ⟨areaIndex (2,4,9),true,(151739/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(118677/1000000)⟩, ⟨areaIndex (0,8,9),true,(75471/500000)⟩, ⟨areaIndex (0,4,9),true,(167347/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 47,[7, 73, 9],⟨areaIndex (4,1,8),true,(239037/500000)⟩⟩, ⟨.polynomial 48,[7, 74, 68],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 49,[15, 12],⟨areaIndex (0,4,9),true,(83811/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[84, 78, 25, 54, 53, 52, 51],⟨areaIndex (6,7,9),true,(19803/200000)⟩⟩,
    ⟨.polynomial 50,[62, 94, 4],⟨areaIndex (2,4,6),false,(493797/1000000)⟩⟩, ⟨.polynomial 51,[8, 31, 1],⟨areaIndex (1,6,7),false,(9453/40000)⟩⟩,
    ⟨.polynomial 8,[11, 36, 113, 107, 69],⟨areaIndex (0,4,6),true,(9749/50000)⟩⟩, ⟨.polynomial 9,[71, 8, 4, 11, 102],⟨areaIndex (0,4,7),false,(293551/1000000)⟩⟩,
    ⟨.polynomial 20,[115, 78, 12, 7, 68],⟨areaIndex (4,1,7),true,(259831/1000000)⟩⟩, ⟨.polynomial 52,[120, 9, 2, 99, 4],⟨areaIndex (0,1,6),true,(56363/500000)⟩⟩,
    ⟨.polynomial 22,[14, 85, 104, 1, 4],⟨areaIndex (0,4,7),true,(8967/40000)⟩⟩, ⟨.polynomial 22,[15, 86, 105, 2, 3],⟨areaIndex (1,6,7),true,(90237/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(90237/500000)⟩, ⟨areaIndex (0,4,7),true,(8967/40000)⟩, ⟨areaIndex (0,1,6),true,(56363/500000)⟩,
    ⟨areaIndex (4,1,7),true,(259831/1000000)⟩, ⟨areaIndex (0,4,7),false,(293551/1000000)⟩, ⟨areaIndex (0,4,6),true,(9749/50000)⟩,
    ⟨areaIndex (1,6,7),false,(9453/40000)⟩, ⟨areaIndex (2,4,6),false,(493797/1000000)⟩, ⟨areaIndex (6,7,9),true,(19803/200000)⟩,
    ⟨areaIndex (0,4,9),true,(83811/500000)⟩, ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,1,8),true,(239037/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 23,[1, 82, 16, 10, 14],⟨areaIndex (4,1,7),true,(27697/100000)⟩⟩, ⟨.polynomial 53,[77, 2, 0],⟨areaIndex (0,1,7),false,(317321/1000000)⟩⟩,
    ⟨.polynomial 42,[0, 108, 2],⟨areaIndex (0,1,6),false,(43847/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(43847/1000000)⟩, ⟨areaIndex (0,1,7),false,(317321/1000000)⟩, ⟨areaIndex (4,1,7),true,(27697/100000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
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
  exact false_of_endpoints (l := 5) (u := 0)
    (index := areaIndex (0,1,6)) (low := (56363/500000)) (high := (43847/1000000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpmpmpp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
