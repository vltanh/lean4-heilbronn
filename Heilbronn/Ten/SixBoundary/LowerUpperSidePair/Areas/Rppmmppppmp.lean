module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppppmp

/-! Scalar-area row `rppmmppppmp` of the six-contact BIRR proof. -/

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

namespace rppmmppppmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
    ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (5,1,8) true ((3391848256/6163609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC048 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,1) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨3,0,5,1,6⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,5,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨5,4,1,6,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨1,0,4,6,7⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨1,3,5,6,8⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨6,0,2,5,1⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨6,0,3,5,1⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨6,2,4,5,1⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨6,2,4,1,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨6,4,5,1,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.affine (0,3,5,6))

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.affine (0,4,5,1))

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.affine (0,4,5,6))

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (0,4,1,6))

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (0,4,8,9))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.affine (0,5,1,7))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (0,5,6,8))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (2,3,1,6))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (2,4,5,6))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (2,4,6,7))

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.affine (4,5,1,6))

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.affine (4,5,8,9))

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.affine (4,1,6,7))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (4,6,8,9))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (4,7,8,9))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (0,4,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (4,7,8) 9)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨4,0,2,3,1⟩)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨6,0,4,5,8⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (0,3,1,6))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (0,1,6,8))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (3,4,1,7))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨1,0,3,6,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨6,3,4,5,1⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.affine (4,5,1,8))

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨0,3,4,5,6⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.affine (0,3,4,1))

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨3,0,2,1,6⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨4,0,3,1,6⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨6,0,2,3,5⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨8,0,5,1,9⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.affine (2,3,5,6))

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.affine (3,1,8,9))

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨6,0,2,4,1⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.affine (3,4,1,6))

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.affine (3,4,8,9))

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨6,0,5,1,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.affine (0,3,4,6))

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.fan (4,6,8) 9)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨6,0,2,1,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨6,2,3,4,5⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨8,2,3,4,6⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.affine (2,3,4,6))

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.fan (2,4,1) 6)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨0,5,1,6,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨6,0,4,5,1⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨6,2,4,5,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨6,3,5,1,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨8,0,4,5,6⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.plucker ⟨8,2,4,5,6⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨8,3,4,5,6⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.affine (3,4,5,8))

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.affine (3,5,6,8))

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.affine (4,5,6,8))

def clause100 : Clause := [(rel100.index facts true).getD []]

def terms101 : SignedPoly := [(-3,[(4,5,3)]), (-3,[(4,5,8)]), (11,[(4,5,9)])]

def clause101 : Clause := [(terms101.index facts).getD []]

theorem clause101_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause101).Holds (areaVars W) := by
  apply signed_clause hs terms101 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 4) (W 5)).1
  change min (3*sarea (W 4) (W 5) (W 3)) (5*sarea (W 4) (W 5) (W 3)) + min (3*sarea (W 4) (W 5) (W 4)) (5*sarea (W 4) (W 5) (W 4)) + min (3*sarea (W 4) (W 5) (W 8)) (5*sarea (W 4) (W 5) (W 8)) ≤ 11*sarea (W 4) (W 5) (W 9) at hb
  have hhC : 3*sarea (W 4) (W 5) (W 3) ≤ 5*sarea (W 4) (W 5) (W 3) := by
    have hd : 0 < sarea (W 4) (W 5) (W 3) := (show OrientHolds true (Bracket.eval W (4,5,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 4) (W 5) (W 8) ≤ 5*sarea (W 4) (W 5) (W 8) := by
    have hd : 0 < sarea (W 4) (W 5) (W 8) := (show OrientHolds true (Bracket.eval W (4,5,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₁₃, mul_zero, min_self, min_eq_left hhC, min_eq_left hhR] at hb
  norm_num [terms101,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    clause101_holds p hs, List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[22, 64, 38],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[22, 62, 59],⟨areaIndex (4,5,6),false,(570997/1000000)⟩⟩,
    ⟨.polynomial 2,[22, 63, 57],⟨areaIndex (4,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 3,[17, 53, 41],⟨areaIndex (2,1,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[14, 44, 33],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 5,[11, 34, 31],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 6,[76, 68, 75, 73, 28],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 7,[72, 67, 70, 69, 24],⟨areaIndex (0,3,4),true,(173963/1000000)⟩⟩,
    ⟨.polynomial 8,[70, 66, 69, 67, 29],⟨areaIndex (0,1,6),true,(7471/62500)⟩⟩, ⟨.polynomial 8,[30, 8, 70, 68, 71],⟨areaIndex (0,5,6),false,(30967/100000)⟩⟩,
    ⟨.polynomial 9,[76, 48, 74, 49, 32],⟨areaIndex (3,5,6),true,(6433/62500)⟩⟩, ⟨.polynomial 10,[63, 52, 60, 54, 27],⟨areaIndex (3,5,8),true,(186137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(186137/1000000)⟩, ⟨areaIndex (3,5,6),true,(6433/62500)⟩, ⟨areaIndex (0,5,6),false,(30967/100000)⟩,
    ⟨areaIndex (0,1,6),true,(7471/62500)⟩, ⟨areaIndex (0,3,4),true,(173963/1000000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,1,6),false,(3263/10000)⟩,
    ⟨areaIndex (4,1,6),false,(316233/500000)⟩, ⟨areaIndex (4,5,6),false,(570997/1000000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[63, 53, 61, 54, 20],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 11,[64, 54, 62, 55, 29],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩,
    ⟨.polynomial 12,[7, 47, 75, 61, 34],⟨areaIndex (2,4,6),true,(64171/500000)⟩⟩, ⟨.polynomial 13,[7, 44, 75, 55, 25],⟨areaIndex (0,4,9),true,(1981/15625)⟩⟩,
    ⟨.polynomial 14,[3, 50, 64, 57, 28],⟨areaIndex (3,4,5),true,(95803/500000)⟩⟩, ⟨.polynomial 15,[4, 47, 63, 58, 29],⟨areaIndex (3,4,7),true,(95803/500000)⟩⟩,
    ⟨.polynomial 16,[1, 47, 58, 52, 28],⟨areaIndex (4,5,9),true,(131723/1000000)⟩⟩, ⟨.polynomial 17,[1, 48, 59, 49, 29],⟨areaIndex (4,7,9),true,(131723/1000000)⟩⟩,
    ⟨.polynomial 18,[79, 54, 76, 55, 41],⟨areaIndex (5,1,8),true,(8569/62500)⟩⟩, ⟨.polynomial 19,[10, 0, 9, 49, 30],⟨areaIndex (5,6,8),true,(53607/500000)⟩⟩,
    ⟨.polynomial 20,[57, 0, 56, 50, 20],⟨areaIndex (5,1,8),true,(76893/500000)⟩⟩, ⟨.polynomial 21,[85, 48, 14, 55, 20],⟨areaIndex (0,1,7),true,(957/8000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(957/8000)⟩, ⟨areaIndex (5,1,8),true,(76893/500000)⟩, ⟨areaIndex (5,6,8),true,(53607/500000)⟩,
    ⟨areaIndex (5,1,8),true,(8569/62500)⟩, ⟨areaIndex (4,7,9),true,(131723/1000000)⟩, ⟨areaIndex (4,5,9),true,(131723/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(95803/500000)⟩, ⟨areaIndex (3,4,5),true,(95803/500000)⟩, ⟨areaIndex (0,4,9),true,(1981/15625)⟩,
    ⟨areaIndex (2,4,6),true,(64171/500000)⟩, ⟨areaIndex (3,1,8),true,(44673/200000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[62, 1, 10, 52, 33],⟨areaIndex (1,6,8),true,(3887/31250)⟩⟩, ⟨.polynomial 23,[93, 53, 16, 70, 21],⟨areaIndex (0,5,6),true,(28397/250000)⟩⟩,
    ⟨.polynomial 23,[94, 54, 17, 71, 16],⟨areaIndex (2,1,6),true,(14961/125000)⟩⟩, ⟨.polynomial 24,[91, 55, 1, 65, 26],⟨areaIndex (3,5,6),true,(459/4000)⟩⟩,
    ⟨.polynomial 25,[13, 56, 73, 61, 24],⟨areaIndex (4,5,6),true,(23657/125000)⟩⟩, ⟨.polynomial 26,[14, 54, 73, 62, 25],⟨areaIndex (4,6,7),true,(58049/500000)⟩⟩,
    ⟨.polynomial 27,[1, 5, 61, 58, 27],⟨areaIndex (5,6,8),true,(32059/200000)⟩⟩, ⟨.polynomial 28,[71, 55, 67, 60, 26],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩,
    ⟨.polynomial 29,[96, 6, 4],⟨areaIndex (0,3,5),true,(160669/500000)⟩⟩, ⟨.polynomial 30,[53, 92, 40],⟨areaIndex (0,4,5),false,(181157/250000)⟩⟩,
    ⟨.polynomial 31,[95, 8, 5],⟨areaIndex (0,4,5),true,(98961/250000)⟩⟩, ⟨.polynomial 32,[55, 96, 26],⟨areaIndex (4,1,6),false,(60593/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,1,6),false,(60593/100000)⟩, ⟨areaIndex (0,4,5),true,(98961/250000)⟩, ⟨areaIndex (0,4,5),false,(181157/250000)⟩,
    ⟨areaIndex (0,3,5),true,(160669/500000)⟩, ⟨areaIndex (4,6,9),true,(29567/250000)⟩, ⟨areaIndex (5,6,8),true,(32059/200000)⟩,
    ⟨areaIndex (4,6,7),true,(58049/500000)⟩, ⟨areaIndex (4,5,6),true,(23657/125000)⟩, ⟨areaIndex (3,5,6),true,(459/4000)⟩,
    ⟨areaIndex (2,1,6),true,(14961/125000)⟩, ⟨areaIndex (0,5,6),true,(28397/250000)⟩, ⟨areaIndex (1,6,8),true,(3887/31250)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[20, 89, 65],⟨areaIndex (0,4,8),true,(19549/62500)⟩⟩, ⟨.polynomial 34,[94, 13, 64],⟨areaIndex (0,5,1),true,(489/1600)⟩⟩,
    ⟨.polynomial 35,[12, 92, 7],⟨areaIndex (0,5,8),true,(366883/1000000)⟩⟩, ⟨.polynomial 36,[89, 12, 77],⟨areaIndex (2,3,1),true,(38211/125000)⟩⟩,
    ⟨.polynomial 37,[25, 85, 11],⟨areaIndex (2,4,5),true,(205299/500000)⟩⟩, ⟨.polynomial 38,[26, 85, 11],⟨areaIndex (2,4,7),true,(2109/6250)⟩⟩,
    ⟨.polynomial 39,[49, 6, 70],⟨areaIndex (4,5,6),false,(512093/1000000)⟩⟩, ⟨.polynomial 40,[24, 72, 69],⟨areaIndex (4,5,8),true,(317723/1000000)⟩⟩,
    ⟨.polynomial 41,[76, 14, 69],⟨areaIndex (4,1,6),true,(151049/500000)⟩⟩, ⟨.polynomial 42,[13, 74, 69],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 43,[26, 75, 69],⟨areaIndex (4,7,8),true,(317723/1000000)⟩⟩, ⟨.polynomial 44,[57],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(411739/1000000)⟩, ⟨areaIndex (4,7,8),true,(317723/1000000)⟩, ⟨areaIndex (4,6,8),true,(76067/250000)⟩,
    ⟨areaIndex (4,1,6),true,(151049/500000)⟩, ⟨areaIndex (4,5,8),true,(317723/1000000)⟩, ⟨areaIndex (4,5,6),false,(512093/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(2109/6250)⟩, ⟨areaIndex (2,4,5),true,(205299/500000)⟩, ⟨areaIndex (2,3,1),true,(38211/125000)⟩,
    ⟨areaIndex (0,5,8),true,(366883/1000000)⟩, ⟨areaIndex (0,5,1),true,(489/1600)⟩, ⟨areaIndex (0,4,8),true,(19549/62500)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[40, 11, 51, 50, 49, 48],⟨areaIndex (0,4,9),true,(132749/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[16, 14, 10, 52, 51, 50, 49],⟨areaIndex (0,5,9),true,(354079/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[99, 62, 53, 52, 51, 50],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[62, 59, 54, 53, 52, 51],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,5, false⟩,[35, 8, 55, 54, 53, 52],⟨areaIndex (4,5,9),true,(138907/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[35, 6, 56, 55, 54, 53],⟨areaIndex (4,7,9),true,(138907/1000000)⟩⟩,
    ⟨.polynomial 45,[5, 107, 83],⟨areaIndex (0,4,8),true,(318749/1000000)⟩⟩, ⟨.polynomial 5,[2, 84, 81],⟨areaIndex (4,5,8),true,(324907/1000000)⟩⟩,
    ⟨.polynomial 46,[2, 85, 79],⟨areaIndex (4,7,8),true,(324907/1000000)⟩⟩, ⟨.polynomial 6,[127, 119, 126, 49, 79],⟨areaIndex (0,2,4),true,(20013/125000)⟩⟩,
    ⟨.polynomial 8,[120, 32, 119, 20, 24],⟨areaIndex (0,1,6),true,(148011/1000000)⟩⟩, ⟨.polynomial 8,[25, 58, 120, 21, 121],⟨areaIndex (0,5,6),false,(145631/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(145631/500000)⟩, ⟨areaIndex (0,1,6),true,(148011/1000000)⟩, ⟨areaIndex (0,2,4),true,(20013/125000)⟩,
    ⟨areaIndex (4,7,8),true,(324907/1000000)⟩, ⟨areaIndex (4,5,8),true,(324907/1000000)⟩, ⟨areaIndex (0,4,8),true,(318749/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(138907/1000000)⟩, ⟨areaIndex (4,5,9),true,(138907/1000000)⟩, ⟨areaIndex (3,1,9),false,(300283/500000)⟩,
    ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (0,5,9),true,(354079/1000000)⟩, ⟨areaIndex (0,4,9),true,(132749/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 11,[20, 101, 109, 12, 68],⟨areaIndex (2,3,4),true,(199507/1000000)⟩⟩, ⟨.polynomial 11,[21, 102, 110, 13, 77],⟨areaIndex (3,1,8),true,(265957/1000000)⟩⟩,
    ⟨.polynomial 47,[4, 14, 124, 1, 75],⟨areaIndex (0,3,4),true,(206369/1000000)⟩⟩, ⟨.polynomial 12,[5, 18, 124, 110, 83],⟨areaIndex (2,4,6),true,(4311/31250)⟩⟩,
    ⟨.polynomial 13,[1, 93, 9, 104, 74],⟨areaIndex (0,4,9),true,(146981/1000000)⟩⟩, ⟨.polynomial 14,[4, 9, 24, 106, 77],⟨areaIndex (3,4,5),true,(137933/500000)⟩⟩,
    ⟨.polynomial 48,[5, 20, 2, 107, 78],⟨areaIndex (3,4,6),true,(38137/250000)⟩⟩, ⟨.polynomial 15,[6, 10, 25, 108, 79],⟨areaIndex (3,4,7),true,(61119/250000)⟩⟩,
    ⟨.polynomial 16,[2, 97, 108, 12, 78],⟨areaIndex (4,5,9),true,(42039/250000)⟩⟩, ⟨.polynomial 49,[2, 98, 109, 23, 79],⟨areaIndex (4,6,9),true,(127863/1000000)⟩⟩,
    ⟨.polynomial 17,[2, 99, 110, 13, 80],⟨areaIndex (4,7,9),true,(15937/100000)⟩⟩, ⟨.polynomial 20,[106, 40, 15, 99, 28],⟨areaIndex (5,1,8),true,(206127/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(206127/1000000)⟩, ⟨areaIndex (4,7,9),true,(15937/100000)⟩, ⟨areaIndex (4,6,9),true,(127863/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(42039/250000)⟩, ⟨areaIndex (3,4,7),true,(61119/250000)⟩, ⟨areaIndex (3,4,6),true,(38137/250000)⟩,
    ⟨areaIndex (3,4,5),true,(137933/500000)⟩, ⟨areaIndex (0,4,9),true,(146981/1000000)⟩, ⟨areaIndex (2,4,6),true,(4311/31250)⟩,
    ⟨areaIndex (0,3,4),true,(206369/1000000)⟩, ⟨areaIndex (3,1,8),true,(265957/1000000)⟩, ⟨areaIndex (2,3,4),true,(199507/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 21,[134, 97, 13, 104, 36],⟨areaIndex (0,1,7),true,(64617/500000)⟩⟩, ⟨.polynomial 22,[111, 1, 11, 101, 82],⟨areaIndex (1,6,8),true,(151577/1000000)⟩⟩,
    ⟨.polynomial 23,[142, 102, 15, 119, 70],⟨areaIndex (0,5,6),true,(15213/125000)⟩⟩, ⟨.polynomial 23,[143, 103, 16, 120, 15],⟨areaIndex (2,1,6),true,(17043/125000)⟩⟩,
    ⟨.polynomial 50,[137, 45, 1, 30, 33],⟨areaIndex (0,6,8),true,(101423/1000000)⟩⟩, ⟨.polynomial 25,[13, 105, 122, 32, 73],⟨areaIndex (4,5,6),true,(25507/125000)⟩⟩,
    ⟨.polynomial 26,[14, 103, 122, 33, 74],⟨areaIndex (4,6,7),true,(6271/50000)⟩⟩, ⟨.polynomial 27,[1, 5, 33, 107, 43],⟨areaIndex (5,6,8),true,(38229/200000)⟩⟩,
    ⟨.polynomial 51,[15, 106, 30, 109, 74],⟨areaIndex (0,8,9),true,(12337/125000)⟩⟩, ⟨.polynomial 52,[145, 22, 119],⟨areaIndex (0,3,1),true,(334011/1000000)⟩⟩,
    ⟨.polynomial 30,[102, 44, 89],⟨areaIndex (0,4,5),false,(698003/1000000)⟩⟩, ⟨.polynomial 31,[0, 144, 8],⟨areaIndex (4,5,6),false,(483299/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(483299/1000000)⟩, ⟨areaIndex (0,4,5),false,(698003/1000000)⟩, ⟨areaIndex (0,3,1),true,(334011/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(12337/125000)⟩, ⟨areaIndex (5,6,8),true,(38229/200000)⟩, ⟨areaIndex (4,6,7),true,(6271/50000)⟩,
    ⟨areaIndex (4,5,6),true,(25507/125000)⟩, ⟨areaIndex (0,6,8),true,(101423/1000000)⟩, ⟨areaIndex (2,1,6),true,(17043/125000)⟩,
    ⟨areaIndex (0,5,6),true,(15213/125000)⟩, ⟨areaIndex (1,6,8),true,(151577/1000000)⟩, ⟨areaIndex (0,1,7),true,(64617/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 32,[104, 145, 25],⟨areaIndex (4,1,6),false,(115491/200000)⟩⟩, ⟨.polynomial 33,[20, 4, 114],⟨areaIndex (0,4,8),true,(338677/1000000)⟩⟩,
    ⟨.polynomial 34,[143, 13, 113],⟨areaIndex (0,5,1),true,(157617/500000)⟩⟩, ⟨.polynomial 35,[12, 10, 7],⟨areaIndex (0,5,8),true,(6473/15625)⟩⟩,
    ⟨.polynomial 53,[29, 11, 14],⟨areaIndex (0,1,8),true,(401011/1000000)⟩⟩, ⟨.polynomial 36,[139, 13, 127],⟨areaIndex (2,3,1),true,(40293/125000)⟩⟩,
    ⟨.polynomial 37,[26, 135, 12],⟨areaIndex (2,4,5),true,(6797/15625)⟩⟩, ⟨.polynomial 38,[27, 135, 12],⟨areaIndex (2,4,7),true,(89093/250000)⟩⟩,
    ⟨.polynomial 54,[24, 129, 124],⟨areaIndex (3,4,1),true,(107619/250000)⟩⟩, ⟨.polynomial 40,[24, 122, 119],⟨areaIndex (4,5,8),true,(88539/250000)⟩⟩,
    ⟨.polynomial 41,[126, 15, 119],⟨areaIndex (4,1,6),true,(15571/50000)⟩⟩, ⟨.polynomial 42,[25, 124, 119],⟨areaIndex (4,6,8),true,(313863/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(313863/1000000)⟩, ⟨areaIndex (4,1,6),true,(15571/50000)⟩, ⟨areaIndex (4,5,8),true,(88539/250000)⟩,
    ⟨areaIndex (3,4,1),true,(107619/250000)⟩, ⟨areaIndex (2,4,7),true,(89093/250000)⟩, ⟨areaIndex (2,4,5),true,(6797/15625)⟩,
    ⟨areaIndex (2,3,1),true,(40293/125000)⟩, ⟨areaIndex (0,1,8),true,(401011/1000000)⟩, ⟨areaIndex (0,5,8),true,(6473/15625)⟩,
    ⟨areaIndex (0,5,1),true,(157617/500000)⟩, ⟨areaIndex (0,4,8),true,(338677/1000000)⟩, ⟨areaIndex (4,1,6),false,(115491/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 43,[25, 125, 119],⟨areaIndex (4,7,8),true,(34537/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[34, 11, 100, 99, 98, 97],⟨areaIndex (0,4,9),true,(18581/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,5, false⟩,[32, 4, 101, 100, 99, 98],⟨areaIndex (4,5,9),true,(10739/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[31, 2, 102, 101, 100, 99],⟨areaIndex (4,7,9),true,(160867/1000000)⟩⟩,
    ⟨.polynomial 45,[2, 19, 129],⟨areaIndex (0,4,8),true,(42543/125000)⟩⟩, ⟨.polynomial 5,[2, 130, 127],⟨areaIndex (4,5,8),true,(5591/15625)⟩⟩,
    ⟨.polynomial 46,[2, 131, 125],⟨areaIndex (4,7,8),true,(346867/1000000)⟩⟩, ⟨.polynomial 6,[173, 165, 172, 40, 125],⟨areaIndex (0,2,4),true,(166081/1000000)⟩⟩,
    ⟨.polynomial 8,[166, 29, 165, 17, 21],⟨areaIndex (0,1,6),true,(81503/500000)⟩⟩, ⟨.polynomial 8,[22, 104, 166, 18, 167],⟨areaIndex (0,5,6),false,(34721/125000)⟩⟩,
    ⟨.polynomial 55,[176, 44, 24, 155, 120],⟨areaIndex (0,3,8),true,(54457/500000)⟩⟩, ⟨.polynomial 56,[25, 148, 0, 14, 115],⟨areaIndex (0,3,4),true,(226137/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(226137/1000000)⟩, ⟨areaIndex (0,3,8),true,(54457/500000)⟩, ⟨areaIndex (0,5,6),false,(34721/125000)⟩,
    ⟨areaIndex (0,1,6),true,(81503/500000)⟩, ⟨areaIndex (0,2,4),true,(166081/1000000)⟩, ⟨areaIndex (4,7,8),true,(346867/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(5591/15625)⟩, ⟨areaIndex (0,4,8),true,(42543/125000)⟩, ⟨areaIndex (4,7,9),true,(160867/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(10739/62500)⟩, ⟨areaIndex (0,4,9),true,(18581/125000)⟩, ⟨areaIndex (4,7,8),true,(34537/100000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 11,[18, 149, 157, 15, 116],⟨areaIndex (2,3,4),true,(209823/1000000)⟩⟩, ⟨.polynomial 11,[19, 150, 158, 16, 125],⟨areaIndex (3,1,8),true,(69927/250000)⟩⟩,
    ⟨.polynomial 12,[6, 15, 171, 157, 130],⟨areaIndex (2,4,6),true,(142049/1000000)⟩⟩, ⟨.polynomial 13,[3, 140, 10, 151, 121],⟨areaIndex (0,4,9),true,(79279/500000)⟩⟩,
    ⟨.polynomial 14,[3, 10, 21, 153, 124],⟨areaIndex (3,4,5),true,(75529/250000)⟩⟩, ⟨.polynomial 48,[4, 17, 2, 154, 125],⟨areaIndex (3,4,6),true,(162229/1000000)⟩⟩,
    ⟨.polynomial 15,[5, 11, 22, 155, 126],⟨areaIndex (3,4,7),true,(6621/25000)⟩⟩, ⟨.polynomial 16,[2, 144, 155, 13, 125],⟨areaIndex (4,5,9),true,(184717/1000000)⟩⟩,
    ⟨.polynomial 49,[2, 145, 156, 20, 126],⟨areaIndex (4,6,9),true,(66629/500000)⟩⟩, ⟨.polynomial 17,[2, 146, 157, 14, 127],⟨areaIndex (4,7,9),true,(171217/1000000)⟩⟩,
    ⟨.polynomial 20,[153, 38, 16, 146, 122],⟨areaIndex (4,5,6),true,(213717/1000000)⟩⟩, ⟨.polynomial 57,[14, 9, 30, 157, 141],⟨areaIndex (1,6,8),true,(164403/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(164403/1000000)⟩, ⟨areaIndex (4,5,6),true,(213717/1000000)⟩, ⟨areaIndex (4,7,9),true,(171217/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(66629/500000)⟩, ⟨areaIndex (4,5,9),true,(184717/1000000)⟩, ⟨areaIndex (3,4,7),true,(6621/25000)⟩,
    ⟨areaIndex (3,4,6),true,(162229/1000000)⟩, ⟨areaIndex (3,4,5),true,(75529/250000)⟩, ⟨areaIndex (0,4,9),true,(79279/500000)⟩,
    ⟨areaIndex (2,4,6),true,(142049/1000000)⟩, ⟨areaIndex (3,1,8),true,(69927/250000)⟩, ⟨areaIndex (2,3,4),true,(209823/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 21,[182, 145, 15, 152, 35],⟨areaIndex (0,1,7),true,(69011/500000)⟩⟩, ⟨.polynomial 23,[189, 149, 16, 166, 117],⟨areaIndex (0,5,6),true,(125977/1000000)⟩⟩,
    ⟨.polynomial 23,[190, 150, 17, 167, 16],⟨areaIndex (2,1,6),true,(36997/250000)⟩⟩, ⟨.polynomial 50,[184, 43, 1, 27, 39],⟨areaIndex (0,6,8),true,(118593/1000000)⟩⟩,
    ⟨.polynomial 26,[13, 149, 168, 29, 120],⟨areaIndex (4,6,7),true,(32311/250000)⟩⟩, ⟨.polynomial 27,[6, 5, 29, 153, 40],⟨areaIndex (5,6,8),true,(21249/100000)⟩⟩,
    ⟨.polynomial 58,[25, 152, 38, 155, 132],⟨areaIndex (0,8,9),true,(13329/125000)⟩⟩, ⟨.polynomial 52,[191, 22, 165],⟨areaIndex (0,3,1),true,(174503/500000)⟩⟩,
    ⟨.polynomial 30,[148, 41, 135],⟨areaIndex (0,4,5),false,(344197/500000)⟩⟩, ⟨.polynomial 32,[149, 190, 24],⟨areaIndex (4,1,6),false,(28123/50000)⟩⟩,
    ⟨.polynomial 33,[18, 3, 159],⟨areaIndex (0,4,8),true,(35819/100000)⟩⟩, ⟨.polynomial 34,[188, 10, 158],⟨areaIndex (0,5,1),true,(162011/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(162011/500000)⟩, ⟨areaIndex (0,4,8),true,(35819/100000)⟩, ⟨areaIndex (4,1,6),false,(28123/50000)⟩,
    ⟨areaIndex (0,4,5),false,(344197/500000)⟩, ⟨areaIndex (0,3,1),true,(174503/500000)⟩, ⟨areaIndex (0,8,9),true,(13329/125000)⟩,
    ⟨areaIndex (5,6,8),true,(21249/100000)⟩, ⟨areaIndex (4,6,7),true,(32311/250000)⟩, ⟨areaIndex (0,6,8),true,(118593/1000000)⟩,
    ⟨areaIndex (2,1,6),true,(36997/250000)⟩, ⟨areaIndex (0,5,6),true,(125977/1000000)⟩, ⟨areaIndex (0,1,7),true,(69011/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 35,[10, 8, 6],⟨areaIndex (0,5,8),true,(22853/50000)⟩⟩, ⟨.polynomial 53,[28, 9, 13],⟨areaIndex (0,1,8),true,(223001/500000)⟩⟩,
    ⟨.polynomial 36,[184, 11, 172],⟨areaIndex (2,3,1),true,(83497/250000)⟩⟩, ⟨.polynomial 37,[24, 180, 16],⟨areaIndex (2,4,5),true,(224383/500000)⟩⟩,
    ⟨.polynomial 38,[25, 180, 11],⟨areaIndex (2,4,7),true,(364293/1000000)⟩⟩, ⟨.polynomial 54,[22, 174, 169],⟨areaIndex (3,4,1),true,(11271/25000)⟩⟩,
    ⟨.polynomial 39,[145, 8, 166],⟨areaIndex (4,5,6),false,(468623/1000000)⟩⟩, ⟨.polynomial 40,[23, 168, 165],⟨areaIndex (4,5,8),true,(370717/1000000)⟩⟩,
    ⟨.polynomial 41,[172, 15, 165],⟨areaIndex (4,1,6),true,(78811/250000)⟩⟩, ⟨.polynomial 42,[24, 170, 165],⟨areaIndex (4,6,8),true,(159629/500000)⟩⟩,
    ⟨.polynomial 43,[24, 171, 165],⟨areaIndex (4,7,8),true,(357217/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[35, 12, 146, 145, 144, 143],⟨areaIndex (0,4,9),true,(159361/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(159361/1000000)⟩, ⟨areaIndex (4,7,8),true,(357217/1000000)⟩, ⟨areaIndex (4,6,8),true,(159629/500000)⟩,
    ⟨areaIndex (4,1,6),true,(78811/250000)⟩, ⟨areaIndex (4,5,8),true,(370717/1000000)⟩, ⟨areaIndex (4,5,6),false,(468623/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(11271/25000)⟩, ⟨areaIndex (2,4,7),true,(364293/1000000)⟩, ⟨areaIndex (2,4,5),true,(224383/500000)⟩,
    ⟨areaIndex (2,3,1),true,(83497/250000)⟩, ⟨areaIndex (0,1,8),true,(223001/500000)⟩, ⟨areaIndex (0,5,8),true,(22853/50000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 45,[0, 17, 173],⟨areaIndex (0,4,8),true,(358993/1000000)⟩⟩, ⟨.polynomial 6,[215, 207, 214, 37, 167],⟨areaIndex (0,2,4),true,(2652/15625)⟩⟩,
    ⟨.polynomial 7,[18, 1, 39, 208, 163],⟨areaIndex (0,3,4),true,(245431/1000000)⟩⟩, ⟨.polynomial 8,[209, 25, 208, 15, 18],⟨areaIndex (0,1,6),true,(170777/1000000)⟩⟩,
    ⟨.polynomial 8,[19, 147, 209, 16, 210],⟨areaIndex (0,5,6),false,(54437/200000)⟩⟩, ⟨.polynomial 55,[219, 39, 21, 198, 163],⟨areaIndex (0,3,8),true,(114133/1000000)⟩⟩,
    ⟨.polynomial 11,[15, 191, 199, 12, 158],⟨areaIndex (2,3,4),true,(349/1600)⟩⟩, ⟨.polynomial 11,[16, 192, 200, 13, 167],⟨areaIndex (3,1,8),true,(11631/40000)⟩⟩,
    ⟨.polynomial 12,[6, 11, 213, 199, 172],⟨areaIndex (2,4,6),true,(14423/100000)⟩⟩, ⟨.polynomial 13,[6, 182, 8, 193, 163],⟨areaIndex (0,4,9),true,(84589/500000)⟩⟩,
    ⟨.polynomial 14,[3, 14, 18, 195, 166],⟨areaIndex (3,4,5),true,(316913/1000000)⟩⟩, ⟨.polynomial 48,[4, 13, 2, 196, 167],⟨areaIndex (3,4,6),true,(84491/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(84491/500000)⟩, ⟨areaIndex (3,4,5),true,(316913/1000000)⟩, ⟨areaIndex (0,4,9),true,(84589/500000)⟩,
    ⟨areaIndex (2,4,6),true,(14423/100000)⟩, ⟨areaIndex (3,1,8),true,(11631/40000)⟩, ⟨areaIndex (2,3,4),true,(349/1600)⟩,
    ⟨areaIndex (0,3,8),true,(114133/1000000)⟩, ⟨areaIndex (0,5,6),false,(54437/200000)⟩, ⟨areaIndex (0,1,6),true,(170777/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(245431/1000000)⟩, ⟨areaIndex (0,2,4),true,(2652/15625)⟩, ⟨areaIndex (0,4,8),true,(358993/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 15,[5, 13, 19, 197, 168],⟨areaIndex (3,4,7),true,(276139/1000000)⟩⟩, ⟨.polynomial 16,[2, 186, 197, 17, 167],⟨areaIndex (4,5,9),true,(48117/250000)⟩⟩,
    ⟨.polynomial 49,[2, 187, 198, 16, 168],⟨areaIndex (4,6,9),true,(68329/500000)⟩⟩, ⟨.polynomial 17,[2, 188, 199, 16, 169],⟨areaIndex (4,7,9),true,(44319/250000)⟩⟩,
    ⟨.polynomial 20,[195, 34, 20, 188, 164],⟨areaIndex (4,5,6),true,(223861/1000000)⟩⟩, ⟨.polynomial 20,[196, 35, 21, 189, 22],⟨areaIndex (5,1,8),true,(262879/1000000)⟩⟩,
    ⟨.polynomial 57,[14, 10, 28, 200, 184],⟨areaIndex (1,6,8),true,(90381/500000)⟩⟩, ⟨.polynomial 21,[225, 188, 15, 195, 33],⟨areaIndex (0,1,7),true,(71493/500000)⟩⟩,
    ⟨.polynomial 23,[232, 192, 16, 209, 160],⟨areaIndex (0,5,6),true,(2003/15625)⟩⟩, ⟨.polynomial 23,[233, 193, 17, 210, 16],⟨areaIndex (2,1,6),true,(153679/1000000)⟩⟩,
    ⟨.polynomial 50,[227, 40, 1, 24, 27],⟨areaIndex (0,6,8),true,(64751/500000)⟩⟩, ⟨.polynomial 26,[14, 192, 211, 26, 163],⟨areaIndex (4,6,7),true,(32739/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(32739/250000)⟩, ⟨areaIndex (0,6,8),true,(64751/500000)⟩, ⟨areaIndex (2,1,6),true,(153679/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(2003/15625)⟩, ⟨areaIndex (0,1,7),true,(71493/500000)⟩, ⟨areaIndex (1,6,8),true,(90381/500000)⟩,
    ⟨areaIndex (5,1,8),true,(262879/1000000)⟩, ⟨areaIndex (4,5,6),true,(223861/1000000)⟩, ⟨areaIndex (4,7,9),true,(44319/250000)⟩,
    ⟨areaIndex (4,6,9),true,(68329/500000)⟩, ⟨areaIndex (4,5,9),true,(48117/250000)⟩, ⟨areaIndex (3,4,7),true,(276139/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 59,[12, 196, 206, 7, 38],⟨areaIndex (3,5,6),true,(24167/200000)⟩⟩, ⟨.polynomial 27,[8, 6, 27, 197, 39],⟨areaIndex (5,6,8),true,(230307/1000000)⟩⟩,
    ⟨.polynomial 58,[25, 196, 37, 199, 176],⟨areaIndex (0,8,9),true,(57657/500000)⟩⟩, ⟨.polynomial 29,[235, 6, 2],⟨areaIndex (0,3,5),true,(342027/1000000)⟩⟩,
    ⟨.polynomial 52,[236, 24, 210],⟨areaIndex (0,3,1),true,(356777/1000000)⟩⟩, ⟨.polynomial 30,[193, 41, 180],⟨areaIndex (0,4,5),false,(339803/500000)⟩⟩,
    ⟨.polynomial 31,[0, 235, 9],⟨areaIndex (4,5,6),false,(229207/500000)⟩⟩, ⟨.polynomial 32,[195, 236, 27],⟨areaIndex (4,1,6),false,(554689/1000000)⟩⟩,
    ⟨.polynomial 33,[22, 5, 205],⟨areaIndex (0,4,8),true,(94373/250000)⟩⟩, ⟨.polynomial 34,[234, 13, 204],⟨areaIndex (0,5,1),true,(164493/500000)⟩⟩,
    ⟨.polynomial 35,[13, 11, 8],⟨areaIndex (0,5,8),true,(488001/1000000)⟩⟩, ⟨.polynomial 53,[31, 12, 16],⟨areaIndex (0,1,8),true,(481041/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(481041/1000000)⟩, ⟨areaIndex (0,5,8),true,(488001/1000000)⟩, ⟨areaIndex (0,5,1),true,(164493/500000)⟩,
    ⟨areaIndex (0,4,8),true,(94373/250000)⟩, ⟨areaIndex (4,1,6),false,(554689/1000000)⟩, ⟨areaIndex (4,5,6),false,(229207/500000)⟩,
    ⟨areaIndex (0,4,5),false,(339803/500000)⟩, ⟨areaIndex (0,3,1),true,(356777/1000000)⟩, ⟨areaIndex (0,3,5),true,(342027/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(57657/500000)⟩, ⟨areaIndex (5,6,8),true,(230307/1000000)⟩, ⟨areaIndex (3,5,6),true,(24167/200000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 36,[230, 14, 218],⟨areaIndex (2,3,1),true,(339679/1000000)⟩⟩, ⟨.polynomial 37,[28, 226, 20],⟨areaIndex (2,4,5),true,(461091/1000000)⟩⟩,
    ⟨.polynomial 38,[29, 226, 14],⟨areaIndex (2,4,7),true,(184093/500000)⟩⟩, ⟨.polynomial 54,[26, 220, 215],⟨areaIndex (3,4,1),true,(462139/1000000)⟩⟩,
    ⟨.polynomial 39,[191, 23, 212],⟨areaIndex (4,1,6),true,(158849/500000)⟩⟩, ⟨.polynomial 60,[192, 190, 23],⟨areaIndex (4,5,8),false,(327827/500000)⟩⟩,
    ⟨.polynomial 60,[193, 46, 191],⟨areaIndex (5,1,8),false,(68477/125000)⟩⟩, ⟨.polynomial 40,[29, 216, 213],⟨areaIndex (4,5,8),true,(94617/250000)⟩⟩,
    ⟨.polynomial 42,[29, 217, 212],⟨areaIndex (4,6,8),true,(161329/500000)⟩⟩, ⟨.polynomial 43,[29, 218, 212],⟨areaIndex (4,7,8),true,(90819/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[43, 13, 193, 192, 191, 190],⟨areaIndex (0,4,9),true,(5309/31250)⟩⟩, ⟨.polynomial 45,[0, 20, 220],⟨areaIndex (0,4,8),true,(189101/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(189101/500000)⟩, ⟨areaIndex (0,4,9),true,(5309/31250)⟩, ⟨areaIndex (4,7,8),true,(90819/250000)⟩,
    ⟨areaIndex (4,6,8),true,(161329/500000)⟩, ⟨areaIndex (4,5,8),true,(94617/250000)⟩, ⟨areaIndex (5,1,8),false,(68477/125000)⟩,
    ⟨areaIndex (4,5,8),false,(327827/500000)⟩, ⟨areaIndex (4,1,6),true,(158849/500000)⟩, ⟨areaIndex (3,4,1),true,(462139/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(184093/500000)⟩, ⟨areaIndex (2,4,5),true,(461091/1000000)⟩, ⟨areaIndex (2,3,1),true,(339679/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 6,[262, 254, 261, 45, 214],⟨areaIndex (0,2,4),true,(173287/1000000)⟩⟩, ⟨.polynomial 61,[46, 28, 21, 254, 19],⟨areaIndex (0,3,6),true,(93099/1000000)⟩⟩,
    ⟨.polynomial 7,[21, 2, 44, 256, 211],⟨areaIndex (0,3,4),true,(130819/500000)⟩⟩, ⟨.polynomial 8,[257, 30, 256, 17, 21],⟨areaIndex (0,1,6),true,(87963/500000)⟩⟩,
    ⟨.polynomial 8,[22, 195, 257, 18, 258],⟨areaIndex (0,5,6),false,(26749/100000)⟩⟩, ⟨.polynomial 62,[258, 18, 5, 32, 23],⟨areaIndex (0,6,8),true,(138119/1000000)⟩⟩,
    ⟨.polynomial 55,[268, 46, 25, 247, 212],⟨areaIndex (0,3,8),true,(7347/62500)⟩⟩, ⟨.polynomial 11,[18, 240, 248, 15, 207],⟨areaIndex (2,3,4),true,(44477/200000)⟩⟩,
    ⟨.polynomial 11,[19, 241, 249, 16, 216],⟨areaIndex (3,1,8),true,(148227/500000)⟩⟩, ⟨.polynomial 12,[8, 16, 262, 248, 221],⟨areaIndex (2,4,6),true,(3653/25000)⟩⟩,
    ⟨.polynomial 13,[7, 231, 10, 242, 212],⟨areaIndex (0,4,9),true,(179091/1000000)⟩⟩, ⟨.polynomial 14,[3, 15, 21, 244, 215],⟨areaIndex (3,4,5),true,(327281/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(327281/1000000)⟩, ⟨areaIndex (0,4,9),true,(179091/1000000)⟩, ⟨areaIndex (2,4,6),true,(3653/25000)⟩,
    ⟨areaIndex (3,1,8),true,(148227/500000)⟩, ⟨areaIndex (2,3,4),true,(44477/200000)⟩, ⟨areaIndex (0,3,8),true,(7347/62500)⟩,
    ⟨areaIndex (0,6,8),true,(138119/1000000)⟩, ⟨areaIndex (0,5,6),false,(26749/100000)⟩, ⟨areaIndex (0,1,6),true,(87963/500000)⟩,
    ⟨areaIndex (0,3,4),true,(130819/500000)⟩, ⟨areaIndex (0,3,6),true,(93099/1000000)⟩, ⟨areaIndex (0,2,4),true,(173287/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 48,[4, 15, 2, 245, 216],⟨areaIndex (3,4,6),true,(173047/1000000)⟩⟩, ⟨.polynomial 15,[5, 15, 22, 246, 217],⟨areaIndex (3,4,7),true,(141111/500000)⟩⟩,
    ⟨.polynomial 16,[2, 235, 246, 18, 216],⟨areaIndex (4,5,9),true,(197539/1000000)⟩⟩, ⟨.polynomial 49,[2, 236, 247, 18, 217],⟨areaIndex (4,6,9),true,(34687/250000)⟩⟩,
    ⟨.polynomial 17,[2, 237, 248, 18, 218],⟨areaIndex (4,7,9),true,(7227/40000)⟩⟩, ⟨.polynomial 20,[244, 39, 21, 237, 22],⟨areaIndex (4,5,6),true,(231849/1000000)⟩⟩,
    ⟨.polynomial 20,[245, 40, 22, 238, 35],⟨areaIndex (5,1,8),true,(138533/500000)⟩⟩, ⟨.polynomial 57,[15, 10, 31, 249, 233],⟨areaIndex (1,6,8),true,(12011/62500)⟩⟩,
    ⟨.polynomial 21,[274, 237, 16, 244, 36],⟨areaIndex (0,1,7),true,(145853/1000000)⟩⟩, ⟨.polynomial 23,[281, 241, 17, 258, 209],⟨areaIndex (0,5,6),true,(6483/50000)⟩⟩,
    ⟨.polynomial 23,[282, 242, 18, 259, 17],⟨areaIndex (2,1,6),true,(158167/1000000)⟩⟩, ⟨.polynomial 26,[13, 240, 259, 30, 211],⟨areaIndex (4,6,7),true,(66097/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(66097/500000)⟩, ⟨areaIndex (2,1,6),true,(158167/1000000)⟩, ⟨areaIndex (0,5,6),true,(6483/50000)⟩,
    ⟨areaIndex (0,1,7),true,(145853/1000000)⟩, ⟨areaIndex (1,6,8),true,(12011/62500)⟩, ⟨areaIndex (5,1,8),true,(138533/500000)⟩,
    ⟨areaIndex (4,5,6),true,(231849/1000000)⟩, ⟨areaIndex (4,7,9),true,(7227/40000)⟩, ⟨areaIndex (4,6,9),true,(34687/250000)⟩,
    ⟨areaIndex (4,5,9),true,(197539/1000000)⟩, ⟨areaIndex (3,4,7),true,(141111/500000)⟩, ⟨areaIndex (3,4,6),true,(173047/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 59,[11, 244, 254, 6, 40],⟨areaIndex (3,5,6),true,(15739/125000)⟩⟩, ⟨.polynomial 27,[7, 5, 28, 245, 41],⟨areaIndex (5,6,8),true,(242617/1000000)⟩⟩,
    ⟨.polynomial 58,[26, 244, 39, 247, 32],⟨areaIndex (0,8,9),true,(7679/62500)⟩⟩, ⟨.polynomial 29,[25, 5, 2],⟨areaIndex (0,3,5),true,(348671/1000000)⟩⟩,
    ⟨.polynomial 52,[26, 24, 258],⟨areaIndex (0,3,1),true,(14481/40000)⟩⟩, ⟨.polynomial 52,[243, 27, 259],⟨areaIndex (0,1,6),false,(79519/250000)⟩⟩,
    ⟨.polynomial 30,[242, 44, 229],⟨areaIndex (0,4,5),false,(337321/500000)⟩⟩, ⟨.polynomial 31,[0, 284, 9],⟨areaIndex (4,5,6),false,(225991/500000)⟩⟩,
    ⟨.polynomial 32,[244, 285, 28],⟨areaIndex (4,1,6),false,(27477/50000)⟩⟩, ⟨.polynomial 33,[22, 6, 254],⟨areaIndex (0,4,8),true,(78991/200000)⟩⟩,
    ⟨.polynomial 34,[283, 13, 253],⟨areaIndex (0,5,1),true,(331853/1000000)⟩⟩, ⟨.polynomial 35,[13, 29, 9],⟨areaIndex (0,5,8),true,(127599/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(127599/250000)⟩, ⟨areaIndex (0,5,1),true,(331853/1000000)⟩, ⟨areaIndex (0,4,8),true,(78991/200000)⟩,
    ⟨areaIndex (4,1,6),false,(27477/50000)⟩, ⟨areaIndex (4,5,6),false,(225991/500000)⟩, ⟨areaIndex (0,4,5),false,(337321/500000)⟩,
    ⟨areaIndex (0,1,6),false,(79519/250000)⟩, ⟨areaIndex (0,3,1),true,(14481/40000)⟩, ⟨areaIndex (0,3,5),true,(348671/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(7679/62500)⟩, ⟨areaIndex (5,6,8),true,(242617/1000000)⟩, ⟨areaIndex (3,5,6),true,(15739/125000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 53,[32, 30, 16],⟨areaIndex (0,1,8),true,(506221/1000000)⟩⟩, ⟨.polynomial 36,[279, 14, 267],⟨areaIndex (2,3,1),true,(344167/1000000)⟩⟩,
    ⟨.polynomial 37,[28, 275, 20],⟨areaIndex (2,4,5),true,(470969/1000000)⟩⟩, ⟨.polynomial 38,[29, 275, 15],⟨areaIndex (2,4,7),true,(185657/500000)⟩⟩,
    ⟨.polynomial 54,[26, 269, 264],⟨areaIndex (3,4,1),true,(234111/500000)⟩⟩, ⟨.polynomial 39,[240, 23, 261],⟨areaIndex (4,1,6),true,(162843/500000)⟩⟩,
    ⟨.polynomial 60,[241, 239, 23],⟨areaIndex (4,5,8),false,(641467/1000000)⟩⟩, ⟨.polynomial 60,[242, 47, 240],⟨areaIndex (5,1,8),false,(108013/200000)⟩⟩,
    ⟨.polynomial 40,[29, 265, 262],⟨areaIndex (4,5,8),true,(383539/1000000)⟩⟩, ⟨.polynomial 42,[29, 266, 261],⟨areaIndex (4,6,8),true,(81187/250000)⟩⟩,
    ⟨.polynomial 43,[29, 267, 261],⟨areaIndex (4,7,8),true,(14667/40000)⟩⟩, ⟨.polynomial 6,[309, 301, 308, 44, 261],⟨areaIndex (0,2,4),true,(44069/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(44069/250000)⟩, ⟨areaIndex (4,7,8),true,(14667/40000)⟩, ⟨areaIndex (4,6,8),true,(81187/250000)⟩,
    ⟨areaIndex (4,5,8),true,(383539/1000000)⟩, ⟨areaIndex (5,1,8),false,(108013/200000)⟩, ⟨areaIndex (4,5,8),false,(641467/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(162843/500000)⟩, ⟨areaIndex (3,4,1),true,(234111/500000)⟩, ⟨areaIndex (2,4,7),true,(185657/500000)⟩,
    ⟨areaIndex (2,4,5),true,(470969/1000000)⟩, ⟨areaIndex (2,3,1),true,(344167/1000000)⟩, ⟨areaIndex (0,1,8),true,(506221/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 61,[45, 26, 20, 301, 17],⟨areaIndex (0,3,6),true,(98349/1000000)⟩⟩, ⟨.polynomial 7,[20, 15, 42, 303, 258],⟨areaIndex (0,3,4),true,(68593/250000)⟩⟩,
    ⟨.polynomial 8,[304, 28, 303, 15, 19],⟨areaIndex (0,1,6),true,(89563/500000)⟩⟩, ⟨.polynomial 8,[20, 21, 304, 16, 305],⟨areaIndex (0,5,6),false,(132367/500000)⟩⟩,
    ⟨.polynomial 62,[305, 16, 18, 30, 21],⟨areaIndex (0,6,8),true,(29253/200000)⟩⟩, ⟨.polynomial 55,[315, 44, 24, 294, 259],⟨areaIndex (0,3,8),true,(7471/62500)⟩⟩,
    ⟨.polynomial 11,[16, 287, 295, 13, 254],⟨areaIndex (2,3,4),true,(225319/1000000)⟩⟩, ⟨.polynomial 11,[17, 288, 296, 14, 263],⟨areaIndex (3,1,8),true,(150183/500000)⟩⟩,
    ⟨.polynomial 12,[8, 14, 309, 295, 268],⟨areaIndex (2,4,6),true,(149001/1000000)⟩⟩, ⟨.polynomial 13,[7, 278, 23, 289, 259],⟨areaIndex (0,4,9),true,(37469/200000)⟩⟩,
    ⟨.polynomial 14,[3, 13, 19, 291, 262],⟨areaIndex (3,4,5),true,(66997/200000)⟩⟩, ⟨.polynomial 48,[4, 13, 2, 292, 263],⟨areaIndex (3,4,6),true,(11029/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(11029/62500)⟩, ⟨areaIndex (3,4,5),true,(66997/200000)⟩, ⟨areaIndex (0,4,9),true,(37469/200000)⟩,
    ⟨areaIndex (2,4,6),true,(149001/1000000)⟩, ⟨areaIndex (3,1,8),true,(150183/500000)⟩, ⟨areaIndex (2,3,4),true,(225319/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(7471/62500)⟩, ⟨areaIndex (0,6,8),true,(29253/200000)⟩, ⟨areaIndex (0,5,6),false,(132367/500000)⟩,
    ⟨areaIndex (0,1,6),true,(89563/500000)⟩, ⟨areaIndex (0,3,4),true,(68593/250000)⟩, ⟨areaIndex (0,3,6),true,(98349/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 15,[5, 13, 20, 293, 264],⟨areaIndex (3,4,7),true,(286381/1000000)⟩⟩, ⟨.polynomial 16,[2, 282, 293, 16, 263],⟨areaIndex (4,5,9),true,(40223/200000)⟩⟩,
    ⟨.polynomial 49,[2, 283, 294, 16, 264],⟨areaIndex (4,6,9),true,(140289/1000000)⟩⟩, ⟨.polynomial 20,[290, 37, 18, 283, 19],⟨areaIndex (4,5,6),true,(59979/250000)⟩⟩,
    ⟨.polynomial 20,[291, 38, 19, 284, 32],⟨areaIndex (5,1,8),true,(17917/62500)⟩⟩, ⟨.polynomial 57,[14, 9, 28, 295, 279],⟨areaIndex (1,6,8),true,(200093/1000000)⟩⟩,
    ⟨.polynomial 21,[320, 283, 15, 290, 33],⟨areaIndex (0,1,7),true,(147761/1000000)⟩⟩, ⟨.polynomial 23,[327, 287, 16, 304, 255],⟨areaIndex (0,5,6),true,(32643/250000)⟩⟩,
    ⟨.polynomial 23,[328, 288, 17, 305, 16],⟨areaIndex (2,1,6),true,(160937/1000000)⟩⟩, ⟨.polynomial 59,[9, 289, 299, 5, 36],⟨areaIndex (3,5,6),true,(130191/1000000)⟩⟩,
    ⟨.polynomial 27,[6, 4, 24, 290, 37],⟨areaIndex (5,6,8),true,(252229/1000000)⟩⟩, ⟨.polynomial 58,[37, 289, 35, 292, 28],⟨areaIndex (0,8,9),true,(131257/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(131257/1000000)⟩, ⟨areaIndex (5,6,8),true,(252229/1000000)⟩, ⟨areaIndex (3,5,6),true,(130191/1000000)⟩,
    ⟨areaIndex (2,1,6),true,(160937/1000000)⟩, ⟨areaIndex (0,5,6),true,(32643/250000)⟩, ⟨areaIndex (0,1,7),true,(147761/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(200093/1000000)⟩, ⟨areaIndex (5,1,8),true,(17917/62500)⟩, ⟨areaIndex (4,5,6),true,(59979/250000)⟩,
    ⟨areaIndex (4,6,9),true,(140289/1000000)⟩, ⟨areaIndex (4,5,9),true,(40223/200000)⟩, ⟨areaIndex (3,4,7),true,(286381/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 29,[23, 4, 2],⟨areaIndex (0,3,5),true,(44889/125000)⟩⟩, ⟨.polynomial 52,[24, 22, 303],⟨areaIndex (0,3,1),true,(14819/40000)⟩⟩,
    ⟨.polynomial 52,[288, 25, 304],⟨areaIndex (0,1,6),false,(156413/500000)⟩⟩, ⟨.polynomial 30,[287, 40, 274],⟨areaIndex (0,4,5),false,(26871/40000)⟩⟩,
    ⟨.polynomial 31,[0, 329, 8],⟨areaIndex (4,5,6),false,(448203/1000000)⟩⟩, ⟨.polynomial 32,[289, 330, 26],⟨areaIndex (4,1,6),false,(27317/50000)⟩⟩,
    ⟨.polynomial 33,[20, 6, 299],⟨areaIndex (0,4,8),true,(205801/500000)⟩⟩, ⟨.polynomial 34,[328, 12, 298],⟨areaIndex (0,5,1),true,(333761/1000000)⟩⟩,
    ⟨.polynomial 35,[12, 27, 9],⟨areaIndex (0,5,8),true,(264533/500000)⟩⟩, ⟨.polynomial 53,[30, 28, 15],⟨areaIndex (0,1,8),true,(131371/250000)⟩⟩,
    ⟨.polynomial 36,[324, 13, 312],⟨areaIndex (2,3,1),true,(346937/1000000)⟩⟩, ⟨.polynomial 37,[26, 320, 19],⟨areaIndex (2,4,5),true,(481917/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(481917/1000000)⟩, ⟨areaIndex (2,3,1),true,(346937/1000000)⟩, ⟨areaIndex (0,1,8),true,(131371/250000)⟩,
    ⟨areaIndex (0,5,8),true,(264533/500000)⟩, ⟨areaIndex (0,5,1),true,(333761/1000000)⟩, ⟨areaIndex (0,4,8),true,(205801/500000)⟩,
    ⟨areaIndex (4,1,6),false,(27317/50000)⟩, ⟨areaIndex (4,5,6),false,(448203/1000000)⟩, ⟨areaIndex (0,4,5),false,(26871/40000)⟩,
    ⟨areaIndex (0,1,6),false,(156413/500000)⟩, ⟨areaIndex (0,3,1),true,(14819/40000)⟩, ⟨areaIndex (0,3,5),true,(44889/125000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 54,[23, 313, 308],⟨areaIndex (3,4,1),true,(472381/1000000)⟩⟩, ⟨.polynomial 39,[284, 21, 305],⟨areaIndex (4,1,6),true,(333753/1000000)⟩⟩,
    ⟨.polynomial 60,[285, 283, 21],⟨areaIndex (4,5,8),false,(631861/1000000)⟩⟩, ⟨.polynomial 60,[286, 42, 284],⟨areaIndex (5,1,8),false,(267497/500000)⟩⟩,
    ⟨.polynomial 40,[26, 309, 306],⟨areaIndex (4,5,8),true,(77423/200000)⟩⟩, ⟨.polynomial 42,[26, 310, 305],⟨areaIndex (4,6,8),true,(326289/1000000)⟩⟩,
    ⟨.polynomial 6,[352, 344, 351, 40, 304],⟨areaIndex (0,2,4),true,(1429/8000)⟩⟩, ⟨.polynomial 61,[41, 23, 18, 344, 15],⟨areaIndex (0,3,6),true,(25761/250000)⟩⟩,
    ⟨.polynomial 7,[18, 13, 38, 346, 301],⟨areaIndex (0,3,4),true,(287667/1000000)⟩⟩, ⟨.polynomial 8,[347, 25, 346, 13, 17],⟨areaIndex (0,1,6),true,(181097/1000000)⟩⟩,
    ⟨.polynomial 8,[18, 19, 347, 14, 348],⟨areaIndex (0,5,6),false,(258083/1000000)⟩⟩, ⟨.polynomial 62,[348, 14, 16, 27, 19],⟨areaIndex (0,6,8),true,(76623/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(76623/500000)⟩, ⟨areaIndex (0,5,6),false,(258083/1000000)⟩, ⟨areaIndex (0,1,6),true,(181097/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(287667/1000000)⟩, ⟨areaIndex (0,3,6),true,(25761/250000)⟩, ⟨areaIndex (0,2,4),true,(1429/8000)⟩,
    ⟨areaIndex (4,6,8),true,(326289/1000000)⟩, ⟨areaIndex (4,5,8),true,(77423/200000)⟩, ⟨areaIndex (5,1,8),false,(267497/500000)⟩,
    ⟨areaIndex (4,5,8),false,(631861/1000000)⟩, ⟨areaIndex (4,1,6),true,(333753/1000000)⟩, ⟨areaIndex (3,4,1),true,(472381/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 55,[358, 40, 22, 337, 302],⟨areaIndex (0,3,8),true,(6089/50000)⟩⟩, ⟨.polynomial 11,[14, 330, 338, 12, 297],⟨areaIndex (2,3,4),true,(28399/125000)⟩⟩,
    ⟨.polynomial 11,[15, 331, 339, 13, 306],⟨areaIndex (3,1,8),true,(151431/500000)⟩⟩, ⟨.polynomial 12,[8, 13, 352, 338, 311],⟨areaIndex (2,4,6),true,(9481/62500)⟩⟩,
    ⟨.polynomial 13,[7, 321, 21, 332, 302],⟨areaIndex (0,4,9),true,(97863/500000)⟩⟩, ⟨.polynomial 14,[3, 12, 17, 334, 305],⟨areaIndex (3,4,5),true,(85509/250000)⟩⟩,
    ⟨.polynomial 48,[4, 12, 2, 335, 306],⟨areaIndex (3,4,6),true,(89547/500000)⟩⟩, ⟨.polynomial 16,[1, 324, 335, 14, 305],⟨areaIndex (4,5,9),true,(20409/100000)⟩⟩,
    ⟨.polynomial 49,[1, 325, 336, 14, 306],⟨areaIndex (4,6,9),true,(141457/1000000)⟩⟩, ⟨.polynomial 20,[332, 34, 16, 325, 17],⟨areaIndex (4,5,6),true,(122863/500000)⟩⟩,
    ⟨.polynomial 20,[333, 35, 17, 326, 29],⟨areaIndex (5,1,8),true,(293309/1000000)⟩⟩, ⟨.polynomial 57,[13, 8, 25, 337, 321],⟨areaIndex (1,6,8),true,(205717/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(205717/1000000)⟩, ⟨areaIndex (5,1,8),true,(293309/1000000)⟩, ⟨areaIndex (4,5,6),true,(122863/500000)⟩,
    ⟨areaIndex (4,6,9),true,(141457/1000000)⟩, ⟨areaIndex (4,5,9),true,(20409/100000)⟩, ⟨areaIndex (3,4,6),true,(89547/500000)⟩,
    ⟨areaIndex (3,4,5),true,(85509/250000)⟩, ⟨areaIndex (0,4,9),true,(97863/500000)⟩, ⟨areaIndex (2,4,6),true,(9481/62500)⟩,
    ⟨areaIndex (3,1,8),true,(151431/500000)⟩, ⟨areaIndex (2,3,4),true,(28399/125000)⟩, ⟨areaIndex (0,3,8),true,(6089/50000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 21,[362, 325, 14, 332, 30],⟨areaIndex (0,1,7),true,(74481/500000)⟩⟩, ⟨.polynomial 23,[369, 329, 15, 346, 297],⟨areaIndex (0,5,6),true,(131133/1000000)⟩⟩,
    ⟨.polynomial 23,[370, 330, 16, 347, 15],⟨areaIndex (2,1,6),true,(33159/200000)⟩⟩, ⟨.polynomial 59,[8, 331, 341, 5, 33],⟨areaIndex (3,5,6),true,(66643/500000)⟩⟩,
    ⟨.polynomial 27,[6, 4, 22, 332, 34],⟨areaIndex (5,6,8),true,(259151/1000000)⟩⟩, ⟨.polynomial 58,[34, 331, 32, 334, 26],⟨areaIndex (0,8,9),true,(138451/1000000)⟩⟩,
    ⟨.polynomial 63,[21, 328, 368],⟨areaIndex (3,4,1),true,(119373/250000)⟩⟩, ⟨.polynomial 29,[23, 5, 3],⟨areaIndex (0,3,5),true,(367463/1000000)⟩⟩,
    ⟨.polynomial 52,[24, 22, 346],⟨areaIndex (0,3,1),true,(377141/1000000)⟩⟩, ⟨.polynomial 52,[331, 25, 347],⟨areaIndex (0,1,6),false,(308131/1000000)⟩⟩,
    ⟨.polynomial 30,[330, 38, 317],⟨areaIndex (0,4,5),false,(669867/1000000)⟩⟩, ⟨.polynomial 31,[0, 372, 9],⟨areaIndex (4,5,6),false,(222867/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(222867/500000)⟩, ⟨areaIndex (0,4,5),false,(669867/1000000)⟩, ⟨areaIndex (0,1,6),false,(308131/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(377141/1000000)⟩, ⟨areaIndex (0,3,5),true,(367463/1000000)⟩, ⟨areaIndex (3,4,1),true,(119373/250000)⟩,
    ⟨areaIndex (0,8,9),true,(138451/1000000)⟩, ⟨areaIndex (5,6,8),true,(259151/1000000)⟩, ⟨areaIndex (3,5,6),true,(66643/500000)⟩,
    ⟨areaIndex (2,1,6),true,(33159/200000)⟩, ⟨areaIndex (0,5,6),true,(131133/1000000)⟩, ⟨areaIndex (0,1,7),true,(74481/500000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 32,[332, 373, 26],⟨areaIndex (4,1,6),false,(544369/1000000)⟩⟩, ⟨.polynomial 33,[20, 7, 342],⟨areaIndex (0,4,8),true,(427177/1000000)⟩⟩,
    ⟨.polynomial 34,[371, 13, 341],⟨areaIndex (0,5,1),true,(167481/500000)⟩⟩, ⟨.polynomial 35,[13, 27, 10],⟨areaIndex (0,5,8),true,(54353/100000)⟩⟩,
    ⟨.polynomial 53,[30, 28, 16],⟨areaIndex (0,1,8),true,(27003/50000)⟩⟩, ⟨.polynomial 36,[367, 14, 355],⟨areaIndex (2,3,1),true,(70359/200000)⟩⟩,
    ⟨.polynomial 37,[26, 363, 20],⟨areaIndex (2,4,5),true,(245211/500000)⟩⟩, ⟨.polynomial 39,[326, 21, 347],⟨areaIndex (4,1,6),true,(339563/1000000)⟩⟩,
    ⟨.polynomial 60,[327, 325, 21],⟨areaIndex (4,5,8),false,(78153/125000)⟩⟩, ⟨.polynomial 60,[328, 40, 326],⟨areaIndex (5,1,8),false,(265709/500000)⟩⟩,
    ⟨.polynomial 40,[26, 351, 348],⟨areaIndex (4,5,8),true,(39009/100000)⟩⟩, ⟨.polynomial 42,[26, 352, 347],⟨areaIndex (4,6,8),true,(327457/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(327457/1000000)⟩, ⟨areaIndex (4,5,8),true,(39009/100000)⟩, ⟨areaIndex (5,1,8),false,(265709/500000)⟩,
    ⟨areaIndex (4,5,8),false,(78153/125000)⟩, ⟨areaIndex (4,1,6),true,(339563/1000000)⟩, ⟨areaIndex (2,4,5),true,(245211/500000)⟩,
    ⟨areaIndex (2,3,1),true,(70359/200000)⟩, ⟨areaIndex (0,1,8),true,(27003/50000)⟩, ⟨areaIndex (0,5,8),true,(54353/100000)⟩,
    ⟨areaIndex (0,5,1),true,(167481/500000)⟩, ⟨areaIndex (0,4,8),true,(427177/1000000)⟩, ⟨areaIndex (4,1,6),false,(544369/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 6,[394, 386, 393, 39, 346],⟨areaIndex (0,2,4),true,(90539/500000)⟩⟩, ⟨.polynomial 61,[40, 23, 17, 386, 14],⟨areaIndex (0,3,6),true,(107329/1000000)⟩⟩,
    ⟨.polynomial 7,[17, 12, 37, 388, 343],⟨areaIndex (0,3,4),true,(300099/1000000)⟩⟩, ⟨.polynomial 8,[389, 25, 388, 12, 16],⟨areaIndex (0,1,6),true,(182361/1000000)⟩⟩,
    ⟨.polynomial 8,[17, 18, 389, 13, 390],⟨areaIndex (0,5,6),false,(25253/100000)⟩⟩, ⟨.polynomial 62,[390, 13, 15, 27, 18],⟨areaIndex (0,6,8),true,(39771/250000)⟩⟩,
    ⟨.polynomial 55,[400, 39, 21, 379, 344],⟨areaIndex (0,3,8),true,(123443/1000000)⟩⟩, ⟨.polynomial 11,[13, 372, 380, 24, 339],⟨areaIndex (2,3,4),true,(230147/1000000)⟩⟩,
    ⟨.polynomial 11,[14, 373, 381, 25, 348],⟨areaIndex (3,1,8),true,(153401/500000)⟩⟩, ⟨.polynomial 12,[8, 13, 394, 380, 353],⟨areaIndex (2,4,6),true,(76991/500000)⟩⟩,
    ⟨.polynomial 13,[7, 363, 20, 374, 344],⟨areaIndex (0,4,9),true,(40713/200000)⟩⟩, ⟨.polynomial 14,[3, 12, 16, 376, 347],⟨areaIndex (3,4,5),true,(174249/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(174249/500000)⟩, ⟨areaIndex (0,4,9),true,(40713/200000)⟩, ⟨areaIndex (2,4,6),true,(76991/500000)⟩,
    ⟨areaIndex (3,1,8),true,(153401/500000)⟩, ⟨areaIndex (2,3,4),true,(230147/1000000)⟩, ⟨areaIndex (0,3,8),true,(123443/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(39771/250000)⟩, ⟨areaIndex (0,5,6),false,(25253/100000)⟩, ⟨areaIndex (0,1,6),true,(182361/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(300099/1000000)⟩, ⟨areaIndex (0,3,6),true,(107329/1000000)⟩, ⟨areaIndex (0,2,4),true,(90539/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 48,[4, 12, 2, 377, 348],⟨areaIndex (3,4,6),true,(181971/1000000)⟩⟩, ⟨.polynomial 16,[1, 366, 377, 14, 347],⟨areaIndex (4,5,9),true,(206731/1000000)⟩⟩,
    ⟨.polynomial 49,[1, 367, 378, 14, 348],⟨areaIndex (4,6,9),true,(142589/1000000)⟩⟩, ⟨.polynomial 20,[374, 34, 16, 367, 17],⟨areaIndex (4,5,6),true,(250153/1000000)⟩⟩,
    ⟨.polynomial 20,[375, 35, 17, 368, 28],⟨areaIndex (5,1,8),true,(932/3125)⟩⟩, ⟨.polynomial 57,[13, 8, 24, 379, 363],⟨areaIndex (1,6,8),true,(21059/100000)⟩⟩,
    ⟨.polynomial 21,[404, 367, 14, 374, 29],⟨areaIndex (0,1,7),true,(149717/1000000)⟩⟩, ⟨.polynomial 23,[411, 371, 15, 388, 339],⟨areaIndex (0,5,6),true,(65747/500000)⟩⟩,
    ⟨.polynomial 23,[412, 372, 16, 389, 15],⟨areaIndex (2,1,6),true,(84953/500000)⟩⟩, ⟨.polynomial 24,[19, 373, 1, 383, 35],⟨areaIndex (3,5,6),true,(136869/1000000)⟩⟩,
    ⟨.polynomial 27,[6, 4, 22, 374, 33],⟨areaIndex (5,6,8),true,(1323/5000)⟩⟩, ⟨.polynomial 58,[33, 373, 31, 376, 26],⟨areaIndex (0,8,9),true,(144389/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(144389/1000000)⟩, ⟨areaIndex (5,6,8),true,(1323/5000)⟩, ⟨areaIndex (3,5,6),true,(136869/1000000)⟩,
    ⟨areaIndex (2,1,6),true,(84953/500000)⟩, ⟨areaIndex (0,5,6),true,(65747/500000)⟩, ⟨areaIndex (0,1,7),true,(149717/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(21059/100000)⟩, ⟨areaIndex (5,1,8),true,(932/3125)⟩, ⟨areaIndex (4,5,6),true,(250153/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(142589/1000000)⟩, ⟨areaIndex (4,5,9),true,(206731/1000000)⟩, ⟨areaIndex (3,4,6),true,(181971/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 63,[21, 370, 410],⟨areaIndex (3,4,1),true,(122481/250000)⟩⟩, ⟨.polynomial 29,[23, 5, 3],⟨areaIndex (0,3,5),true,(93923/250000)⟩⟩,
    ⟨.polynomial 52,[24, 22, 388],⟨areaIndex (0,3,1),true,(38269/100000)⟩⟩, ⟨.polynomial 52,[373, 25, 389],⟨areaIndex (0,1,6),false,(151923/500000)⟩⟩,
    ⟨.polynomial 30,[372, 37, 359],⟨areaIndex (0,4,5),false,(334333/500000)⟩⟩, ⟨.polynomial 31,[0, 414, 9],⟨areaIndex (4,5,6),false,(111043/250000)⟩⟩,
    ⟨.polynomial 32,[374, 415, 26],⟨areaIndex (4,1,6),false,(108621/200000)⟩⟩, ⟨.polynomial 33,[20, 7, 384],⟨areaIndex (0,4,8),true,(220477/500000)⟩⟩,
    ⟨.polynomial 34,[413, 13, 383],⟨areaIndex (0,5,1),true,(335717/1000000)⟩⟩, ⟨.polynomial 35,[13, 27, 10],⟨areaIndex (0,5,8),true,(277589/500000)⟩⟩,
    ⟨.polynomial 53,[30, 28, 16],⟨areaIndex (0,1,8),true,(110407/200000)⟩⟩, ⟨.polynomial 36,[409, 14, 397],⟨areaIndex (2,3,1),true,(177953/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(177953/500000)⟩, ⟨areaIndex (0,1,8),true,(110407/200000)⟩, ⟨areaIndex (0,5,8),true,(277589/500000)⟩,
    ⟨areaIndex (0,5,1),true,(335717/1000000)⟩, ⟨areaIndex (0,4,8),true,(220477/500000)⟩, ⟨areaIndex (4,1,6),false,(108621/200000)⟩,
    ⟨areaIndex (4,5,6),false,(111043/250000)⟩, ⟨areaIndex (0,4,5),false,(334333/500000)⟩, ⟨areaIndex (0,1,6),false,(151923/500000)⟩,
    ⟨areaIndex (0,3,1),true,(38269/100000)⟩, ⟨areaIndex (0,3,5),true,(93923/250000)⟩, ⟨areaIndex (3,4,1),true,(122481/250000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 37,[26, 405, 20],⟨areaIndex (2,4,5),true,(99427/200000)⟩⟩, ⟨.polynomial 39,[368, 21, 389],⟨areaIndex (4,1,6),true,(34399/100000)⟩⟩,
    ⟨.polynomial 60,[369, 367, 21],⟨areaIndex (4,5,8),false,(620293/1000000)⟩⟩, ⟨.polynomial 60,[370, 40, 368],⟨areaIndex (5,1,8),false,(528443/1000000)⟩⟩,
    ⟨.polynomial 40,[26, 393, 390],⟨areaIndex (4,5,8),true,(392731/1000000)⟩⟩, ⟨.polynomial 42,[26, 394, 389],⟨areaIndex (4,6,8),true,(328589/1000000)⟩⟩,
    ⟨.polynomial 61,[39, 22, 16, 427, 13],⟨areaIndex (0,3,6),true,(111267/1000000)⟩⟩, ⟨.polynomial 7,[16, 11, 36, 429, 384],⟨areaIndex (0,3,4),true,(310847/1000000)⟩⟩,
    ⟨.polynomial 8,[430, 24, 429, 11, 15],⟨areaIndex (0,1,6),true,(2862/15625)⟩⟩, ⟨.polynomial 8,[16, 17, 430, 12, 431],⟨areaIndex (0,5,6),false,(247767/1000000)⟩⟩,
    ⟨.polynomial 62,[431, 12, 14, 26, 17],⟨areaIndex (0,6,8),true,(163929/1000000)⟩⟩, ⟨.polynomial 64,[441, 409, 4, 11, 393],⟨areaIndex (2,3,6),true,(957/10000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(957/10000)⟩, ⟨areaIndex (0,6,8),true,(163929/1000000)⟩, ⟨areaIndex (0,5,6),false,(247767/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(2862/15625)⟩, ⟨areaIndex (0,3,4),true,(310847/1000000)⟩, ⟨areaIndex (0,3,6),true,(111267/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(328589/1000000)⟩, ⟨areaIndex (4,5,8),true,(392731/1000000)⟩, ⟨areaIndex (5,1,8),false,(528443/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(620293/1000000)⟩, ⟨areaIndex (4,1,6),true,(34399/100000)⟩, ⟨areaIndex (2,4,5),true,(99427/200000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 55,[442, 39, 21, 421, 386],⟨areaIndex (0,3,8),true,(62583/500000)⟩⟩, ⟨.polynomial 11,[13, 414, 422, 24, 381],⟨areaIndex (2,3,4),true,(46773/200000)⟩⟩,
    ⟨.polynomial 11,[14, 415, 423, 25, 390],⟨areaIndex (3,1,8),true,(155879/500000)⟩⟩, ⟨.polynomial 65,[7, 13, 436, 26, 395],⟨areaIndex (3,4,6),true,(186313/1000000)⟩⟩,
    ⟨.polynomial 13,[8, 405, 20, 416, 386],⟨areaIndex (0,4,9),true,(210429/1000000)⟩⟩, ⟨.polynomial 14,[3, 12, 16, 418, 389],⟨areaIndex (3,4,5),true,(354559/1000000)⟩⟩,
    ⟨.polynomial 16,[0, 407, 418, 13, 388],⟨areaIndex (4,5,9),true,(209167/1000000)⟩⟩, ⟨.polynomial 49,[3, 408, 419, 13, 389],⟨areaIndex (4,6,9),true,(144121/1000000)⟩⟩,
    ⟨.polynomial 20,[415, 33, 15, 408, 16],⟨areaIndex (4,5,6),true,(50783/200000)⟩⟩, ⟨.polynomial 20,[416, 34, 16, 409, 27],⟨areaIndex (5,1,8),true,(302089/1000000)⟩⟩,
    ⟨.polynomial 57,[13, 7, 23, 420, 404],⟨areaIndex (1,6,8),true,(21509/100000)⟩⟩, ⟨.polynomial 21,[445, 408, 14, 415, 28],⟨areaIndex (0,1,7),true,(37551/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(37551/250000)⟩, ⟨areaIndex (1,6,8),true,(21509/100000)⟩, ⟨areaIndex (5,1,8),true,(302089/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(50783/200000)⟩, ⟨areaIndex (4,6,9),true,(144121/1000000)⟩, ⟨areaIndex (4,5,9),true,(209167/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(354559/1000000)⟩, ⟨areaIndex (0,4,9),true,(210429/1000000)⟩, ⟨areaIndex (3,4,6),true,(186313/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(155879/500000)⟩, ⟨areaIndex (2,3,4),true,(46773/200000)⟩, ⟨areaIndex (0,3,8),true,(62583/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 23,[452, 412, 15, 429, 380],⟨areaIndex (0,5,6),true,(32931/250000)⟩⟩, ⟨.polynomial 23,[453, 413, 16, 430, 15],⟨areaIndex (2,1,6),true,(6939/40000)⟩⟩,
    ⟨.polynomial 24,[19, 414, 1, 424, 34],⟨areaIndex (3,5,6),true,(71243/500000)⟩⟩, ⟨.polynomial 27,[6, 4, 21, 415, 32],⟨areaIndex (5,6,8),true,(3367/12500)⟩⟩,
    ⟨.polynomial 58,[32, 414, 30, 417, 25],⟨areaIndex (0,8,9),true,(149349/1000000)⟩⟩, ⟨.polynomial 63,[21, 411, 451],⟨areaIndex (3,4,1),true,(7823/15625)⟩⟩,
    ⟨.polynomial 29,[23, 5, 3],⟨areaIndex (0,3,5),true,(385477/1000000)⟩⟩, ⟨.polynomial 52,[24, 22, 429],⟨areaIndex (0,3,1),true,(77487/200000)⟩⟩,
    ⟨.polynomial 52,[414, 25, 430],⟨areaIndex (0,1,6),false,(74977/250000)⟩⟩, ⟨.polynomial 30,[413, 36, 400],⟨areaIndex (0,4,5),false,(667911/1000000)⟩⟩,
    ⟨.polynomial 31,[455, 9, 13],⟨areaIndex (0,4,5),true,(478639/1000000)⟩⟩, ⟨.polynomial 31,[1, 456, 10],⟨areaIndex (4,5,6),false,(443187/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(443187/1000000)⟩, ⟨areaIndex (0,4,5),true,(478639/1000000)⟩, ⟨areaIndex (0,4,5),false,(667911/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(74977/250000)⟩, ⟨areaIndex (0,3,1),true,(77487/200000)⟩, ⟨areaIndex (0,3,5),true,(385477/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(7823/15625)⟩, ⟨areaIndex (0,8,9),true,(149349/1000000)⟩, ⟨areaIndex (5,6,8),true,(3367/12500)⟩,
    ⟨areaIndex (3,5,6),true,(71243/500000)⟩, ⟨areaIndex (2,1,6),true,(6939/40000)⟩, ⟨areaIndex (0,5,6),true,(32931/250000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 32,[416, 457, 27],⟨areaIndex (4,1,6),false,(271149/500000)⟩⟩, ⟨.polynomial 33,[20, 8, 426],⟨areaIndex (0,4,8),true,(226389/500000)⟩⟩,
    ⟨.polynomial 34,[455, 14, 425],⟨areaIndex (0,5,1),true,(84051/250000)⟩⟩, ⟨.polynomial 35,[14, 28, 11],⟨areaIndex (0,5,8),true,(565013/1000000)⟩⟩,
    ⟨.polynomial 53,[31, 29, 17],⟨areaIndex (0,1,8),true,(562187/1000000)⟩⟩, ⟨.polynomial 36,[29, 15, 439],⟨areaIndex (2,3,1),true,(14487/40000)⟩⟩,
    ⟨.polynomial 36,[416, 30, 440],⟨areaIndex (2,1,6),false,(809/2500)⟩⟩, ⟨.polynomial 39,[410, 22, 431],⟨areaIndex (4,1,6),true,(43469/125000)⟩⟩,
    ⟨.polynomial 60,[411, 39, 22],⟨areaIndex (4,1,8),true,(509657/1000000)⟩⟩, ⟨.polynomial 60,[412, 410, 23],⟨areaIndex (4,5,8),false,(154111/250000)⟩⟩,
    ⟨.polynomial 60,[413, 41, 411],⟨areaIndex (5,1,8),false,(262901/500000)⟩⟩, ⟨.polynomial 40,[28, 436, 433],⟨areaIndex (4,5,8),true,(395167/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(395167/1000000)⟩, ⟨areaIndex (5,1,8),false,(262901/500000)⟩, ⟨areaIndex (4,5,8),false,(154111/250000)⟩,
    ⟨areaIndex (4,1,8),true,(509657/1000000)⟩, ⟨areaIndex (4,1,6),true,(43469/125000)⟩, ⟨areaIndex (2,1,6),false,(809/2500)⟩,
    ⟨areaIndex (2,3,1),true,(14487/40000)⟩, ⟨areaIndex (0,1,8),true,(562187/1000000)⟩, ⟨areaIndex (0,5,8),true,(565013/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(84051/250000)⟩, ⟨areaIndex (0,4,8),true,(226389/500000)⟩, ⟨areaIndex (4,1,6),false,(271149/500000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 42,[28, 437, 432],⟨areaIndex (4,6,8),true,(330121/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[18, 14, 9, 412, 411, 410, 409],⟨areaIndex (0,5,9),true,(459849/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[37, 429, 413, 412, 411, 410],⟨areaIndex (0,8,9),false,(295621/1000000)⟩⟩, ⟨.polynomial 61,[43, 26, 20, 472, 17],⟨areaIndex (0,3,6),true,(57489/500000)⟩⟩,
    ⟨.polynomial 7,[20, 14, 39, 474, 429],⟨areaIndex (0,3,4),true,(160231/500000)⟩⟩, ⟨.polynomial 8,[475, 28, 474, 14, 19],⟨areaIndex (0,1,6),true,(91841/500000)⟩⟩,
    ⟨.polynomial 8,[20, 21, 475, 15, 476],⟨areaIndex (0,5,6),false,(243581/1000000)⟩⟩, ⟨.polynomial 62,[476, 15, 17, 30, 21],⟨areaIndex (0,6,8),true,(5249/31250)⟩⟩,
    ⟨.polynomial 64,[486, 454, 4, 14, 438],⟨areaIndex (2,3,6),true,(99749/1000000)⟩⟩, ⟨.polynomial 55,[487, 42, 25, 466, 431],⟨areaIndex (0,3,8),true,(126927/1000000)⟩⟩,
    ⟨.polynomial 11,[16, 459, 467, 28, 434],⟨areaIndex (3,1,8),true,(158837/500000)⟩⟩, ⟨.polynomial 65,[6, 15, 480, 29, 439],⟨areaIndex (3,4,6),true,(24131/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(24131/125000)⟩, ⟨areaIndex (3,1,8),true,(158837/500000)⟩, ⟨areaIndex (0,3,8),true,(126927/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(99749/1000000)⟩, ⟨areaIndex (0,6,8),true,(5249/31250)⟩, ⟨areaIndex (0,5,6),false,(243581/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(91841/500000)⟩, ⟨areaIndex (0,3,4),true,(160231/500000)⟩, ⟨areaIndex (0,3,6),true,(57489/500000)⟩,
    ⟨areaIndex (0,8,9),false,(295621/1000000)⟩, ⟨areaIndex (0,5,9),true,(459849/1000000)⟩, ⟨areaIndex (4,6,8),true,(330121/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 13,[7, 449, 22, 460, 430],⟨areaIndex (0,4,9),true,(21643/100000)⟩⟩, ⟨.polynomial 49,[1, 450, 461, 12, 431],⟨areaIndex (4,6,9),true,(29287/200000)⟩⟩,
    ⟨.polynomial 20,[457, 34, 14, 450, 15],⟨areaIndex (4,5,6),true,(10293/40000)⟩⟩, ⟨.polynomial 20,[458, 35, 15, 451, 27],⟨areaIndex (5,1,8),true,(305293/1000000)⟩⟩,
    ⟨.polynomial 66,[32, 19, 486, 5, 441],⟨areaIndex (3,4,1),true,(510619/1000000)⟩⟩, ⟨.polynomial 57,[11, 6, 24, 463, 447],⟨areaIndex (1,6,8),true,(54859/250000)⟩⟩,
    ⟨.polynomial 21,[488, 451, 12, 458, 29],⟨areaIndex (0,1,7),true,(30103/200000)⟩⟩, ⟨.polynomial 23,[495, 455, 13, 472, 24],⟨areaIndex (0,5,6),true,(132971/1000000)⟩⟩,
    ⟨.polynomial 23,[496, 456, 14, 473, 13],⟨areaIndex (2,1,6),true,(176653/1000000)⟩⟩, ⟨.polynomial 24,[17, 457, 1, 467, 36],⟨areaIndex (3,5,6),true,(29639/200000)⟩⟩,
    ⟨.polynomial 27,[7, 4, 21, 458, 33],⟨areaIndex (5,6,8),true,(273963/1000000)⟩⟩, ⟨.polynomial 58,[33, 457, 31, 460, 25],⟨areaIndex (0,8,9),true,(153549/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(153549/1000000)⟩, ⟨areaIndex (5,6,8),true,(273963/1000000)⟩, ⟨areaIndex (3,5,6),true,(29639/200000)⟩,
    ⟨areaIndex (2,1,6),true,(176653/1000000)⟩, ⟨areaIndex (0,5,6),true,(132971/1000000)⟩, ⟨areaIndex (0,1,7),true,(30103/200000)⟩,
    ⟨areaIndex (1,6,8),true,(54859/250000)⟩, ⟨areaIndex (3,4,1),true,(510619/1000000)⟩, ⟨areaIndex (5,1,8),true,(305293/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(10293/40000)⟩, ⟨areaIndex (4,6,9),true,(29287/200000)⟩, ⟨areaIndex (0,4,9),true,(21643/100000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 51,[11, 458, 22, 461, 21],⟨areaIndex (4,5,9),true,(212751/1000000)⟩⟩, ⟨.polynomial 29,[21, 5, 3],⟨areaIndex (0,3,5),true,(24759/62500)⟩⟩,
    ⟨.polynomial 52,[22, 20, 472],⟨areaIndex (0,3,1),true,(19583/50000)⟩⟩, ⟨.polynomial 52,[457, 23, 473],⟨areaIndex (0,1,6),false,(296197/1000000)⟩⟩,
    ⟨.polynomial 30,[456, 37, 443],⟨areaIndex (0,4,5),false,(20857/31250)⟩⟩, ⟨.polynomial 31,[498, 9, 14],⟨areaIndex (0,4,5),true,(15103/31250)⟩⟩,
    ⟨.polynomial 31,[1, 499, 10],⟨areaIndex (4,5,6),false,(441453/1000000)⟩⟩, ⟨.polynomial 32,[459, 500, 25],⟨areaIndex (4,1,6),false,(67723/125000)⟩⟩,
    ⟨.polynomial 33,[19, 8, 469],⟨areaIndex (0,4,8),true,(462979/1000000)⟩⟩, ⟨.polynomial 34,[498, 14, 468],⟨areaIndex (0,5,1),true,(67303/200000)⟩⟩,
    ⟨.polynomial 35,[14, 26, 11],⟨areaIndex (0,5,8),true,(287451/500000)⟩⟩, ⟨.polynomial 53,[29, 27, 17],⟨areaIndex (0,1,8),true,(285543/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(285543/500000)⟩, ⟨areaIndex (0,5,8),true,(287451/500000)⟩, ⟨areaIndex (0,5,1),true,(67303/200000)⟩,
    ⟨areaIndex (0,4,8),true,(462979/1000000)⟩, ⟨areaIndex (4,1,6),false,(67723/125000)⟩, ⟨areaIndex (4,5,6),false,(441453/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(15103/31250)⟩, ⟨areaIndex (0,4,5),false,(20857/31250)⟩, ⟨areaIndex (0,1,6),false,(296197/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(19583/50000)⟩, ⟨areaIndex (0,3,5),true,(24759/62500)⟩, ⟨areaIndex (4,5,9),true,(212751/1000000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 36,[27, 15, 482],⟨areaIndex (2,3,1),true,(184701/500000)⟩⟩, ⟨.polynomial 36,[459, 28, 483],⟨areaIndex (2,1,6),false,(319551/1000000)⟩⟩,
    ⟨.polynomial 39,[453, 23, 474],⟨areaIndex (4,1,6),true,(175581/500000)⟩⟩, ⟨.polynomial 60,[454, 39, 23],⟨areaIndex (4,1,8),true,(515297/1000000)⟩⟩,
    ⟨.polynomial 60,[455, 453, 24],⟨areaIndex (4,5,8),false,(15331/25000)⟩⟩, ⟨.polynomial 60,[456, 41, 454],⟨areaIndex (5,1,8),false,(261683/500000)⟩⟩,
    ⟨.polynomial 40,[17, 479, 476],⟨areaIndex (4,5,8),true,(398751/1000000)⟩⟩, ⟨.polynomial 42,[29, 480, 475],⟨areaIndex (4,6,8),true,(66487/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[18, 14, 9, 455, 454, 453, 452],⟨areaIndex (0,5,9),true,(58583/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[35, 472, 456, 455, 454, 453],⟨areaIndex (0,8,9),false,(295141/1000000)⟩⟩,
    ⟨.polynomial 61,[41, 26, 20, 515, 17],⟨areaIndex (0,3,6),true,(23809/200000)⟩⟩, ⟨.polynomial 7,[20, 14, 37, 517, 472],⟨areaIndex (0,3,4),true,(164587/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(164587/500000)⟩, ⟨areaIndex (0,3,6),true,(23809/200000)⟩, ⟨areaIndex (0,8,9),false,(295141/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(58583/125000)⟩, ⟨areaIndex (4,6,8),true,(66487/200000)⟩, ⟨areaIndex (4,5,8),true,(398751/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(261683/500000)⟩, ⟨areaIndex (4,5,8),false,(15331/25000)⟩, ⟨areaIndex (4,1,8),true,(515297/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(175581/500000)⟩, ⟨areaIndex (2,1,6),false,(319551/1000000)⟩, ⟨areaIndex (2,3,1),true,(184701/500000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 8,[518, 28, 517, 14, 19],⟨areaIndex (0,1,6),true,(46289/250000)⟩⟩, ⟨.polynomial 8,[20, 21, 518, 15, 519],⟨areaIndex (0,5,6),false,(2997/12500)⟩⟩,
    ⟨.polynomial 62,[519, 15, 17, 30, 21],⟨areaIndex (0,6,8),true,(172347/1000000)⟩⟩, ⟨.polynomial 64,[529, 497, 4, 14, 481],⟨areaIndex (2,3,6),true,(104377/1000000)⟩⟩,
    ⟨.polynomial 55,[530, 41, 25, 509, 474],⟨areaIndex (0,3,8),true,(2012/15625)⟩⟩, ⟨.polynomial 11,[16, 502, 510, 36, 477],⟨areaIndex (3,1,8),true,(81001/250000)⟩⟩,
    ⟨.polynomial 65,[6, 15, 523, 37, 482],⟨areaIndex (3,4,6),true,(49813/250000)⟩⟩, ⟨.polynomial 13,[7, 492, 22, 503, 473],⟨areaIndex (0,4,9),true,(55431/250000)⟩⟩,
    ⟨.polynomial 49,[1, 493, 504, 12, 474],⟨areaIndex (4,6,9),true,(148819/1000000)⟩⟩, ⟨.polynomial 20,[500, 34, 14, 493, 15],⟨areaIndex (4,5,6),true,(261251/1000000)⟩⟩,
    ⟨.polynomial 20,[501, 35, 15, 494, 27],⟨areaIndex (5,1,8),true,(309727/1000000)⟩⟩, ⟨.polynomial 66,[32, 19, 529, 5, 484],⟨areaIndex (3,4,1),true,(130329/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(130329/250000)⟩, ⟨areaIndex (5,1,8),true,(309727/1000000)⟩, ⟨areaIndex (4,5,6),true,(261251/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(148819/1000000)⟩, ⟨areaIndex (0,4,9),true,(55431/250000)⟩, ⟨areaIndex (3,4,6),true,(49813/250000)⟩,
    ⟨areaIndex (3,1,8),true,(81001/250000)⟩, ⟨areaIndex (0,3,8),true,(2012/15625)⟩, ⟨areaIndex (2,3,6),true,(104377/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(172347/1000000)⟩, ⟨areaIndex (0,5,6),false,(2997/12500)⟩, ⟨areaIndex (0,1,6),true,(46289/250000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 57,[11, 6, 24, 506, 490],⟨areaIndex (1,6,8),true,(224331/1000000)⟩⟩, ⟨.polynomial 21,[531, 494, 12, 501, 29],⟨areaIndex (0,1,7),true,(150911/1000000)⟩⟩,
    ⟨.polynomial 23,[538, 498, 13, 515, 24],⟨areaIndex (0,5,6),true,(33771/250000)⟩⟩, ⟨.polynomial 23,[539, 499, 14, 516, 13],⟨areaIndex (2,1,6),true,(4501/25000)⟩⟩,
    ⟨.polynomial 24,[17, 500, 1, 510, 36],⟨areaIndex (3,5,6),true,(154547/1000000)⟩⟩, ⟨.polynomial 27,[7, 4, 21, 501, 33],⟨areaIndex (5,6,8),true,(139683/500000)⟩⟩,
    ⟨.polynomial 58,[33, 500, 31, 503, 25],⟨areaIndex (0,8,9),true,(78699/500000)⟩⟩, ⟨.polynomial 51,[11, 501, 22, 504, 21],⟨areaIndex (4,5,9),true,(217543/1000000)⟩⟩,
    ⟨.polynomial 29,[21, 5, 3],⟨areaIndex (0,3,5),true,(102169/250000)⟩⟩, ⟨.polynomial 52,[22, 20, 515],⟨areaIndex (0,3,1),true,(397201/1000000)⟩⟩,
    ⟨.polynomial 52,[500, 23, 516],⟨areaIndex (0,1,6),false,(29213/100000)⟩⟩, ⟨.polynomial 30,[499, 37, 486],⟨areaIndex (0,4,5),false,(667113/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(667113/1000000)⟩, ⟨areaIndex (0,1,6),false,(29213/100000)⟩, ⟨areaIndex (0,3,1),true,(397201/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(102169/250000)⟩, ⟨areaIndex (4,5,9),true,(217543/1000000)⟩, ⟨areaIndex (0,8,9),true,(78699/500000)⟩,
    ⟨areaIndex (5,6,8),true,(139683/500000)⟩, ⟨areaIndex (3,5,6),true,(154547/1000000)⟩, ⟨areaIndex (2,1,6),true,(4501/25000)⟩,
    ⟨areaIndex (0,5,6),true,(33771/250000)⟩, ⟨areaIndex (0,1,7),true,(150911/1000000)⟩, ⟨areaIndex (1,6,8),true,(224331/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 31,[541, 9, 14],⟨areaIndex (0,4,5),true,(97867/200000)⟩⟩, ⟨.polynomial 31,[1, 542, 10],⟨areaIndex (4,5,6),false,(439029/1000000)⟩⟩,
    ⟨.polynomial 32,[502, 543, 25],⟨areaIndex (4,1,6),false,(54031/100000)⟩⟩, ⟨.polynomial 33,[19, 8, 512],⟨areaIndex (0,4,8),true,(236061/500000)⟩⟩,
    ⟨.polynomial 34,[541, 14, 511],⟨areaIndex (0,5,1),true,(336911/1000000)⟩⟩, ⟨.polynomial 35,[14, 26, 11],⟨areaIndex (0,5,8),true,(586797/1000000)⟩⟩,
    ⟨.polynomial 53,[29, 27, 17],⟨areaIndex (0,1,8),true,(290917/500000)⟩⟩, ⟨.polynomial 36,[27, 15, 525],⟨areaIndex (2,3,1),true,(377417/1000000)⟩⟩,
    ⟨.polynomial 36,[502, 28, 526],⟨areaIndex (2,1,6),false,(314923/1000000)⟩⟩, ⟨.polynomial 39,[496, 23, 517],⟨areaIndex (4,1,6),true,(22193/62500)⟩⟩,
    ⟨.polynomial 60,[497, 39, 23],⟨areaIndex (4,1,8),true,(104663/200000)⟩⟩, ⟨.polynomial 60,[498, 496, 24],⟨areaIndex (4,5,8),false,(304403/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(304403/500000)⟩, ⟨areaIndex (4,1,8),true,(104663/200000)⟩, ⟨areaIndex (4,1,6),true,(22193/62500)⟩,
    ⟨areaIndex (2,1,6),false,(314923/1000000)⟩, ⟨areaIndex (2,3,1),true,(377417/1000000)⟩, ⟨areaIndex (0,1,8),true,(290917/500000)⟩,
    ⟨areaIndex (0,5,8),true,(586797/1000000)⟩, ⟨areaIndex (0,5,1),true,(336911/1000000)⟩, ⟨areaIndex (0,4,8),true,(236061/500000)⟩,
    ⟨areaIndex (4,1,6),false,(54031/100000)⟩, ⟨areaIndex (4,5,6),false,(439029/1000000)⟩, ⟨areaIndex (0,4,5),true,(97867/200000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 60,[499, 41, 497],⟨areaIndex (5,1,8),false,(259891/500000)⟩⟩, ⟨.polynomial 40,[17, 522, 519],⟨areaIndex (4,5,8),true,(403543/1000000)⟩⟩,
    ⟨.polynomial 42,[29, 523, 518],⟨areaIndex (4,6,8),true,(334819/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[18, 14, 9, 498, 497, 496, 495],⟨areaIndex (0,5,9),true,(119813/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[35, 515, 499, 498, 497, 496],⟨areaIndex (0,8,9),false,(294639/1000000)⟩⟩, ⟨.polynomial 61,[41, 26, 20, 558, 17],⟨areaIndex (0,3,6),true,(61813/500000)⟩⟩,
    ⟨.polynomial 7,[20, 14, 37, 560, 515],⟨areaIndex (0,3,4),true,(169153/500000)⟩⟩, ⟨.polynomial 8,[561, 28, 560, 14, 19],⟨areaIndex (0,1,6),true,(37499/200000)⟩⟩,
    ⟨.polynomial 8,[20, 21, 561, 15, 562],⟨areaIndex (0,5,6),false,(47133/200000)⟩⟩, ⟨.polynomial 62,[562, 15, 17, 30, 21],⟨areaIndex (0,6,8),true,(177403/1000000)⟩⟩,
    ⟨.polynomial 55,[572, 40, 24, 551, 516],⟨areaIndex (0,3,8),true,(130923/1000000)⟩⟩, ⟨.polynomial 11,[15, 544, 552, 35, 519],⟨areaIndex (3,1,8),true,(165479/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(165479/500000)⟩, ⟨areaIndex (0,3,8),true,(130923/1000000)⟩, ⟨areaIndex (0,6,8),true,(177403/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(47133/200000)⟩, ⟨areaIndex (0,1,6),true,(37499/200000)⟩, ⟨areaIndex (0,3,4),true,(169153/500000)⟩,
    ⟨areaIndex (0,3,6),true,(61813/500000)⟩, ⟨areaIndex (0,8,9),false,(294639/1000000)⟩, ⟨areaIndex (0,5,9),true,(119813/250000)⟩,
    ⟨areaIndex (4,6,8),true,(334819/1000000)⟩, ⟨areaIndex (4,5,8),true,(403543/1000000)⟩, ⟨areaIndex (5,1,8),false,(259891/500000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 65,[5, 14, 565, 36, 524],⟨areaIndex (3,4,6),true,(25751/125000)⟩⟩, ⟨.polynomial 13,[6, 534, 21, 545, 515],⟨areaIndex (0,4,9),true,(226839/1000000)⟩⟩,
    ⟨.polynomial 49,[1, 535, 546, 11, 516],⟨areaIndex (4,6,9),true,(151377/1000000)⟩⟩, ⟨.polynomial 20,[542, 33, 13, 535, 14],⟨areaIndex (4,5,6),true,(266591/1000000)⟩⟩,
    ⟨.polynomial 20,[543, 34, 14, 536, 26],⟨areaIndex (5,1,8),true,(315627/1000000)⟩⟩, ⟨.polynomial 66,[31, 18, 571, 5, 526],⟨areaIndex (3,4,1),true,(534593/1000000)⟩⟩,
    ⟨.polynomial 57,[10, 6, 23, 548, 532],⟨areaIndex (1,6,8),true,(230403/1000000)⟩⟩, ⟨.polynomial 21,[573, 536, 11, 543, 28],⟨areaIndex (0,1,7),true,(6069/40000)⟩⟩,
    ⟨.polynomial 67,[580, 39, 14, 557, 11],⟨areaIndex (2,3,6),true,(54887/500000)⟩⟩, ⟨.polynomial 23,[581, 541, 13, 558, 24],⟨areaIndex (0,5,6),true,(861/6250)⟩⟩,
    ⟨.polynomial 23,[582, 542, 14, 559, 13],⟨areaIndex (2,1,6),true,(184091/1000000)⟩⟩, ⟨.polynomial 24,[17, 543, 1, 553, 36],⟨areaIndex (3,5,6),true,(6477/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(6477/40000)⟩, ⟨areaIndex (2,1,6),true,(184091/1000000)⟩, ⟨areaIndex (0,5,6),true,(861/6250)⟩,
    ⟨areaIndex (2,3,6),true,(54887/500000)⟩, ⟨areaIndex (0,1,7),true,(6069/40000)⟩, ⟨areaIndex (1,6,8),true,(230403/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(534593/1000000)⟩, ⟨areaIndex (5,1,8),true,(315627/1000000)⟩, ⟨areaIndex (4,5,6),true,(266591/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(151377/1000000)⟩, ⟨areaIndex (0,4,9),true,(226839/1000000)⟩, ⟨areaIndex (3,4,6),true,(25751/125000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 27,[8, 5, 21, 544, 33],⟨areaIndex (5,6,8),true,(71643/250000)⟩⟩, ⟨.polynomial 58,[33, 543, 31, 546, 25],⟨areaIndex (0,8,9),true,(80879/500000)⟩⟩,
    ⟨.polynomial 68,[31, 544, 0, 9, 536],⟨areaIndex (1,8,9),true,(128491/1000000)⟩⟩, ⟨.polynomial 69,[24, 545, 548, 2, 27],⟨areaIndex (6,8,9),true,(47461/500000)⟩⟩,
    ⟨.polynomial 51,[14, 546, 24, 549, 23],⟨areaIndex (4,5,9),true,(22287/100000)⟩⟩, ⟨.polynomial 29,[23, 7, 5],⟨areaIndex (0,3,5),true,(423311/1000000)⟩⟩,
    ⟨.polynomial 52,[24, 22, 560],⟨areaIndex (0,3,1),true,(404121/1000000)⟩⟩, ⟨.polynomial 52,[545, 25, 561],⟨areaIndex (0,1,6),false,(287549/1000000)⟩⟩,
    ⟨.polynomial 30,[544, 39, 531],⟨areaIndex (0,4,5),false,(666717/1000000)⟩⟩, ⟨.polynomial 31,[586, 11, 17],⟨areaIndex (0,4,5),true,(497351/1000000)⟩⟩,
    ⟨.polynomial 31,[1, 587, 12],⟨areaIndex (4,5,6),false,(435957/1000000)⟩⟩, ⟨.polynomial 32,[547, 588, 27],⟨areaIndex (4,1,6),false,(537971/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,1,6),false,(537971/1000000)⟩, ⟨areaIndex (4,5,6),false,(435957/1000000)⟩, ⟨areaIndex (0,4,5),true,(497351/1000000)⟩,
    ⟨areaIndex (0,4,5),false,(666717/1000000)⟩, ⟨areaIndex (0,1,6),false,(287549/1000000)⟩, ⟨areaIndex (0,3,1),true,(404121/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(423311/1000000)⟩, ⟨areaIndex (4,5,9),true,(22287/100000)⟩, ⟨areaIndex (6,8,9),true,(47461/500000)⟩,
    ⟨areaIndex (1,8,9),true,(128491/1000000)⟩, ⟨areaIndex (0,8,9),true,(80879/500000)⟩, ⟨areaIndex (5,6,8),true,(71643/250000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 33,[22, 10, 557],⟨areaIndex (0,4,8),true,(481597/1000000)⟩⟩, ⟨.polynomial 34,[586, 17, 556],⟨areaIndex (0,5,1),true,(13509/40000)⟩⟩,
    ⟨.polynomial 35,[16, 28, 13],⟨areaIndex (0,5,8),true,(120347/200000)⟩⟩, ⟨.polynomial 53,[31, 29, 20],⟨areaIndex (0,1,8),true,(595301/1000000)⟩⟩,
    ⟨.polynomial 70,[547, 19, 577],⟨areaIndex (3,5,6),false,(154763/500000)⟩⟩, ⟨.polynomial 36,[20, 18, 571],⟨areaIndex (2,3,1),true,(77373/200000)⟩⟩,
    ⟨.polynomial 36,[548, 21, 572],⟨areaIndex (2,1,6),false,(154763/500000)⟩⟩, ⟨.polynomial 71,[483, 530, 16],⟨areaIndex (3,1,8),false,(19323/31250)⟩⟩,
    ⟨.polynomial 39,[543, 28, 564],⟨areaIndex (4,1,6),true,(90107/250000)⟩⟩, ⟨.polynomial 60,[544, 43, 28],⟨areaIndex (4,1,8),true,(534007/1000000)⟩⟩,
    ⟨.polynomial 60,[545, 543, 29],⟨areaIndex (4,5,8),false,(301453/500000)⟩⟩, ⟨.polynomial 60,[546, 45, 544],⟨areaIndex (5,1,8),false,(51499/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(51499/100000)⟩, ⟨areaIndex (4,5,8),false,(301453/500000)⟩, ⟨areaIndex (4,1,8),true,(534007/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(90107/250000)⟩, ⟨areaIndex (3,1,8),false,(19323/31250)⟩, ⟨areaIndex (2,1,6),false,(154763/500000)⟩,
    ⟨areaIndex (2,3,1),true,(77373/200000)⟩, ⟨areaIndex (3,5,6),false,(154763/500000)⟩, ⟨areaIndex (0,1,8),true,(595301/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(120347/200000)⟩, ⟨areaIndex (0,5,1),true,(13509/40000)⟩, ⟨areaIndex (0,4,8),true,(481597/1000000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 40,[19, 569, 566],⟨areaIndex (4,5,8),true,(40887/100000)⟩⟩, ⟨.polynomial 42,[34, 570, 21],⟨areaIndex (4,6,8),true,(339299/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[20, 16, 11, 545, 544, 543, 542],⟨areaIndex (0,5,9),true,(123041/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[40, 562, 546, 545, 544, 543],⟨areaIndex (0,8,9),false,(294051/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[555, 8, 547, 546, 545, 544],⟨areaIndex (3,1,9),false,(600271/1000000)⟩⟩, ⟨.polynomial 61,[46, 31, 23, 606, 20],⟨areaIndex (0,3,6),true,(128949/1000000)⟩⟩,
    ⟨.polynomial 7,[23, 17, 43, 608, 563],⟨areaIndex (0,3,4),true,(348803/1000000)⟩⟩, ⟨.polynomial 8,[609, 33, 608, 17, 22],⟨areaIndex (0,1,6),true,(95253/500000)⟩⟩,
    ⟨.polynomial 8,[23, 24, 609, 18, 610],⟨areaIndex (0,5,6),false,(57747/250000)⟩⟩, ⟨.polynomial 62,[610, 18, 20, 35, 24],⟨areaIndex (0,6,8),true,(36689/200000)⟩⟩,
    ⟨.polynomial 55,[620, 46, 27, 599, 564],⟨areaIndex (0,3,8),true,(66721/500000)⟩⟩, ⟨.polynomial 11,[17, 592, 600, 41, 567],⟨areaIndex (3,1,8),true,(42411/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(42411/125000)⟩, ⟨areaIndex (0,3,8),true,(66721/500000)⟩, ⟨areaIndex (0,6,8),true,(36689/200000)⟩,
    ⟨areaIndex (0,5,6),false,(57747/250000)⟩, ⟨areaIndex (0,1,6),true,(95253/500000)⟩, ⟨areaIndex (0,3,4),true,(348803/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(128949/1000000)⟩, ⟨areaIndex (3,1,9),false,(600271/1000000)⟩, ⟨areaIndex (0,8,9),false,(294051/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(123041/250000)⟩, ⟨areaIndex (4,6,8),true,(339299/1000000)⟩, ⟨areaIndex (4,5,8),true,(40887/100000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 65,[5, 15, 613, 42, 572],⟨areaIndex (3,4,6),true,(107173/500000)⟩⟩, ⟨.polynomial 13,[6, 582, 24, 593, 563],⟨areaIndex (0,4,9),true,(232429/1000000)⟩⟩,
    ⟨.polynomial 49,[1, 583, 594, 12, 564],⟨areaIndex (4,6,9),true,(30993/200000)⟩⟩, ⟨.polynomial 20,[590, 38, 14, 583, 15],⟨areaIndex (4,5,6),true,(273259/1000000)⟩⟩,
    ⟨.polynomial 20,[591, 39, 15, 584, 29],⟨areaIndex (5,1,8),true,(322797/1000000)⟩⟩, ⟨.polynomial 66,[34, 19, 619, 5, 574],⟨areaIndex (3,4,1),true,(1723/3125)⟩⟩,
    ⟨.polynomial 57,[10, 6, 26, 596, 580],⟨areaIndex (1,6,8),true,(238011/1000000)⟩⟩, ⟨.polynomial 21,[621, 584, 11, 591, 31],⟨areaIndex (0,1,7),true,(76453/500000)⟩⟩,
    ⟨.polynomial 67,[628, 44, 14, 605, 11],⟨areaIndex (2,3,6),true,(117111/1000000)⟩⟩, ⟨.polynomial 72,[629, 24, 622, 46, 37],⟨areaIndex (2,4,6),true,(17611/100000)⟩⟩,
    ⟨.polynomial 23,[630, 590, 14, 607, 27],⟨areaIndex (0,5,6),true,(141067/1000000)⟩⟩, ⟨.polynomial 24,[17, 591, 0, 601, 39],⟨areaIndex (3,5,6),true,(170739/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(170739/1000000)⟩, ⟨areaIndex (0,5,6),true,(141067/1000000)⟩, ⟨areaIndex (2,4,6),true,(17611/100000)⟩,
    ⟨areaIndex (2,3,6),true,(117111/1000000)⟩, ⟨areaIndex (0,1,7),true,(76453/500000)⟩, ⟨areaIndex (1,6,8),true,(238011/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(1723/3125)⟩, ⟨areaIndex (5,1,8),true,(322797/1000000)⟩, ⟨areaIndex (4,5,6),true,(273259/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30993/200000)⟩, ⟨areaIndex (0,4,9),true,(232429/1000000)⟩, ⟨areaIndex (3,4,6),true,(107173/500000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 25,[2, 592, 609, 27, 37],⟨areaIndex (2,1,6),true,(189593/1000000)⟩⟩, ⟨.polynomial 59,[32, 37, 603, 9, 593],⟨areaIndex (3,4,6),false,(252873/500000)⟩⟩,
    ⟨.polynomial 27,[10, 7, 24, 594, 38],⟨areaIndex (5,6,8),true,(296861/1000000)⟩⟩, ⟨.polynomial 58,[38, 593, 36, 596, 28],⟨areaIndex (0,8,9),true,(167107/1000000)⟩⟩,
    ⟨.polynomial 68,[36, 594, 0, 11, 586],⟨areaIndex (1,8,9),true,(33387/250000)⟩⟩, ⟨.polynomial 73,[610, 12, 17, 28, 574],⟨areaIndex (3,5,8),true,(311963/1000000)⟩⟩,
    ⟨.polynomial 74,[611, 1, 18, 599, 575],⟨areaIndex (3,8,9),true,(11729/125000)⟩⟩, ⟨.polynomial 69,[29, 597, 600, 4, 32],⟨areaIndex (6,8,9),true,(98129/1000000)⟩⟩,
    ⟨.polynomial 51,[18, 598, 29, 601, 28],⟨areaIndex (4,5,9),true,(14323/62500)⟩⟩, ⟨.polynomial 29,[27, 10, 9],⟨areaIndex (0,3,5),true,(88151/200000)⟩⟩,
    ⟨.polynomial 52,[28, 26, 612],⟨areaIndex (0,3,1),true,(82491/200000)⟩⟩, ⟨.polynomial 52,[597, 29, 613],⟨areaIndex (0,1,6),false,(141113/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(141113/500000)⟩, ⟨areaIndex (0,3,1),true,(82491/200000)⟩, ⟨areaIndex (0,3,5),true,(88151/200000)⟩,
    ⟨areaIndex (4,5,9),true,(14323/62500)⟩, ⟨areaIndex (6,8,9),true,(98129/1000000)⟩, ⟨areaIndex (3,8,9),true,(11729/125000)⟩,
    ⟨areaIndex (3,5,8),true,(311963/1000000)⟩, ⟨areaIndex (1,8,9),true,(33387/250000)⟩, ⟨areaIndex (0,8,9),true,(167107/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(296861/1000000)⟩, ⟨areaIndex (3,4,6),false,(252873/500000)⟩, ⟨areaIndex (2,1,6),true,(189593/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 52,[598, 28, 614],⟨areaIndex (0,3,6),false,(220669/1000000)⟩⟩, ⟨.polynomial 30,[597, 47, 584],⟨areaIndex (0,4,5),false,(665903/1000000)⟩⟩,
    ⟨.polynomial 31,[639, 15, 22],⟨areaIndex (0,4,5),true,(253663/500000)⟩⟩, ⟨.polynomial 31,[1, 640, 16],⟨areaIndex (4,5,6),false,(107959/250000)⟩⟩,
    ⟨.polynomial 32,[600, 641, 32],⟨areaIndex (4,1,6),false,(6687/12500)⟩⟩, ⟨.polynomial 33,[27, 13, 610],⟨areaIndex (0,4,8),true,(61567/125000)⟩⟩,
    ⟨.polynomial 34,[639, 22, 609],⟨areaIndex (0,5,1),true,(169453/500000)⟩⟩, ⟨.polynomial 35,[20, 33, 16],⟨areaIndex (0,5,8),true,(621373/1000000)⟩⟩,
    ⟨.polynomial 53,[36, 34, 25],⟨areaIndex (0,1,8),true,(305981/500000)⟩⟩, ⟨.polynomial 36,[24, 20, 623],⟨areaIndex (2,3,1),true,(49963/125000)⟩⟩,
    ⟨.polynomial 36,[600, 25, 624],⟨areaIndex (2,1,6),false,(302189/1000000)⟩⟩, ⟨.polynomial 75,[21, 625, 6],⟨areaIndex (3,4,1),false,(473853/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,1),false,(473853/500000)⟩, ⟨areaIndex (2,1,6),false,(302189/1000000)⟩, ⟨areaIndex (2,3,1),true,(49963/125000)⟩,
    ⟨areaIndex (0,1,8),true,(305981/500000)⟩, ⟨areaIndex (0,5,8),true,(621373/1000000)⟩, ⟨areaIndex (0,5,1),true,(169453/500000)⟩,
    ⟨areaIndex (0,4,8),true,(61567/125000)⟩, ⟨areaIndex (4,1,6),false,(6687/12500)⟩, ⟨areaIndex (4,5,6),false,(107959/250000)⟩,
    ⟨areaIndex (0,4,5),true,(253663/500000)⟩, ⟨areaIndex (0,4,5),false,(665903/1000000)⟩, ⟨areaIndex (0,3,6),false,(220669/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 76,[628, 17, 617],⟨areaIndex (3,4,8),true,(34979/125000)⟩⟩, ⟨.polynomial 71,[44, 584, 20],⟨areaIndex (3,1,8),false,(76623/125000)⟩⟩,
    ⟨.polynomial 39,[597, 34, 618],⟨areaIndex (4,1,6),true,(45887/125000)⟩⟩, ⟨.polynomial 60,[598, 50, 34],⟨areaIndex (4,1,8),true,(68313/125000)⟩⟩,
    ⟨.polynomial 60,[599, 597, 35],⟨areaIndex (4,5,8),false,(74467/125000)⟩⟩, ⟨.polynomial 40,[20, 622, 619],⟨areaIndex (4,5,8),true,(6487/15625)⟩⟩,
    ⟨.polynomial 42,[39, 623, 22],⟨areaIndex (4,6,8),true,(173047/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[21, 16, 11, 598, 597, 596, 595],⟨areaIndex (0,5,9),true,(50817/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[45, 615, 599, 598, 597, 596],⟨areaIndex (0,8,9),false,(73341/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[9, 7, 600, 599, 598, 597],⟨areaIndex (3,1,9),false,(597953/1000000)⟩⟩,
    ⟨.polynomial 61,[51, 35, 24, 659, 20],⟨areaIndex (0,3,6),true,(135447/1000000)⟩⟩, ⟨.polynomial 7,[24, 17, 48, 661, 616],⟨areaIndex (0,3,4),true,(90339/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(90339/250000)⟩, ⟨areaIndex (0,3,6),true,(135447/1000000)⟩, ⟨areaIndex (3,1,9),false,(597953/1000000)⟩,
    ⟨areaIndex (0,8,9),false,(73341/250000)⟩, ⟨areaIndex (0,5,9),true,(50817/100000)⟩, ⟨areaIndex (4,6,8),true,(173047/500000)⟩,
    ⟨areaIndex (4,5,8),true,(6487/15625)⟩, ⟨areaIndex (4,5,8),false,(74467/125000)⟩, ⟨areaIndex (4,1,8),true,(68313/125000)⟩,
    ⟨areaIndex (4,1,6),true,(45887/125000)⟩, ⟨areaIndex (3,1,8),false,(76623/125000)⟩, ⟨areaIndex (3,4,8),true,(34979/125000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 8,[662, 37, 661, 17, 22],⟨areaIndex (0,1,6),true,(3887/20000)⟩⟩, ⟨.polynomial 8,[23, 25, 662, 18, 663],⟨areaIndex (0,5,6),false,(45077/200000)⟩⟩,
    ⟨.polynomial 62,[663, 18, 20, 39, 24],⟨areaIndex (0,6,8),true,(191121/1000000)⟩⟩, ⟨.polynomial 77,[673, 33, 29, 652, 618],⟨areaIndex (0,3,8),true,(34161/250000)⟩⟩,
    ⟨.polynomial 11,[18, 15, 653, 46, 620],⟨areaIndex (3,1,8),true,(351069/1000000)⟩⟩, ⟨.polynomial 65,[5, 14, 666, 47, 625],⟨areaIndex (3,4,6),true,(224723/1000000)⟩⟩,
    ⟨.polynomial 13,[6, 635, 24, 646, 616],⟨areaIndex (0,4,9),true,(47801/200000)⟩⟩, ⟨.polynomial 49,[1, 636, 647, 12, 617],⟨areaIndex (4,6,9),true,(39943/250000)⟩⟩,
    ⟨.polynomial 20,[643, 41, 14, 636, 28],⟨areaIndex (5,1,8),true,(332163/1000000)⟩⟩, ⟨.polynomial 66,[34, 17, 671, 4, 626],⟨areaIndex (3,4,1),true,(143271/250000)⟩⟩,
    ⟨.polynomial 57,[9, 5, 25, 648, 632],⟨areaIndex (1,6,8),true,(62053/250000)⟩⟩, ⟨.polynomial 21,[673, 636, 10, 643, 30],⟨areaIndex (0,1,7),true,(30887/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30887/200000)⟩, ⟨areaIndex (1,6,8),true,(62053/250000)⟩, ⟨areaIndex (3,4,1),true,(143271/250000)⟩,
    ⟨areaIndex (5,1,8),true,(332163/1000000)⟩, ⟨areaIndex (4,6,9),true,(39943/250000)⟩, ⟨areaIndex (0,4,9),true,(47801/200000)⟩,
    ⟨areaIndex (3,4,6),true,(224723/1000000)⟩, ⟨areaIndex (3,1,8),true,(351069/1000000)⟩, ⟨areaIndex (0,3,8),true,(34161/250000)⟩,
    ⟨areaIndex (0,6,8),true,(191121/1000000)⟩, ⟨areaIndex (0,5,6),false,(45077/200000)⟩, ⟨areaIndex (0,1,6),true,(3887/20000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 67,[680, 48, 13, 657, 10],⟨areaIndex (2,3,6),true,(6317/50000)⟩⟩, ⟨.polynomial 72,[681, 22, 674, 48, 37],⟨areaIndex (2,4,6),true,(183441/1000000)⟩⟩,
    ⟨.polynomial 23,[682, 642, 13, 659, 27],⟨areaIndex (0,5,6),true,(5827/40000)⟩⟩, ⟨.polynomial 24,[16, 643, 0, 653, 39],⟨areaIndex (3,5,6),true,(90951/500000)⟩⟩,
    ⟨.polynomial 78,[1, 5, 13, 644, 40],⟨areaIndex (5,6,8),true,(158527/500000)⟩⟩, ⟨.polynomial 25,[3, 645, 662, 26, 37],⟨areaIndex (2,1,6),true,(98787/500000)⟩⟩,
    ⟨.polynomial 25,[4, 646, 663, 27, 31],⟨areaIndex (4,5,6),true,(282339/1000000)⟩⟩, ⟨.polynomial 58,[37, 645, 35, 648, 26],⟨areaIndex (0,8,9),true,(173891/1000000)⟩⟩,
    ⟨.polynomial 68,[35, 646, 0, 11, 638],⟨areaIndex (1,8,9),true,(70053/500000)⟩⟩, ⟨.polynomial 74,[32, 0, 16, 650, 626],⟨areaIndex (3,8,9),true,(97979/1000000)⟩⟩,
    ⟨.polynomial 69,[27, 648, 651, 5, 29],⟨areaIndex (6,8,9),true,(103523/1000000)⟩⟩, ⟨.polynomial 51,[16, 649, 27, 652, 26],⟨areaIndex (4,5,9),true,(236863/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(236863/1000000)⟩, ⟨areaIndex (6,8,9),true,(103523/1000000)⟩, ⟨areaIndex (3,8,9),true,(97979/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(70053/500000)⟩, ⟨areaIndex (0,8,9),true,(173891/1000000)⟩, ⟨areaIndex (4,5,6),true,(282339/1000000)⟩,
    ⟨areaIndex (2,1,6),true,(98787/500000)⟩, ⟨areaIndex (5,6,8),true,(158527/500000)⟩, ⟨areaIndex (3,5,6),true,(90951/500000)⟩,
    ⟨areaIndex (0,5,6),true,(5827/40000)⟩, ⟨areaIndex (2,4,6),true,(183441/1000000)⟩, ⟨areaIndex (2,3,6),true,(6317/50000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 79,[24, 47, 685],⟨areaIndex (3,4,6),true,(233687/1000000)⟩⟩, ⟨.polynomial 29,[26, 10, 9],⟨areaIndex (0,3,5),true,(28939/62500)⟩⟩,
    ⟨.polynomial 52,[27, 25, 664],⟨areaIndex (0,3,1),true,(422797/1000000)⟩⟩, ⟨.polynomial 52,[649, 28, 665],⟨areaIndex (0,1,6),false,(17233/62500)⟩⟩,
    ⟨.polynomial 30,[648, 45, 635],⟨areaIndex (0,4,5),false,(332361/500000)⟩⟩, ⟨.polynomial 31,[690, 14, 10],⟨areaIndex (0,4,5),true,(260507/500000)⟩⟩,
    ⟨.polynomial 31,[1, 691, 15],⟨areaIndex (4,5,6),false,(426047/1000000)⟩⟩, ⟨.polynomial 32,[651, 692, 30],⟨areaIndex (4,1,6),false,(132779/250000)⟩⟩,
    ⟨.polynomial 33,[25, 12, 661],⟨areaIndex (0,4,8),true,(63237/125000)⟩⟩, ⟨.polynomial 34,[690, 21, 660],⟨areaIndex (0,5,1),true,(68087/200000)⟩⟩,
    ⟨.polynomial 35,[19, 31, 17],⟨areaIndex (0,5,8),true,(13077/20000)⟩⟩, ⟨.polynomial 35,[20, 653, 32],⟨areaIndex (5,6,8),false,(48167/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (5,6,8),false,(48167/100000)⟩, ⟨areaIndex (0,5,8),true,(13077/20000)⟩, ⟨areaIndex (0,5,1),true,(68087/200000)⟩,
    ⟨areaIndex (0,4,8),true,(63237/125000)⟩, ⟨areaIndex (4,1,6),false,(132779/250000)⟩, ⟨areaIndex (4,5,6),false,(426047/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(260507/500000)⟩, ⟨areaIndex (0,4,5),false,(332361/500000)⟩, ⟨areaIndex (0,1,6),false,(17233/62500)⟩,
    ⟨areaIndex (0,3,1),true,(422797/1000000)⟩, ⟨areaIndex (0,3,5),true,(28939/62500)⟩, ⟨areaIndex (3,4,6),true,(233687/1000000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 53,[35, 33, 25],⟨areaIndex (0,1,8),true,(633683/1000000)⟩⟩, ⟨.polynomial 36,[24, 19, 675],⟨areaIndex (2,3,1),true,(208457/500000)⟩⟩,
    ⟨.polynomial 36,[652, 25, 676],⟨areaIndex (2,1,6),false,(1831/6250)⟩⟩, ⟨.polynomial 36,[653, 21, 677],⟨areaIndex (2,3,6),false,(110863/500000)⟩⟩,
    ⟨.polynomial 76,[680, 18, 669],⟨areaIndex (3,4,8),true,(283979/1000000)⟩⟩, ⟨.polynomial 71,[43, 636, 20],⟨areaIndex (3,1,8),false,(151027/250000)⟩⟩,
    ⟨.polynomial 39,[649, 23, 670],⟨areaIndex (4,1,6),true,(23511/62500)⟩⟩, ⟨.polynomial 60,[650, 49, 34],⟨areaIndex (4,1,8),true,(70271/125000)⟩⟩,
    ⟨.polynomial 60,[651, 649, 35],⟨areaIndex (4,5,8),false,(58637/100000)⟩⟩, ⟨.polynomial 40,[21, 674, 671],⟨areaIndex (4,5,8),true,(422863/1000000)⟩⟩,
    ⟨.polynomial 42,[38, 675, 23],⟨areaIndex (4,6,8),true,(71259/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[21, 17, 12, 650, 649, 648, 647],⟨areaIndex (0,5,9),true,(265441/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(265441/500000)⟩, ⟨areaIndex (4,6,8),true,(71259/200000)⟩, ⟨areaIndex (4,5,8),true,(422863/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(58637/100000)⟩, ⟨areaIndex (4,1,8),true,(70271/125000)⟩, ⟨areaIndex (4,1,6),true,(23511/62500)⟩,
    ⟨areaIndex (3,1,8),false,(151027/250000)⟩, ⟨areaIndex (3,4,8),true,(283979/1000000)⟩, ⟨areaIndex (2,3,6),false,(110863/500000)⟩,
    ⟨areaIndex (2,1,6),false,(1831/6250)⟩, ⟨areaIndex (2,3,1),true,(208457/500000)⟩, ⟨areaIndex (0,1,8),true,(633683/1000000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[44, 667, 651, 650, 649, 648],⟨areaIndex (0,8,9),false,(292491/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[24, 2, 652, 651, 650, 649],⟨areaIndex (4,6,9),true,(20113/125000)⟩⟩,
    ⟨.polynomial 80,[0, 679, 27],⟨areaIndex (4,6,8),true,(357427/1000000)⟩⟩, ⟨.polynomial 61,[51, 36, 25, 712, 22],⟨areaIndex (0,3,6),true,(35993/250000)⟩⟩,
    ⟨.polynomial 7,[25, 19, 48, 714, 669],⟨areaIndex (0,3,4),true,(94299/250000)⟩⟩, ⟨.polynomial 8,[715, 38, 714, 19, 24],⟨areaIndex (0,1,6),true,(4993/25000)⟩⟩,
    ⟨.polynomial 8,[25, 26, 715, 20, 716],⟨areaIndex (0,5,6),false,(54619/250000)⟩⟩, ⟨.polynomial 62,[716, 20, 22, 40, 26],⟨areaIndex (0,6,8),true,(101173/500000)⟩⟩,
    ⟨.polynomial 11,[18, 15, 705, 46, 14],⟨areaIndex (2,3,4),true,(142103/500000)⟩⟩, ⟨.polynomial 11,[19, 16, 706, 47, 673],⟨areaIndex (3,1,8),true,(184751/500000)⟩⟩,
    ⟨.polynomial 65,[5, 15, 719, 48, 678],⟨areaIndex (3,4,6),true,(238481/1000000)⟩⟩, ⟨.polynomial 13,[6, 688, 26, 699, 669],⟨areaIndex (0,4,9),true,(123589/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(123589/500000)⟩, ⟨areaIndex (3,4,6),true,(238481/1000000)⟩, ⟨areaIndex (3,1,8),true,(184751/500000)⟩,
    ⟨areaIndex (2,3,4),true,(142103/500000)⟩, ⟨areaIndex (0,6,8),true,(101173/500000)⟩, ⟨areaIndex (0,5,6),false,(54619/250000)⟩,
    ⟨areaIndex (0,1,6),true,(4993/25000)⟩, ⟨areaIndex (0,3,4),true,(94299/250000)⟩, ⟨areaIndex (0,3,6),true,(35993/250000)⟩,
    ⟨areaIndex (4,6,8),true,(357427/1000000)⟩, ⟨areaIndex (4,6,9),true,(20113/125000)⟩, ⟨areaIndex (0,8,9),false,(292491/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 49,[1, 689, 700, 9, 670],⟨areaIndex (4,6,9),true,(33359/200000)⟩⟩, ⟨.polynomial 20,[696, 44, 15, 689, 30],⟨areaIndex (5,1,8),true,(346123/1000000)⟩⟩,
    ⟨.polynomial 66,[35, 18, 724, 4, 679],⟨areaIndex (3,4,1),true,(603711/1000000)⟩⟩, ⟨.polynomial 57,[9, 5, 26, 701, 685],⟨areaIndex (1,6,8),true,(13163/50000)⟩⟩,
    ⟨.polynomial 21,[726, 689, 10, 696, 32],⟨areaIndex (0,1,7),true,(156493/1000000)⟩⟩, ⟨.polynomial 72,[733, 22, 726, 47, 37],⟨areaIndex (2,4,6),true,(193519/1000000)⟩⟩,
    ⟨.polynomial 23,[734, 694, 12, 711, 27],⟨areaIndex (0,5,6),true,(151969/1000000)⟩⟩, ⟨.polynomial 23,[735, 695, 13, 712, 12],⟨areaIndex (2,1,6),true,(203779/1000000)⟩⟩,
    ⟨.polynomial 81,[736, 4, 12, 0, 40],⟨areaIndex (2,6,8),true,(11917/50000)⟩⟩, ⟨.polynomial 24,[17, 697, 2, 707, 41],⟨areaIndex (3,5,6),true,(196937/1000000)⟩⟩,
    ⟨.polynomial 78,[3, 6, 14, 698, 34],⟨areaIndex (0,1,6),true,(40053/200000)⟩⟩, ⟨.polynomial 78,[4, 7, 15, 699, 43],⟨areaIndex (5,6,8),true,(87461/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(87461/250000)⟩, ⟨areaIndex (0,1,6),true,(40053/200000)⟩, ⟨areaIndex (3,5,6),true,(196937/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(11917/50000)⟩, ⟨areaIndex (2,1,6),true,(203779/1000000)⟩, ⟨areaIndex (0,5,6),true,(151969/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(193519/1000000)⟩, ⟨areaIndex (0,1,7),true,(156493/1000000)⟩, ⟨areaIndex (1,6,8),true,(13163/50000)⟩,
    ⟨areaIndex (3,4,1),true,(603711/1000000)⟩, ⟨areaIndex (5,1,8),true,(346123/1000000)⟩, ⟨areaIndex (4,6,9),true,(33359/200000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 82,[6, 2, 717, 13, 41],⟨areaIndex (2,3,6),true,(141509/1000000)⟩⟩, ⟨.polynomial 25,[7, 701, 718, 30, 42],⟨areaIndex (2,1,6),true,(208841/1000000)⟩⟩,
    ⟨.polynomial 25,[8, 702, 719, 31, 35],⟨areaIndex (4,5,6),true,(151857/500000)⟩⟩, ⟨.polynomial 58,[42, 701, 40, 704, 30],⟨areaIndex (0,8,9),true,(183939/1000000)⟩⟩,
    ⟨.polynomial 68,[39, 702, 0, 14, 694],⟨areaIndex (1,8,9),true,(14979/100000)⟩⟩, ⟨.polynomial 83,[726, 26, 8, 36, 689],⟨areaIndex (3,6,8),true,(155211/1000000)⟩⟩,
    ⟨.polynomial 73,[37, 16, 20, 32, 683],⟨areaIndex (3,5,8),true,(173541/500000)⟩⟩, ⟨.polynomial 74,[38, 2, 21, 708, 684],⟨areaIndex (3,8,9),true,(104859/1000000)⟩⟩,
    ⟨.polynomial 69,[29, 706, 709, 8, 35],⟨areaIndex (6,8,9),true,(4487/40000)⟩⟩, ⟨.polynomial 51,[21, 707, 33, 710, 32],⟨areaIndex (4,5,9),true,(24739/100000)⟩⟩,
    ⟨.polynomial 29,[30, 15, 12],⟨areaIndex (0,3,5),true,(246439/500000)⟩⟩, ⟨.polynomial 52,[31, 12, 721],⟨areaIndex (0,3,1),true,(437237/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(437237/1000000)⟩, ⟨areaIndex (0,3,5),true,(246439/500000)⟩, ⟨areaIndex (4,5,9),true,(24739/100000)⟩,
    ⟨areaIndex (6,8,9),true,(4487/40000)⟩, ⟨areaIndex (3,8,9),true,(104859/1000000)⟩, ⟨areaIndex (3,5,8),true,(173541/500000)⟩,
    ⟨areaIndex (3,6,8),true,(155211/1000000)⟩, ⟨areaIndex (1,8,9),true,(14979/100000)⟩, ⟨areaIndex (0,8,9),true,(183939/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(151857/500000)⟩, ⟨areaIndex (2,1,6),true,(208841/1000000)⟩, ⟨areaIndex (2,3,6),true,(141509/1000000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 52,[706, 32, 722],⟨areaIndex (0,1,6),false,(267203/1000000)⟩⟩, ⟨.polynomial 30,[705, 51, 692],⟨areaIndex (0,4,5),false,(663193/1000000)⟩⟩,
    ⟨.polynomial 31,[0, 747, 19],⟨areaIndex (4,5,6),false,(26139/62500)⟩⟩, ⟨.polynomial 33,[27, 11, 716],⟨areaIndex (0,4,8),true,(524117/1000000)⟩⟩,
    ⟨.polynomial 34,[745, 23, 715],⟨areaIndex (0,5,1),true,(342493/1000000)⟩⟩, ⟨.polynomial 35,[22, 33, 17],⟨areaIndex (0,5,8),true,(704159/1000000)⟩⟩,
    ⟨.polynomial 35,[23, 708, 34],⟨areaIndex (5,6,8),false,(464151/1000000)⟩⟩, ⟨.polynomial 53,[20, 35, 27],⟨areaIndex (0,1,8),true,(665871/1000000)⟩⟩,
    ⟨.polynomial 84,[35, 52, 26],⟨areaIndex (3,4,6),true,(255999/1000000)⟩⟩, ⟨.polynomial 70,[708, 20, 738],⟨areaIndex (3,5,6),false,(277791/1000000)⟩⟩,
    ⟨.polynomial 36,[21, 20, 732],⟨areaIndex (2,3,1),true,(8867/20000)⟩⟩, ⟨.polynomial 36,[709, 22, 733],⟨areaIndex (2,1,6),false,(277791/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,1,6),false,(277791/1000000)⟩, ⟨areaIndex (2,3,1),true,(8867/20000)⟩, ⟨areaIndex (3,5,6),false,(277791/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(255999/1000000)⟩, ⟨areaIndex (0,1,8),true,(665871/1000000)⟩, ⟨areaIndex (5,6,8),false,(464151/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(704159/1000000)⟩, ⟨areaIndex (0,5,1),true,(342493/1000000)⟩, ⟨areaIndex (0,4,8),true,(524117/1000000)⟩,
    ⟨areaIndex (4,5,6),false,(26139/62500)⟩, ⟨areaIndex (0,4,5),false,(663193/1000000)⟩, ⟨areaIndex (0,1,6),false,(267203/1000000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 76,[736, 16, 725],⟨areaIndex (3,4,8),true,(290859/1000000)⟩⟩, ⟨.polynomial 39,[704, 22, 725],⟨areaIndex (4,1,6),true,(397551/1000000)⟩⟩,
    ⟨.polynomial 60,[705, 52, 36],⟨areaIndex (4,1,8),true,(583823/1000000)⟩⟩, ⟨.polynomial 40,[17, 728, 725],⟨areaIndex (4,5,8),true,(43339/100000)⟩⟩,
    ⟨.polynomial 42,[39, 729, 19],⟨areaIndex (4,6,8),true,(37197/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[8, 0, 704, 703, 702, 701],⟨areaIndex (4,6,9),true,(2676/15625)⟩⟩,
    ⟨.polynomial 85,[36, 28, 4],⟨areaIndex (2,4,1),true,(799911/1000000)⟩⟩, ⟨.polynomial 80,[1, 732, 22],⟨areaIndex (4,6,8),true,(376439/1000000)⟩⟩,
    ⟨.polynomial 61,[51, 37, 21, 765, 18],⟨areaIndex (0,3,6),true,(3111/20000)⟩⟩, ⟨.polynomial 62,[766, 15, 17, 38, 19],⟨areaIndex (0,6,8),true,(54711/250000)⟩⟩,
    ⟨.polynomial 86,[17, 0, 39, 14, 724],⟨areaIndex (0,1,6),true,(53803/250000)⟩⟩, ⟨.polynomial 77,[777, 28, 24, 756, 722],⟨areaIndex (0,3,8),true,(152481/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(152481/1000000)⟩, ⟨areaIndex (0,1,6),true,(53803/250000)⟩, ⟨areaIndex (0,6,8),true,(54711/250000)⟩,
    ⟨areaIndex (0,3,6),true,(3111/20000)⟩, ⟨areaIndex (4,6,8),true,(376439/1000000)⟩, ⟨areaIndex (2,4,1),true,(799911/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(2676/15625)⟩, ⟨areaIndex (4,6,8),true,(37197/100000)⟩, ⟨areaIndex (4,5,8),true,(43339/100000)⟩,
    ⟨areaIndex (4,1,8),true,(583823/1000000)⟩, ⟨areaIndex (4,1,6),true,(397551/1000000)⟩, ⟨areaIndex (3,4,8),true,(290859/1000000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 11,[13, 11, 757, 45, 724],⟨areaIndex (3,1,8),true,(398353/1000000)⟩⟩, ⟨.polynomial 66,[25, 10, 771, 0, 726],⟨areaIndex (3,4,1),true,(649661/1000000)⟩⟩,
    ⟨.polynomial 57,[3, 1, 18, 748, 732],⟨areaIndex (1,6,8),true,(292867/1000000)⟩⟩, ⟨.polynomial 87,[8, 749, 37, 1, 725],⟨areaIndex (4,1,6),true,(410047/1000000)⟩⟩,
    ⟨.polynomial 72,[780, 0, 773, 38, 27],⟨areaIndex (2,4,6),true,(215403/1000000)⟩⟩, ⟨.polynomial 23,[781, 741, 6, 758, 17],⟨areaIndex (0,5,6),true,(82727/500000)⟩⟩,
    ⟨.polynomial 24,[9, 742, 0, 752, 29],⟨areaIndex (3,5,6),true,(220003/1000000)⟩⟩, ⟨.polynomial 24,[30, 21, 1, 753, 743],⟨areaIndex (0,3,6),false,(105447/500000)⟩⟩,
    ⟨.polynomial 88,[2, 38, 10, 1, 0],⟨areaIndex (5,6,8),true,(70013/200000)⟩⟩, ⟨.polynomial 89,[32, 30, 778, 745, 3],⟨areaIndex (4,1,6),false,(129649/250000)⟩⟩,
    ⟨.polynomial 50,[779, 1, 4, 14, 31],⟨areaIndex (0,6,8),true,(113383/500000)⟩⟩, ⟨.polynomial 78,[5, 8, 0, 747, 28],⟨areaIndex (0,1,6),true,(48141/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(48141/200000)⟩, ⟨areaIndex (0,6,8),true,(113383/500000)⟩, ⟨areaIndex (4,1,6),false,(129649/250000)⟩,
    ⟨areaIndex (5,6,8),true,(70013/200000)⟩, ⟨areaIndex (0,3,6),false,(105447/500000)⟩, ⟨areaIndex (3,5,6),true,(220003/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(82727/500000)⟩, ⟨areaIndex (2,4,6),true,(215403/1000000)⟩, ⟨areaIndex (4,1,6),true,(410047/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(292867/1000000)⟩, ⟨areaIndex (3,4,1),true,(649661/1000000)⟩, ⟨areaIndex (3,1,8),true,(398353/1000000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 78,[6, 9, 1, 748, 35],⟨areaIndex (5,6,8),true,(418123/1000000)⟩⟩, ⟨.polynomial 78,[36, 30, 2, 749, 7],⟨areaIndex (1,6,8),false,(367201/1000000)⟩⟩,
    ⟨.polynomial 25,[9, 750, 767, 10, 26],⟨areaIndex (4,5,6),true,(353617/1000000)⟩⟩, ⟨.polynomial 90,[10, 2, 768, 19, 36],⟨areaIndex (2,6,8),true,(299059/1000000)⟩⟩,
    ⟨.polynomial 91,[762, 3, 46, 752, 2],⟨areaIndex (3,5,6),true,(111913/500000)⟩⟩, ⟨.polynomial 91,[763, 4, 47, 753, 31],⟨areaIndex (1,6,8),true,(295867/1000000)⟩⟩,
    ⟨.polynomial 91,[32, 4, 764, 5, 754],⟨areaIndex (3,6,8),false,(56559/250000)⟩⟩, ⟨.polynomial 27,[9, 36, 4, 1, 755],⟨areaIndex (4,6,8),false,(243877/500000)⟩⟩,
    ⟨.polynomial 92,[20, 24, 9, 31, 1],⟨areaIndex (0,4,8),true,(68157/125000)⟩⟩, ⟨.polynomial 93,[0, 8, 10, 29, 747],⟨areaIndex (4,6,8),true,(199313/500000)⟩⟩,
    ⟨.polynomial 83,[779, 0, 6, 33, 3],⟨areaIndex (2,4,8),true,(137087/250000)⟩⟩, ⟨.polynomial 83,[780, 1, 7, 34, 743],⟨areaIndex (3,6,8),true,(95393/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(95393/500000)⟩, ⟨areaIndex (2,4,8),true,(137087/250000)⟩, ⟨areaIndex (4,6,8),true,(199313/500000)⟩,
    ⟨areaIndex (0,4,8),true,(68157/125000)⟩, ⟨areaIndex (4,6,8),false,(243877/500000)⟩, ⟨areaIndex (3,6,8),false,(56559/250000)⟩,
    ⟨areaIndex (1,6,8),true,(295867/1000000)⟩, ⟨areaIndex (3,5,6),true,(111913/500000)⟩, ⟨areaIndex (2,6,8),true,(299059/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(353617/1000000)⟩, ⟨areaIndex (1,6,8),false,(367201/1000000)⟩, ⟨areaIndex (5,6,8),true,(418123/1000000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 94,[1, 11, 8, 32, 4],⟨areaIndex (2,5,8),true,(735793/1000000)⟩⟩, ⟨.polynomial 95,[2, 759, 0, 762, 682],⟨areaIndex (4,5,8),true,(441991/1000000)⟩⟩,
    ⟨.polynomial 96,[37, 13, 2, 0, 6],⟨areaIndex (3,5,8),true,(211111/500000)⟩⟩, ⟨.polynomial 97,[38, 761, 0, 764, 730],⟨areaIndex (4,5,8),true,(113353/250000)⟩⟩,
    ⟨.polynomial 32,[756, 797, 16],⟨areaIndex (4,1,6),false,(484761/1000000)⟩⟩, ⟨.polynomial 98,[747, 2, 1],⟨areaIndex (3,4,5),true,(543373/1000000)⟩⟩,
    ⟨.polynomial 99,[13, 3, 11],⟨areaIndex (5,6,8),true,(104953/250000)⟩⟩, ⟨.polynomial 39,[746, 2, 767],⟨areaIndex (4,5,6),false,(97731/250000)⟩⟩,
    ⟨.polynomial 100,[0, 12, 1],⟨areaIndex (4,5,8),false,(229433/500000)⟩⟩, ⟨.polynomial 40,[0, 770, 767],⟨areaIndex (4,5,9),false,(136433/500000)⟩⟩,
    ⟨.polynomial 101,[4, 0],⟨areaIndex (4,5,8),false,(28571/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, true⟩,[8, 0, 746, 745, 744, 743],⟨areaIndex (5,8,9),false,(46319/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(46319/500000)⟩, ⟨areaIndex (4,5,8),false,(28571/62500)⟩, ⟨areaIndex (4,5,9),false,(136433/500000)⟩,
    ⟨areaIndex (4,5,8),false,(229433/500000)⟩, ⟨areaIndex (4,5,6),false,(97731/250000)⟩, ⟨areaIndex (5,6,8),true,(104953/250000)⟩,
    ⟨areaIndex (3,4,5),true,(543373/1000000)⟩, ⟨areaIndex (4,1,6),false,(484761/1000000)⟩, ⟨areaIndex (4,5,8),true,(113353/250000)⟩,
    ⟨areaIndex (3,5,8),true,(211111/500000)⟩, ⟨areaIndex (4,5,8),true,(441991/1000000)⟩, ⟨areaIndex (2,5,8),true,(735793/1000000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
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
  have hb59 := replay_sound hs hx hrel hb58 areaSteps59_checked
  have hb60 := replay_sound hs hx hrel hb59 areaSteps60_checked
  have hb61 := replay_sound hs hx hrel hb60 areaSteps61_checked
  exact false_of_endpoints (l := 770) (u := 0)
    (index := areaIndex (5,8,9)) (low := (93/1000)) (high := (46319/500000)) hb61
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmmppppmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
