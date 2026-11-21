module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppppmmpm

/-! Scalar-area row `rppmmppppmmpm` of the six-contact BIRR proof. -/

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

namespace rppmmppppmmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,3,8),false,(279/2000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (5,1,8) true ((3391848256/6163609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC048 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,3,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,1,8) 7)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.fan (4,1,8) 9)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,0,4,1,9⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,0,5,1,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,0,2,4,5⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨1,0,3,5,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨1,0,4,7,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨1,2,4,7,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,0,2,5,1⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨6,0,3,5,1⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,0,3,5,1⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨9,4,1,7,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.affine (0,3,1,6))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (0,5,1,7))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (2,3,5,6))

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.affine (2,3,5,8))

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.affine (2,5,1,7))

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.affine (3,4,1,8))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (3,1,8,9))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (4,5,8,9))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (4,1,7,8))

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (4,1,8,9))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (4,7,8,9))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (5,1,7,8))

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.quad (0,2,3,8) [6] true)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.quad (0,3,8,9) [6] true)

def clause50 : Clause := [(rel50.index facts true).getD []]

def terms51 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply signed_clause hs terms51 _ (by decide +kernel)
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
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel52 : Relation := (.fan (0,4,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (5,1,9) 7)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨0,3,4,5,7⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨4,5,1,7,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨5,0,2,1,7⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨5,2,1,7,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.affine (0,3,6,7))

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.affine (0,3,6,8))

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.affine (3,4,8,9))

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.affine (3,5,1,7))

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.affine (4,5,1,8))

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.affine (4,5,1,9))

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.affine (5,1,7,9))

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (4,1,9) 7)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨0,3,5,1,8⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨4,3,5,1,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨5,0,3,1,7⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨1,0,3,4,5⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨1,0,5,7,8⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨9,3,5,1,8⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.affine (3,4,5,1))

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.affine (3,4,5,8))

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.affine (3,4,7,9))

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.affine (3,5,7,9))

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (3,5,8,9))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.affine (4,5,7,9))

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨3,0,4,5,1⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨3,0,4,5,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨4,0,5,7,8⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,2,3,8) [6] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,9) [6] true (by decide +kernel),
    clause51_holds p hs,
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[21, 66, 43],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[19, 60, 34],⟨areaIndex (0,1,7),false,(12727/40000)⟩⟩,
    ⟨.polynomial 2,[18, 57, 53],⟨areaIndex (3,5,6),false,(3263/10000)⟩⟩, ⟨.polynomial 3,[18, 58, 46],⟨areaIndex (2,1,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[13, 50, 39],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 5,[10, 43, 33],⟨areaIndex (4,7,8),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 6,[11, 41, 32],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 7,[74, 68, 71, 69, 30],⟨areaIndex (0,1,8),true,(39381/200000)⟩⟩,
    ⟨.polynomial 8,[75, 66, 74, 0, 28],⟨areaIndex (0,1,6),true,(101037/1000000)⟩⟩, ⟨.polynomial 9,[80, 61, 78, 62, 33],⟨areaIndex (2,1,9),true,(299601/1000000)⟩⟩,
    ⟨.polynomial 10,[77, 54, 73, 55, 32],⟨areaIndex (3,1,9),true,(168487/1000000)⟩⟩, ⟨.polynomial 11,[68, 58, 65, 60, 28],⟨areaIndex (3,5,8),true,(186137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(186137/1000000)⟩, ⟨areaIndex (3,1,9),true,(168487/1000000)⟩, ⟨areaIndex (2,1,9),true,(299601/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(101037/1000000)⟩, ⟨areaIndex (0,1,8),true,(39381/200000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(547371/1000000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,1,6),false,(3263/10000)⟩,
    ⟨areaIndex (3,5,6),false,(3263/10000)⟩, ⟨areaIndex (0,1,7),false,(12727/40000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[68, 59, 66, 60, 19],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 12,[69, 60, 67, 61, 30],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩,
    ⟨.polynomial 13,[1, 51, 67, 61, 27],⟨areaIndex (3,4,1),true,(476613/1000000)⟩⟩, ⟨.polynomial 14,[0, 50, 61, 52, 24],⟨areaIndex (4,1,9),true,(65531/200000)⟩⟩,
    ⟨.polynomial 15,[84, 48, 76, 4, 24],⟨areaIndex (0,5,8),true,(21067/100000)⟩⟩, ⟨.polynomial 16,[77, 56, 0, 58, 21],⟨areaIndex (0,4,5),true,(88527/500000)⟩⟩,
    ⟨.polynomial 17,[89, 59, 78, 71, 30],⟨areaIndex (0,4,1),true,(20523/62500)⟩⟩, ⟨.polynomial 18,[86, 56, 0, 5, 29],⟨areaIndex (0,1,8),true,(281143/1000000)⟩⟩,
    ⟨.polynomial 19,[87, 51, 80, 9, 28],⟨areaIndex (0,1,9),true,(50669/250000)⟩⟩, ⟨.polynomial 20,[81, 58, 1, 62, 25],⟨areaIndex (0,4,1),true,(199683/500000)⟩⟩,
    ⟨.polynomial 21,[0, 49, 1, 60, 15],⟨areaIndex (0,1,7),true,(6393/62500)⟩⟩, ⟨.polynomial 22,[76, 50, 13, 61, 16],⟨areaIndex (2,1,7),true,(33763/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(33763/200000)⟩, ⟨areaIndex (0,1,7),true,(6393/62500)⟩, ⟨areaIndex (0,4,1),true,(199683/500000)⟩,
    ⟨areaIndex (0,1,9),true,(50669/250000)⟩, ⟨areaIndex (0,1,8),true,(281143/1000000)⟩, ⟨areaIndex (0,4,1),true,(20523/62500)⟩,
    ⟨areaIndex (0,4,5),true,(88527/500000)⟩, ⟨areaIndex (0,5,8),true,(21067/100000)⟩, ⟨areaIndex (4,1,9),true,(65531/200000)⟩,
    ⟨areaIndex (3,4,1),true,(476613/1000000)⟩, ⟨areaIndex (3,1,8),true,(44673/200000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[9, 51, 13, 62, 17],⟨areaIndex (3,1,7),true,(27401/250000)⟩⟩, ⟨.polynomial 24,[63, 51, 62, 52, 18],⟨areaIndex (1,7,8),true,(133713/1000000)⟩⟩,
    ⟨.polynomial 25,[96, 60, 17, 77, 22],⟨areaIndex (0,5,6),true,(21663/200000)⟩⟩, ⟨.polynomial 26,[93, 61, 0, 70, 24],⟨areaIndex (0,1,6),true,(11039/100000)⟩⟩,
    ⟨.polynomial 26,[94, 62, 1, 71, 27],⟨areaIndex (3,5,6),true,(113209/1000000)⟩⟩, ⟨.polynomial 27,[94, 62, 88, 4, 27],⟨areaIndex (3,5,7),true,(22717/200000)⟩⟩,
    ⟨.polynomial 28,[94, 67, 10, 77, 37],⟨areaIndex (0,4,8),true,(219613/500000)⟩⟩, ⟨.polynomial 28,[95, 68, 11, 78, 50],⟨areaIndex (3,1,8),true,(375021/1000000)⟩⟩,
    ⟨.polynomial 29,[1, 6, 12, 68, 37],⟨areaIndex (0,7,8),true,(187039/1000000)⟩⟩, ⟨.polynomial 30,[2, 58, 0, 68, 27],⟨areaIndex (0,8,9),true,(26601/250000)⟩⟩,
    ⟨.polynomial 31,[81, 66, 2, 73, 39],⟨areaIndex (3,5,8),true,(62203/250000)⟩⟩, ⟨.polynomial 32,[30, 40, 3, 70, 82],⟨areaIndex (1,8,9),false,(259451/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(259451/1000000)⟩, ⟨areaIndex (3,5,8),true,(62203/250000)⟩, ⟨areaIndex (0,8,9),true,(26601/250000)⟩,
    ⟨areaIndex (0,7,8),true,(187039/1000000)⟩, ⟨areaIndex (3,1,8),true,(375021/1000000)⟩, ⟨areaIndex (0,4,8),true,(219613/500000)⟩,
    ⟨areaIndex (3,5,7),true,(22717/200000)⟩, ⟨areaIndex (3,5,6),true,(113209/1000000)⟩, ⟨areaIndex (0,1,6),true,(11039/100000)⟩,
    ⟨areaIndex (0,5,6),true,(21663/200000)⟩, ⟨areaIndex (1,7,8),true,(133713/1000000)⟩, ⟨areaIndex (3,1,7),true,(27401/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[73, 61, 71, 10, 30],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 34,[21, 66, 72, 68, 1],⟨areaIndex (4,5,9),true,(108727/500000)⟩⟩,
    ⟨.polynomial 35,[22, 63, 73, 65, 2],⟨areaIndex (4,7,9),true,(150783/1000000)⟩⟩, ⟨.polynomial 36,[105, 11, 82],⟨areaIndex (0,3,1),true,(29639/100000)⟩⟩,
    ⟨.polynomial 37,[99, 17, 73],⟨areaIndex (0,5,1),true,(9009/31250)⟩⟩, ⟨.polynomial 38,[96, 92, 12],⟨areaIndex (2,3,5),true,(299209/1000000)⟩⟩,
    ⟨.polynomial 39,[0, 56, 7],⟨areaIndex (2,5,8),true,(408521/1000000)⟩⟩, ⟨.polynomial 40,[93, 19, 76],⟨areaIndex (2,5,1),true,(70963/200000)⟩⟩,
    ⟨.polynomial 41,[53, 12, 81],⟨areaIndex (3,4,1),true,(18419/25000)⟩⟩, ⟨.polynomial 41,[55, 54, 82],⟨areaIndex (3,1,8),false,(117571/200000)⟩⟩,
    ⟨.polynomial 42,[14, 41, 9],⟨areaIndex (3,1,9),true,(36939/100000)⟩⟩, ⟨.polynomial 43,[9, 82, 76],⟨areaIndex (4,5,8),true,(201727/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(201727/500000)⟩, ⟨areaIndex (3,1,9),true,(36939/100000)⟩, ⟨areaIndex (3,1,8),false,(117571/200000)⟩,
    ⟨areaIndex (3,4,1),true,(18419/25000)⟩, ⟨areaIndex (2,5,1),true,(70963/200000)⟩, ⟨areaIndex (2,5,8),true,(408521/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(299209/1000000)⟩, ⟨areaIndex (0,5,1),true,(9009/31250)⟩, ⟨areaIndex (0,3,1),true,(29639/100000)⟩,
    ⟨areaIndex (4,7,9),true,(150783/1000000)⟩, ⟨areaIndex (4,5,9),true,(108727/500000)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 44,[86, 53, 22],⟨areaIndex (4,7,8),false,(253329/500000)⟩⟩, ⟨.polynomial 45,[54, 84, 12],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 46,[11, 85, 75],⟨areaIndex (4,7,8),true,(336783/1000000)⟩⟩, ⟨.polynomial 47,[84, 81, 25],⟨areaIndex (5,1,8),true,(319713/1000000)⟩⟩,
    ⟨.polynomial 48,[66],⟨areaIndex (0,2,8),true,(619/2000)⟩⟩, ⟨.polynomial 49,[62],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 50,[49],⟨areaIndex (0,3,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[15, 33, 35, 58, 57, 56, 55],⟨areaIndex (0,1,9),true,(317543/1000000)⟩⟩,
    ⟨.polynomial 51,[1, 22],⟨areaIndex (0,4,9),true,(49097/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[67, 11, 60, 59, 58, 57],⟨areaIndex (3,1,9),false,(295979/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[28, 98, 88, 61, 60, 59, 58],⟨areaIndex (5,7,9),true,(49307/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[27, 64, 62, 61, 60, 59],⟨areaIndex (1,8,9),false,(7221/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(7221/31250)⟩, ⟨areaIndex (5,7,9),true,(49307/500000)⟩, ⟨areaIndex (3,1,9),false,(295979/500000)⟩,
    ⟨areaIndex (0,4,9),true,(49097/200000)⟩, ⟨areaIndex (0,1,9),true,(317543/1000000)⟩, ⟨areaIndex (0,3,9),true,(302739/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(411739/1000000)⟩, ⟨areaIndex (0,2,8),true,(619/2000)⟩, ⟨areaIndex (5,1,8),true,(319713/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(336783/1000000)⟩, ⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,7,8),false,(253329/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 52,[3, 26, 95],⟨areaIndex (0,4,8),true,(444889/1000000)⟩⟩, ⟨.polynomial 53,[94, 2, 88],⟨areaIndex (5,1,9),true,(142307/500000)⟩⟩,
    ⟨.polynomial 54,[8, 121, 127, 44, 84],⟨areaIndex (0,4,7),true,(142353/1000000)⟩⟩, ⟨.polynomial 7,[23, 2, 127, 41, 86],⟨areaIndex (0,1,8),true,(307703/1000000)⟩⟩,
    ⟨.polynomial 55,[129, 3, 128, 1, 87],⟨areaIndex (0,7,8),true,(25903/125000)⟩⟩, ⟨.polynomial 8,[25, 123, 131, 1, 85],⟨areaIndex (0,1,6),true,(128253/1000000)⟩⟩,
    ⟨.polynomial 56,[132, 1, 131, 124, 86],⟨areaIndex (0,6,7),true,(25807/250000)⟩⟩, ⟨.polynomial 57,[138, 24, 14, 23, 78],⟨areaIndex (0,2,5),true,(31883/200000)⟩⟩,
    ⟨.polynomial 58,[134, 36, 132, 111, 89],⟨areaIndex (3,6,8),true,(377/3125)⟩⟩, ⟨.polynomial 14,[24, 104, 115, 106, 78],⟨areaIndex (4,1,9),true,(400471/1000000)⟩⟩,
    ⟨.polynomial 59,[111, 19, 22, 108, 75],⟨areaIndex (4,5,7),true,(9387/100000)⟩⟩, ⟨.polynomial 60,[3, 104, 130, 27, 89],⟨areaIndex (2,5,7),true,(47427/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(47427/500000)⟩, ⟨areaIndex (4,5,7),true,(9387/100000)⟩, ⟨areaIndex (4,1,9),true,(400471/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(377/3125)⟩, ⟨areaIndex (0,2,5),true,(31883/200000)⟩, ⟨areaIndex (0,6,7),true,(25807/250000)⟩,
    ⟨areaIndex (0,1,6),true,(128253/1000000)⟩, ⟨areaIndex (0,7,8),true,(25903/125000)⟩, ⟨areaIndex (0,1,8),true,(307703/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(142353/1000000)⟩, ⟨areaIndex (5,1,9),true,(142307/500000)⟩, ⟨areaIndex (0,4,8),true,(444889/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 61,[0, 20, 29, 105, 84],⟨areaIndex (5,7,8),true,(55453/500000)⟩⟩, ⟨.polynomial 18,[33, 110, 51, 41, 83],⟨areaIndex (0,1,8),true,(187167/500000)⟩⟩,
    ⟨.polynomial 20,[33, 111, 0, 115, 78],⟨areaIndex (0,4,1),true,(106707/250000)⟩⟩, ⟨.polynomial 21,[0, 102, 19, 113, 25],⟨areaIndex (0,1,7),true,(34631/250000)⟩⟩,
    ⟨.polynomial 23,[31, 103, 29, 114, 26],⟨areaIndex (3,1,7),true,(4117/20000)⟩⟩, ⟨.polynomial 24,[115, 40, 114, 104, 27],⟨areaIndex (1,7,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 27,[143, 111, 137, 1, 76],⟨areaIndex (3,5,7),true,(141717/1000000)⟩⟩, ⟨.polynomial 28,[143, 116, 5, 126, 33],⟨areaIndex (0,4,8),true,(253519/500000)⟩⟩,
    ⟨.polynomial 28,[144, 117, 6, 127, 99],⟨areaIndex (3,1,8),true,(20543/50000)⟩⟩, ⟨.polynomial 62,[1, 29, 7, 33, 86],⟨areaIndex (0,5,8),true,(213489/500000)⟩⟩,
    ⟨.polynomial 29,[2, 4, 8, 31, 87],⟨areaIndex (0,7,8),true,(279289/1000000)⟩⟩, ⟨.polynomial 31,[130, 31, 2, 35, 88],⟨areaIndex (3,5,8),true,(347659/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(347659/1000000)⟩, ⟨areaIndex (0,7,8),true,(279289/1000000)⟩, ⟨areaIndex (0,5,8),true,(213489/500000)⟩,
    ⟨areaIndex (3,1,8),true,(20543/50000)⟩, ⟨areaIndex (0,4,8),true,(253519/500000)⟩, ⟨areaIndex (3,5,7),true,(141717/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(155321/1000000)⟩, ⟨areaIndex (3,1,7),true,(4117/20000)⟩, ⟨areaIndex (0,1,7),true,(34631/250000)⟩,
    ⟨areaIndex (0,4,1),true,(106707/250000)⟩, ⟨areaIndex (0,1,8),true,(187167/500000)⟩, ⟨areaIndex (5,7,8),true,(55453/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 32,[131, 47, 3, 119, 89],⟨areaIndex (3,8,9),true,(52801/500000)⟩⟩, ⟨.polynomial 63,[122, 114, 120, 33, 25],⟨areaIndex (4,5,8),true,(407991/1000000)⟩⟩,
    ⟨.polynomial 33,[123, 111, 121, 8, 37],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 34,[17, 116, 122, 25, 27],⟨areaIndex (4,5,9),true,(275727/1000000)⟩⟩,
    ⟨.polynomial 36,[154, 22, 131],⟨areaIndex (0,3,1),true,(314253/1000000)⟩⟩, ⟨.polynomial 64,[155, 22, 131],⟨areaIndex (0,3,7),true,(72307/250000)⟩⟩,
    ⟨.polynomial 65,[156, 148, 21],⟨areaIndex (0,3,8),true,(3833/12500)⟩⟩, ⟨.polynomial 37,[150, 15, 124],⟨areaIndex (0,5,1),true,(81131/250000)⟩⟩,
    ⟨.polynomial 41,[101, 11, 129],⟨areaIndex (3,4,1),true,(772599/1000000)⟩⟩, ⟨.polynomial 66,[139, 8, 128],⟨areaIndex (3,4,8),true,(145801/500000)⟩⟩,
    ⟨.polynomial 67,[15, 17, 127],⟨areaIndex (3,5,1),true,(440567/1000000)⟩⟩, ⟨.polynomial 42,[37, 90, 8],⟨areaIndex (3,1,8),false,(291161/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,1,8),false,(291161/500000)⟩, ⟨areaIndex (3,5,1),true,(440567/1000000)⟩, ⟨areaIndex (3,4,8),true,(145801/500000)⟩,
    ⟨areaIndex (3,4,1),true,(772599/1000000)⟩, ⟨areaIndex (0,5,1),true,(81131/250000)⟩, ⟨areaIndex (0,3,8),true,(3833/12500)⟩,
    ⟨areaIndex (0,3,7),true,(72307/250000)⟩, ⟨areaIndex (0,3,1),true,(314253/1000000)⟩, ⟨areaIndex (4,5,9),true,(275727/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(155897/1000000)⟩, ⟨areaIndex (4,5,8),true,(407991/1000000)⟩, ⟨areaIndex (3,8,9),true,(52801/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 42,[15, 91, 9],⟨areaIndex (3,1,9),true,(26281/62500)⟩⟩, ⟨.polynomial 68,[103, 11, 102],⟨areaIndex (5,1,8),false,(255271/500000)⟩⟩,
    ⟨.polynomial 69,[104, 48, 36],⟨areaIndex (4,5,9),false,(40029/100000)⟩⟩, ⟨.polynomial 69,[105, 11, 49],⟨areaIndex (5,1,9),false,(409177/1000000)⟩⟩,
    ⟨.polynomial 43,[12, 135, 129],⟨areaIndex (4,5,8),true,(461727/1000000)⟩⟩, ⟨.polynomial 45,[106, 136, 14],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩,
    ⟨.polynomial 47,[135, 29, 24],⟨areaIndex (5,1,8),true,(359227/1000000)⟩⟩, ⟨.polynomial 70,[136, 3, 130],⟨areaIndex (5,7,9),false,(223177/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[114, 8, 107, 106, 105, 104],⟨areaIndex (3,1,9),false,(590449/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[26, 34, 32, 108, 107, 106, 105],⟨areaIndex (5,7,9),true,(22313/200000)⟩⟩,
    ⟨.polynomial 71,[4, 144, 133],⟨areaIndex (4,7,9),false,(149237/500000)⟩⟩, ⟨.polynomial 53,[140, 1, 134],⟨areaIndex (5,1,9),true,(59513/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(59513/200000)⟩, ⟨areaIndex (4,7,9),false,(149237/500000)⟩, ⟨areaIndex (5,7,9),true,(22313/200000)⟩,
    ⟨areaIndex (3,1,9),false,(590449/1000000)⟩, ⟨areaIndex (5,7,9),false,(223177/1000000)⟩, ⟨areaIndex (5,1,8),true,(359227/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,5,8),true,(461727/1000000)⟩, ⟨areaIndex (5,1,9),false,(409177/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(40029/100000)⟩, ⟨areaIndex (5,1,8),false,(255271/500000)⟩, ⟨areaIndex (3,1,9),true,(26281/62500)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 72,[19, 26, 17, 16, 130],⟨areaIndex (0,1,8),true,(47421/125000)⟩⟩, ⟨.polynomial 8,[20, 167, 175, 0, 129],⟨areaIndex (0,1,6),true,(7363/50000)⟩⟩,
    ⟨.polynomial 56,[176, 27, 20, 168, 130],⟨areaIndex (0,6,7),true,(1207/10000)⟩⟩, ⟨.polynomial 73,[22, 17, 20, 18, 15],⟨areaIndex (0,3,4),true,(2821/5000)⟩⟩,
    ⟨.polynomial 73,[23, 18, 21, 19, 135],⟨areaIndex (3,1,8),true,(415543/1000000)⟩⟩, ⟨.polynomial 74,[24, 29, 22, 18, 17],⟨areaIndex (0,3,5),true,(41961/100000)⟩⟩,
    ⟨.polynomial 58,[180, 1, 23, 157, 135],⟨areaIndex (3,6,8),true,(133213/1000000)⟩⟩, ⟨.polynomial 75,[22, 14, 21, 156, 120],⟨areaIndex (3,4,5),true,(523403/1000000)⟩⟩,
    ⟨.polynomial 14,[23, 151, 162, 153, 125],⟨areaIndex (4,1,9),true,(205251/500000)⟩⟩, ⟨.polynomial 76,[3, 150, 176, 22, 135],⟨areaIndex (3,5,7),true,(39667/250000)⟩⟩,
    ⟨.polynomial 15,[4, 15, 26, 34, 126],⟨areaIndex (0,5,8),true,(85571/200000)⟩⟩, ⟨.polynomial 16,[27, 18, 0, 160, 21],⟨areaIndex (0,4,5),true,(46429/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(46429/125000)⟩, ⟨areaIndex (0,5,8),true,(85571/200000)⟩, ⟨areaIndex (3,5,7),true,(39667/250000)⟩,
    ⟨areaIndex (4,1,9),true,(205251/500000)⟩, ⟨areaIndex (3,4,5),true,(523403/1000000)⟩, ⟨areaIndex (3,6,8),true,(133213/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(41961/100000)⟩, ⟨areaIndex (3,1,8),true,(415543/1000000)⟩, ⟨areaIndex (0,3,4),true,(2821/5000)⟩,
    ⟨areaIndex (0,6,7),true,(1207/10000)⟩, ⟨areaIndex (0,1,6),true,(7363/50000)⟩, ⟨areaIndex (0,1,8),true,(47421/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 77,[31, 161, 28, 27, 128],⟨areaIndex (0,4,1),true,(113617/250000)⟩⟩, ⟨.polynomial 18,[32, 158, 0, 8, 131],⟨areaIndex (0,1,8),true,(428543/1000000)⟩⟩,
    ⟨.polynomial 78,[30, 44, 0, 155, 24],⟨areaIndex (0,1,7),true,(22099/125000)⟩⟩, ⟨.polynomial 79,[28, 160, 10, 164, 133],⟨areaIndex (5,1,8),true,(9067/25000)⟩⟩,
    ⟨.polynomial 23,[31, 151, 27, 162, 22],⟨areaIndex (3,1,7),true,(229027/1000000)⟩⟩, ⟨.polynomial 24,[163, 38, 162, 152, 23],⟨areaIndex (1,7,8),true,(81573/500000)⟩⟩,
    ⟨.polynomial 28,[35, 163, 4, 32, 145],⟨areaIndex (3,1,8),true,(465593/1000000)⟩⟩, ⟨.polynomial 31,[33, 3, 0, 26, 132],⟨areaIndex (3,5,8),true,(437343/1000000)⟩⟩,
    ⟨.polynomial 80,[34, 157, 0, 163, 123],⟨areaIndex (4,5,8),true,(463499/1000000)⟩⟩, ⟨.polynomial 32,[35, 42, 2, 164, 134],⟨areaIndex (3,8,9),true,(12103/100000)⟩⟩,
    ⟨.polynomial 32,[125, 135, 3, 165, 36],⟨areaIndex (1,8,9),false,(27419/125000)⟩⟩, ⟨.polynomial 81,[126, 24, 177, 156, 166],⟨areaIndex (3,7,9),false,(37641/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(37641/100000)⟩, ⟨areaIndex (1,8,9),false,(27419/125000)⟩, ⟨areaIndex (3,8,9),true,(12103/100000)⟩,
    ⟨areaIndex (4,5,8),true,(463499/1000000)⟩, ⟨areaIndex (3,5,8),true,(437343/1000000)⟩, ⟨areaIndex (3,1,8),true,(465593/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(81573/500000)⟩, ⟨areaIndex (3,1,7),true,(229027/1000000)⟩, ⟨areaIndex (5,1,8),true,(9067/25000)⟩,
    ⟨areaIndex (0,1,7),true,(22099/125000)⟩, ⟨areaIndex (0,1,8),true,(428543/1000000)⟩, ⟨areaIndex (0,4,1),true,(113617/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 82,[35, 161, 2, 24, 1],⟨areaIndex (3,5,9),true,(68493/200000)⟩⟩, ⟨.polynomial 34,[16, 162, 168, 25, 2],⟨areaIndex (4,5,9),true,(300203/1000000)⟩⟩,
    ⟨.polynomial 34,[17, 163, 169, 26, 35],⟨areaIndex (1,8,9),true,(82253/500000)⟩⟩, ⟨.polynomial 36,[201, 25, 178],⟨areaIndex (0,3,1),true,(16663/50000)⟩⟩,
    ⟨.polynomial 64,[202, 25, 178],⟨areaIndex (0,3,7),true,(3067/10000)⟩⟩, ⟨.polynomial 65,[203, 195, 22],⟨areaIndex (0,3,8),true,(319213/1000000)⟩⟩,
    ⟨.polynomial 37,[197, 15, 171],⟨areaIndex (0,5,1),true,(45349/125000)⟩⟩, ⟨.polynomial 83,[23, 149, 145],⟨areaIndex (3,5,1),false,(611353/1000000)⟩⟩,
    ⟨.polynomial 84,[149, 12, 11],⟨areaIndex (3,4,5),true,(568581/1000000)⟩⟩, ⟨.polynomial 85,[187, 9, 34],⟨areaIndex (3,4,7),false,(145471/250000)⟩⟩,
    ⟨.polynomial 66,[188, 12, 177],⟨areaIndex (3,4,8),true,(30703/100000)⟩⟩, ⟨.polynomial 67,[25, 18, 176],⟨areaIndex (3,5,1),true,(96139/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(96139/200000)⟩, ⟨areaIndex (3,4,8),true,(30703/100000)⟩, ⟨areaIndex (3,4,7),false,(145471/250000)⟩,
    ⟨areaIndex (3,4,5),true,(568581/1000000)⟩, ⟨areaIndex (3,5,1),false,(611353/1000000)⟩, ⟨areaIndex (0,5,1),true,(45349/125000)⟩,
    ⟨areaIndex (0,3,8),true,(319213/1000000)⟩, ⟨areaIndex (0,3,7),true,(3067/10000)⟩, ⟨areaIndex (0,3,1),true,(16663/50000)⟩,
    ⟨areaIndex (1,8,9),true,(82253/500000)⟩, ⟨areaIndex (4,5,9),true,(300203/1000000)⟩, ⟨areaIndex (3,5,9),true,(68493/200000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 86,[11, 12, 40],⟨areaIndex (3,5,7),false,(128561/500000)⟩⟩, ⟨.polynomial 86,[27, 13, 41],⟨areaIndex (3,5,9),false,(440919/1000000)⟩⟩,
    ⟨.polynomial 86,[28, 13, 14],⟨areaIndex (5,7,9),true,(124723/1000000)⟩⟩, ⟨.polynomial 87,[1, 142, 176],⟨areaIndex (3,5,8),false,(24709/50000)⟩⟩,
    ⟨.polynomial 42,[43, 143, 13],⟨areaIndex (3,1,8),false,(143051/250000)⟩⟩, ⟨.polynomial 68,[155, 20, 154],⟨areaIndex (5,1,8),false,(227517/500000)⟩⟩,
    ⟨.polynomial 69,[16, 48, 42],⟨areaIndex (4,5,1),true,(56647/500000)⟩⟩, ⟨.polynomial 88,[17, 44, 4],⟨areaIndex (4,5,7),true,(31613/250000)⟩⟩,
    ⟨.polynomial 43,[18, 187, 181],⟨areaIndex (4,5,8),true,(486203/1000000)⟩⟩, ⟨.polynomial 47,[186, 3, 27],⟨areaIndex (5,7,8),false,(24861/125000)⟩⟩,
    ⟨.polynomial 54,[42, 213, 17, 34, 176],⟨areaIndex (0,4,7),true,(270111/1000000)⟩⟩, ⟨.polynomial 89,[43, 11, 19, 14, 165],⟨areaIndex (0,3,5),true,(485147/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(485147/1000000)⟩, ⟨areaIndex (0,4,7),true,(270111/1000000)⟩, ⟨areaIndex (5,7,8),false,(24861/125000)⟩,
    ⟨areaIndex (4,5,8),true,(486203/1000000)⟩, ⟨areaIndex (4,5,7),true,(31613/250000)⟩, ⟨areaIndex (4,5,1),true,(56647/500000)⟩,
    ⟨areaIndex (5,1,8),false,(227517/500000)⟩, ⟨areaIndex (3,1,8),false,(143051/250000)⟩, ⟨areaIndex (3,5,8),false,(24709/50000)⟩,
    ⟨areaIndex (5,7,9),true,(124723/1000000)⟩, ⟨areaIndex (3,5,9),false,(440919/1000000)⟩, ⟨areaIndex (3,5,7),false,(128561/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 90,[0, 13, 18, 15, 8],⟨areaIndex (0,3,4),true,(668689/1000000)⟩⟩, ⟨.polynomial 74,[21, 29, 19, 13, 8],⟨areaIndex (0,3,5),true,(261439/500000)⟩⟩,
    ⟨.polynomial 74,[22, 30, 20, 14, 180],⟨areaIndex (3,1,8),true,(242851/500000)⟩⟩, ⟨.polynomial 91,[18, 0, 16, 15, 169],⟨areaIndex (3,5,8),true,(223121/500000)⟩⟩,
    ⟨.polynomial 91,[170, 12, 17, 16, 1],⟨areaIndex (3,4,5),false,(132461/200000)⟩⟩, ⟨.polynomial 92,[4, 9, 6, 20, 19],⟨areaIndex (0,4,5),true,(409251/1000000)⟩⟩,
    ⟨.polynomial 93,[5, 9, 0, 19, 1],⟨areaIndex (0,4,8),true,(680609/1000000)⟩⟩, ⟨.polynomial 93,[6, 10, 1, 20, 182],⟨areaIndex (3,4,5),true,(621353/1000000)⟩⟩,
    ⟨.polynomial 93,[183, 3, 7, 11, 21],⟨areaIndex (0,4,5),false,(506013/1000000)⟩⟩, ⟨.polynomial 94,[10, 12, 2, 13, 0],⟨areaIndex (4,7,8),true,(429619/1000000)⟩⟩,
    ⟨.polynomial 59,[15, 0, 13, 204, 171],⟨areaIndex (4,5,7),true,(5121/40000)⟩⟩, ⟨.polynomial 95,[9, 16, 28, 3, 2],⟨areaIndex (3,5,1),true,(140639/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(140639/250000)⟩, ⟨areaIndex (4,5,7),true,(5121/40000)⟩, ⟨areaIndex (4,7,8),true,(429619/1000000)⟩,
    ⟨areaIndex (0,4,5),false,(506013/1000000)⟩, ⟨areaIndex (3,4,5),true,(621353/1000000)⟩, ⟨areaIndex (0,4,8),true,(680609/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(409251/1000000)⟩, ⟨areaIndex (3,4,5),false,(132461/200000)⟩, ⟨areaIndex (3,5,8),true,(223121/500000)⟩,
    ⟨areaIndex (3,1,8),true,(242851/500000)⟩, ⟨areaIndex (0,3,5),true,(261439/500000)⟩, ⟨areaIndex (0,3,4),true,(668689/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 95,[3, 28, 10, 17, 4],⟨areaIndex (0,5,1),false,(402531/1000000)⟩⟩, ⟨.polynomial 96,[11, 2, 228, 5, 24],⟨areaIndex (0,4,5),true,(485089/1000000)⟩⟩,
    ⟨.polynomial 97,[12, 17, 0, 10, 9],⟨areaIndex (0,5,8),true,(710687/1000000)⟩⟩, ⟨.polynomial 76,[13, 204, 230, 3, 2],⟨areaIndex (3,5,7),true,(31347/125000)⟩⟩,
    ⟨.polynomial 76,[3, 27, 231, 4, 205],⟨areaIndex (0,3,5),false,(550343/1000000)⟩⟩, ⟨.polynomial 76,[4, 28, 15, 206, 5],⟨areaIndex (0,5,7),false,(97541/1000000)⟩⟩,
    ⟨.polynomial 98,[1, 20, 0, 26, 2],⟨areaIndex (0,5,8),false,(628687/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(628687/1000000)⟩, ⟨areaIndex (0,5,7),false,(97541/1000000)⟩, ⟨areaIndex (0,3,5),false,(550343/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(31347/125000)⟩, ⟨areaIndex (0,5,8),true,(710687/1000000)⟩, ⟨areaIndex (0,4,5),true,(485089/1000000)⟩,
    ⟨areaIndex (0,5,1),false,(402531/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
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
  exact false_of_endpoints (l := 4) (u := 0)
    (index := areaIndex (0,5,8)) (low := (710687/1000000)) (high := (628687/1000000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmmppppmmpm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
