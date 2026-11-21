module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpppppmpm

/-! Scalar-area row `rppmpppppmpm` of the six-contact BIRR proof. -/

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

namespace rppmpppppmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩,
    ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩,
    ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(279/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,8),true,(279/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,1),true,(279/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,4,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,5,9) 7)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,4,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,5,8) 7)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (4,5,8) 9)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.fan (4,1,8) 7)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.fan (4,1,8) 9)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,3,5,1,7⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨2,3,5,1,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨2,4,1,6,7⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨5,2,3,7,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,2,4,7,8⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨1,2,4,7,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨8,0,4,1,6⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,3,4,1,7⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨9,4,1,7,8⟩)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.affine (0,3,5,6))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (0,3,1,6))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (2,3,5,6))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (2,3,1,6))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (2,4,5,7))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (2,4,8,9))

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.affine (2,5,7,9))

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.affine (3,4,1,8))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (3,1,8,9))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (4,5,1,8))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (4,5,8,9))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (4,1,7,8))

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.affine (4,1,8,9))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (4,6,8,9))

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.affine (4,7,8,9))

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.affine (5,1,7,8))

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.affine (5,6,7,8))

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.quad (0,3,8,9) [6] true)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (0,5,9) 7)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.fan (2,4,8) 9)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.fan (4,6,8) 9)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨2,4,5,6,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨2,4,5,6,9⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨3,0,4,1,6⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨3,0,1,6,9⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨1,0,4,7,9⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨1,3,4,5,9⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.affine (0,3,4,6))

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.affine (0,3,6,8))

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.affine (0,3,6,9))

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.affine (0,4,1,7))

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.affine (0,5,7,8))

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.affine (3,4,8,9))

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.affine (3,5,7,8))

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.affine (4,5,1,9))

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.affine (0,3,8,9))

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.affine (0,4,1,8))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.affine (0,4,8,9))

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.affine (2,3,8,9))

def clause96 : Clause := [(rel96.index facts false).getD []]

def terms97 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply signed_clause hs terms97 _ (by decide +kernel)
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
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel98 : Relation := (.fan (0,4,8) 9)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨2,3,4,6,7⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨8,4,5,1,9⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.affine (2,5,7,8))

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (2,5,8,9))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (3,5,7,9))

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.affine (3,5,8,9))

def clause110 : Clause := [(rel110.index facts true).getD []]

def rel111 : Relation := (.affine (3,7,8,9))

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.affine (5,1,7,9))

def clause112 : Clause := [(rel112.index facts false).getD []]

def rel113 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause114 : Clause := [(rel114.index facts true).getD []]

def rel115 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause117 : Clause := [(rel117.index facts true).getD []]

def rel118 : Relation := (.plucker ⟨8,3,1,7,9⟩)

def clause118 : Clause := [(rel118.index facts false).getD []]

def rel119 : Relation := (.affine (0,3,1,8))

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.affine (0,4,5,7))

def clause120 : Clause := [(rel120.index facts true).getD []]

def rel121 : Relation := (.affine (2,4,6,7))

def clause121 : Clause := [(rel121.index facts false).getD []]

def rel122 : Relation := (.affine (2,5,6,8))

def clause122 : Clause := [(rel122.index facts true).getD []]

def rel123 : Relation := (.affine (2,6,7,8))

def clause123 : Clause := [(rel123.index facts false).getD []]

def rel124 : Relation := (.affine (3,5,1,8))

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.affine (3,1,7,8))

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.affine (4,5,1,7))

def clause126 : Clause := [(rel126.index facts true).getD []]

def rel127 : Relation := (.affine (4,1,7,9))

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.fan (2,5,8) 7)

def clause128 : Clause := [(rel128.index facts false).getD []]

def rel129 : Relation := (.fan (4,1,9) 7)

def clause129 : Clause := [(rel129.index facts true).getD []]

def rel130 : Relation := (.plucker ⟨2,4,6,7,8⟩)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.plucker ⟨3,1,6,7,8⟩)

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause132 : Clause := [(rel132.index facts false).getD []]

def rel133 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.plucker ⟨4,5,1,7,9⟩)

def clause135 : Clause := [(rel135.index facts true).getD []]

def rel136 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.plucker ⟨5,2,3,6,9⟩)

def clause137 : Clause := [(rel137.index facts true).getD []]

def rel138 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause138 : Clause := [(rel138.index facts false).getD []]

def rel139 : Relation := (.plucker ⟨5,2,7,8,9⟩)

def clause139 : Clause := [(rel139.index facts false).getD []]

def rel140 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause140 : Clause := [(rel140.index facts false).getD []]

def rel141 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.plucker ⟨7,2,3,4,6⟩)

def clause142 : Clause := [(rel142.index facts false).getD []]

def rel143 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause144 : Clause := [(rel144.index facts true).getD []]

def rel145 : Relation := (.plucker ⟨7,2,4,5,6⟩)

def clause145 : Clause := [(rel145.index facts false).getD []]

def rel146 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause146 : Clause := [(rel146.index facts true).getD []]

def rel147 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause147 : Clause := [(rel147.index facts false).getD []]

def rel148 : Relation := (.plucker ⟨7,3,4,5,6⟩)

def clause148 : Clause := [(rel148.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,9) [6] true (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    clause97_holds p hs,
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 true (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 false (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 true (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel),
    equation_clause hs rel118 false (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 true (by decide) (by decide +kernel),
    equation_clause hs rel121 false (by decide) (by decide +kernel),
    equation_clause hs rel122 true (by decide) (by decide +kernel),
    equation_clause hs rel123 false (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 true (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 false (by decide) (by decide +kernel),
    equation_clause hs rel129 true (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 false (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 true (by decide) (by decide +kernel),
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 true (by decide) (by decide +kernel),
    equation_clause hs rel138 false (by decide) (by decide +kernel),
    equation_clause hs rel139 false (by decide) (by decide +kernel),
    equation_clause hs rel140 false (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 false (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 true (by decide) (by decide +kernel),
    equation_clause hs rel145 false (by decide) (by decide +kernel),
    equation_clause hs rel146 true (by decide) (by decide +kernel),
    equation_clause hs rel147 false (by decide) (by decide +kernel),
    equation_clause hs rel148 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[21, 74, 68],⟨areaIndex (3,6,8),false,(126023/500000)⟩⟩, ⟨.polynomial 1,[18, 57, 43],⟨areaIndex (2,4,7),false,(7103/10000)⟩⟩,
    ⟨.polynomial 2,[15, 58, 32],⟨areaIndex (2,7,9),false,(605573/1000000)⟩⟩, ⟨.polynomial 3,[15, 48, 45],⟨areaIndex (3,4,7),false,(334769/500000)⟩⟩,
    ⟨.polynomial 4,[14, 51, 41],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 5,[14, 50, 36],⟨areaIndex (3,7,8),false,(201267/500000)⟩⟩,
    ⟨.polynomial 6,[11, 43, 35],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 7,[11, 48, 35],⟨areaIndex (4,7,8),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 8,[12, 45, 34],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 9,[84, 78, 81, 80, 32],⟨areaIndex (0,1,8),true,(39381/200000)⟩⟩,
    ⟨.polynomial 10,[85, 78, 84, 0, 31],⟨areaIndex (0,1,6),true,(101037/1000000)⟩⟩, ⟨.polynomial 11,[76, 67, 74, 68, 29],⟨areaIndex (2,1,7),true,(6331/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(6331/62500)⟩, ⟨areaIndex (0,1,6),true,(101037/1000000)⟩, ⟨areaIndex (0,1,8),true,(39381/200000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,7,8),false,(547371/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (3,7,8),false,(201267/500000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,4,7),false,(334769/500000)⟩,
    ⟨areaIndex (2,7,9),false,(605573/1000000)⟩, ⟨areaIndex (2,4,7),false,(7103/10000)⟩, ⟨areaIndex (3,6,8),false,(126023/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[77, 66, 73, 69, 30],⟨areaIndex (2,1,9),true,(394837/1000000)⟩⟩, ⟨.polynomial 13,[79, 64, 75, 67, 27],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩,
    ⟨.polynomial 14,[73, 67, 72, 2, 12],⟨areaIndex (2,1,6),true,(1627/15625)⟩⟩, ⟨.polynomial 15,[71, 67, 69, 68, 12],⟨areaIndex (2,5,6),true,(60431/500000)⟩⟩,
    ⟨.polynomial 16,[81, 64, 78, 66, 35],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩, ⟨.polynomial 17,[80, 65, 79, 66, 11],⟨areaIndex (2,3,4),true,(214863/1000000)⟩⟩,
    ⟨.polynomial 17,[81, 66, 80, 67, 37],⟨areaIndex (3,7,8),true,(186137/1000000)⟩⟩, ⟨.polynomial 18,[1, 59, 78, 67, 34],⟨areaIndex (3,4,1),true,(527103/1000000)⟩⟩,
    ⟨.polynomial 19,[2, 59, 78, 68, 35],⟨areaIndex (3,4,6),true,(2064/15625)⟩⟩, ⟨.polynomial 20,[81, 61, 36, 27, 37],⟨areaIndex (4,5,8),true,(182377/500000)⟩⟩,
    ⟨.polynomial 21,[2, 59, 69, 62, 32],⟨areaIndex (4,1,9),true,(341787/1000000)⟩⟩, ⟨.polynomial 22,[89, 53, 77, 68, 31],⟨areaIndex (2,5,7),true,(19859/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19859/125000)⟩, ⟨areaIndex (4,1,9),true,(341787/1000000)⟩, ⟨areaIndex (4,5,8),true,(182377/500000)⟩,
    ⟨areaIndex (3,4,6),true,(2064/15625)⟩, ⟨areaIndex (3,4,1),true,(527103/1000000)⟩, ⟨areaIndex (3,7,8),true,(186137/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(214863/1000000)⟩, ⟨areaIndex (3,1,8),true,(44673/200000)⟩, ⟨areaIndex (2,5,6),true,(60431/500000)⟩,
    ⟨areaIndex (2,1,6),true,(1627/15625)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (2,1,9),true,(394837/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[84, 55, 0, 2, 38],⟨areaIndex (4,5,7),true,(136663/1000000)⟩⟩, ⟨.polynomial 24,[100, 65, 96, 8, 36],⟨areaIndex (0,1,8),true,(26953/100000)⟩⟩,
    ⟨.polynomial 25,[85, 53, 13, 67, 17],⟨areaIndex (2,1,7),true,(46249/250000)⟩⟩, ⟨.polynomial 26,[68, 53, 67, 54, 18],⟨areaIndex (1,7,8),true,(133713/1000000)⟩⟩,
    ⟨.polynomial 27,[102, 60, 96, 74, 27],⟨areaIndex (0,5,6),true,(6863/50000)⟩⟩, ⟨.polynomial 28,[102, 67, 99, 10, 25],⟨areaIndex (0,7,8),true,(28423/200000)⟩⟩,
    ⟨.polynomial 29,[103, 61, 0, 75, 24],⟨areaIndex (0,5,7),true,(24323/250000)⟩⟩, ⟨.polynomial 30,[103, 71, 5, 79, 38],⟨areaIndex (0,4,8),true,(86799/200000)⟩⟩,
    ⟨.polynomial 30,[104, 72, 6, 80, 52],⟨areaIndex (3,1,8),true,(185277/500000)⟩⟩, ⟨.polynomial 31,[7, 72, 101, 73, 53],⟨areaIndex (1,6,8),true,(96311/500000)⟩⟩,
    ⟨.polynomial 32,[2, 6, 8, 72, 38],⟨areaIndex (0,7,8),true,(181667/1000000)⟩⟩, ⟨.polynomial 33,[97, 13, 90, 83, 44],⟨areaIndex (2,4,8),true,(77327/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(77327/200000)⟩, ⟨areaIndex (0,7,8),true,(181667/1000000)⟩, ⟨areaIndex (1,6,8),true,(96311/500000)⟩,
    ⟨areaIndex (3,1,8),true,(185277/500000)⟩, ⟨areaIndex (0,4,8),true,(86799/200000)⟩, ⟨areaIndex (0,5,7),true,(24323/250000)⟩,
    ⟨areaIndex (0,7,8),true,(28423/200000)⟩, ⟨areaIndex (0,5,6),true,(6863/50000)⟩, ⟨areaIndex (1,7,8),true,(133713/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(46249/250000)⟩, ⟨areaIndex (0,1,8),true,(26953/100000)⟩, ⟨areaIndex (4,5,7),true,(136663/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[0, 65, 91, 73, 41],⟨areaIndex (2,8,9),true,(152701/1000000)⟩⟩, ⟨.polynomial 35,[85, 9, 4, 75, 41],⟨areaIndex (3,7,8),true,(1199/6250)⟩⟩,
    ⟨.polynomial 36,[33, 42, 5, 75, 86],⟨areaIndex (1,8,9),false,(13047/50000)⟩⟩, ⟨.polynomial 37,[87, 63, 1, 76, 34],⟨areaIndex (4,7,8),true,(299383/1000000)⟩⟩,
    ⟨.polynomial 38,[79, 12, 0, 6, 44],⟨areaIndex (6,7,8),true,(64751/500000)⟩⟩, ⟨.polynomial 39,[81, 65, 78, 13, 33],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩,
    ⟨.polynomial 40,[28, 79, 5, 89, 37],⟨areaIndex (2,4,9),true,(20161/125000)⟩⟩, ⟨.polynomial 41,[0, 72, 97, 80, 36],⟨areaIndex (2,8,9),true,(16847/100000)⟩⟩,
    ⟨.polynomial 42,[91, 69, 87, 81, 39],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩, ⟨.polynomial 43,[22, 69, 82, 72, 6],⟨areaIndex (4,7,9),true,(154959/1000000)⟩⟩,
    ⟨.polynomial 44,[120, 17, 92],⟨areaIndex (0,3,5),true,(16163/50000)⟩⟩, ⟨.polynomial 45,[121, 36, 91],⟨areaIndex (0,3,1),true,(287037/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(287037/1000000)⟩, ⟨areaIndex (0,3,5),true,(16163/50000)⟩, ⟨areaIndex (4,7,9),true,(154959/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(29567/250000)⟩, ⟨areaIndex (2,8,9),true,(16847/100000)⟩, ⟨areaIndex (2,4,9),true,(20161/125000)⟩,
    ⟨areaIndex (1,8,9),true,(14063/100000)⟩, ⟨areaIndex (6,7,8),true,(64751/500000)⟩, ⟨areaIndex (4,7,8),true,(299383/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(13047/50000)⟩, ⟨areaIndex (3,7,8),true,(1199/6250)⟩, ⟨areaIndex (2,8,9),true,(152701/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 46,[112, 32, 94],⟨areaIndex (2,3,5),true,(153431/500000)⟩⟩, ⟨.polynomial 47,[113, 34, 93],⟨areaIndex (2,3,1),true,(18133/62500)⟩⟩,
    ⟨.polynomial 48,[67, 26, 25],⟨areaIndex (2,4,7),false,(120153/200000)⟩⟩, ⟨.polynomial 49,[8, 7, 88],⟨areaIndex (2,4,8),true,(211379/500000)⟩⟩,
    ⟨.polynomial 50,[28, 65, 82],⟨areaIndex (2,7,9),false,(539701/1000000)⟩⟩, ⟨.polynomial 51,[63, 20, 93],⟨areaIndex (3,4,1),true,(732293/1000000)⟩⟩,
    ⟨.polynomial 51,[65, 64, 94],⟨areaIndex (3,1,8),false,(117571/200000)⟩⟩, ⟨.polynomial 52,[22, 50, 13],⟨areaIndex (3,1,9),true,(364923/1000000)⟩⟩,
    ⟨.polynomial 53,[62, 60, 91],⟨areaIndex (4,5,8),false,(639533/1000000)⟩⟩, ⟨.polynomial 54,[0, 94, 86],⟨areaIndex (4,5,9),false,(453533/1000000)⟩⟩,
    ⟨.polynomial 55,[99, 62, 30],⟨areaIndex (4,7,8),false,(253329/500000)⟩⟩, ⟨.polynomial 56,[63, 96, 17],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,7,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,9),false,(453533/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(639533/1000000)⟩, ⟨areaIndex (3,1,9),true,(364923/1000000)⟩, ⟨areaIndex (3,1,8),false,(117571/200000)⟩,
    ⟨areaIndex (3,4,1),true,(732293/1000000)⟩, ⟨areaIndex (2,7,9),false,(539701/1000000)⟩, ⟨areaIndex (2,4,8),true,(211379/500000)⟩,
    ⟨areaIndex (2,4,7),false,(120153/200000)⟩, ⟨areaIndex (2,3,1),true,(18133/62500)⟩, ⟨areaIndex (2,3,5),true,(153431/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 57,[15, 97, 85],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩, ⟨.polynomial 58,[15, 98, 85],⟨areaIndex (4,7,8),true,(340959/1000000)⟩⟩,
    ⟨.polynomial 59,[98, 93, 34],⟨areaIndex (5,1,8),true,(319713/1000000)⟩⟩, ⟨.polynomial 60,[96, 94, 22],⟨areaIndex (5,6,8),true,(157751/500000)⟩⟩,
    ⟨.polynomial 61,[74],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩, ⟨.polynomial 62,[60],⟨areaIndex (0,3,9),true,(302739/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[18, 137, 40, 69, 68, 67, 66],⟨areaIndex (0,1,9),true,(276887/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[140, 137, 32, 70, 69, 68, 67],⟨areaIndex (0,7,9),true,(167909/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[50, 16, 71, 70, 69, 68],⟨areaIndex (2,4,9),true,(21737/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[131, 84, 72, 71, 70, 69],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[82, 79, 73, 72, 71, 70],⟨areaIndex (3,5,9),false,(54939/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[82, 16, 74, 73, 72, 71],⟨areaIndex (3,1,9),false,(295979/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(295979/500000)⟩, ⟨areaIndex (3,5,9),false,(54939/100000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩,
    ⟨areaIndex (2,4,9),true,(21737/125000)⟩, ⟨areaIndex (0,7,9),true,(167909/1000000)⟩, ⟨areaIndex (0,1,9),true,(276887/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(302739/1000000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩, ⟨areaIndex (5,6,8),true,(157751/500000)⟩,
    ⟨areaIndex (5,1,8),true,(319713/1000000)⟩, ⟨areaIndex (4,7,8),true,(340959/1000000)⟩, ⟨areaIndex (4,6,8),true,(76067/250000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[51, 11, 75, 74, 73, 72],⟨areaIndex (4,6,9),true,(3719/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[40, 77, 76, 75, 74, 73],⟨areaIndex (1,8,9),false,(232291/1000000)⟩⟩,
    ⟨.polynomial 63,[43, 6, 104],⟨areaIndex (0,5,9),true,(358201/1000000)⟩⟩, ⟨.polynomial 64,[6, 31, 112],⟨areaIndex (2,4,8),true,(217683/500000)⟩⟩,
    ⟨.polynomial 65,[3, 113, 101],⟨areaIndex (4,6,8),true,(19063/62500)⟩⟩, ⟨.polynomial 10,[29, 145, 151, 51, 98],⟨areaIndex (0,1,6),true,(118163/1000000)⟩⟩,
    ⟨.polynomial 66,[138, 131, 136, 54, 27],⟨areaIndex (2,5,6),true,(66013/500000)⟩⟩, ⟨.polynomial 67,[137, 134, 3, 0, 96],⟨areaIndex (2,6,8),true,(136139/1000000)⟩⟩,
    ⟨.polynomial 68,[138, 134, 11, 1, 97],⟨areaIndex (2,6,9),true,(12203/125000)⟩⟩, ⟨.polynomial 14,[140, 134, 139, 54, 30],⟨areaIndex (2,1,6),true,(13607/100000)⟩⟩,
    ⟨.polynomial 15,[58, 1, 136, 135, 29],⟨areaIndex (2,5,6),true,(74163/500000)⟩⟩, ⟨.polynomial 69,[18, 127, 157, 29, 105],⟨areaIndex (3,4,6),true,(211027/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(211027/1000000)⟩, ⟨areaIndex (2,5,6),true,(74163/500000)⟩, ⟨areaIndex (2,1,6),true,(13607/100000)⟩,
    ⟨areaIndex (2,6,9),true,(12203/125000)⟩, ⟨areaIndex (2,6,8),true,(136139/1000000)⟩, ⟨areaIndex (2,5,6),true,(66013/500000)⟩,
    ⟨areaIndex (0,1,6),true,(118163/1000000)⟩, ⟨areaIndex (4,6,8),true,(19063/62500)⟩, ⟨areaIndex (2,4,8),true,(217683/500000)⟩,
    ⟨areaIndex (0,5,9),true,(358201/1000000)⟩, ⟨areaIndex (1,8,9),false,(232291/1000000)⟩, ⟨areaIndex (4,6,9),true,(3719/31250)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 70,[158, 51, 156, 128, 106],⟨areaIndex (3,6,8),true,(14977/125000)⟩⟩, ⟨.polynomial 71,[159, 29, 19, 129, 107],⟨areaIndex (3,6,9),true,(30789/250000)⟩⟩,
    ⟨.polynomial 16,[36, 134, 148, 32, 31],⟨areaIndex (2,3,4),true,(253547/1000000)⟩⟩, ⟨.polynomial 72,[0, 124, 11, 134, 97],⟨areaIndex (2,4,9),true,(192827/1000000)⟩⟩,
    ⟨.polynomial 21,[34, 125, 135, 128, 98],⟨areaIndex (4,1,9),true,(19961/50000)⟩⟩, ⟨.polynomial 73,[5, 126, 136, 12, 99],⟨areaIndex (4,6,9),true,(72219/500000)⟩⟩,
    ⟨.polynomial 74,[43, 120, 15, 135, 19],⟨areaIndex (0,5,7),true,(28839/250000)⟩⟩, ⟨.polynomial 22,[42, 121, 145, 136, 20],⟨areaIndex (2,5,7),true,(10589/62500)⟩⟩,
    ⟨.polynomial 24,[44, 132, 163, 59, 103],⟨areaIndex (0,1,8),true,(6373/20000)⟩⟩, ⟨.polynomial 75,[164, 120, 26, 134, 33],⟨areaIndex (0,1,7),true,(12931/125000)⟩⟩,
    ⟨.polynomial 76,[40, 128, 22, 100, 34],⟨areaIndex (3,5,1),true,(189501/1000000)⟩⟩, ⟨.polynomial 26,[136, 53, 135, 122, 35],⟨areaIndex (1,7,8),true,(155321/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(155321/1000000)⟩, ⟨areaIndex (3,5,1),true,(189501/1000000)⟩, ⟨areaIndex (0,1,7),true,(12931/125000)⟩,
    ⟨areaIndex (0,1,8),true,(6373/20000)⟩, ⟨areaIndex (2,5,7),true,(10589/62500)⟩, ⟨areaIndex (0,5,7),true,(28839/250000)⟩,
    ⟨areaIndex (4,6,9),true,(72219/500000)⟩, ⟨areaIndex (4,1,9),true,(19961/50000)⟩, ⟨areaIndex (2,4,9),true,(192827/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(253547/1000000)⟩, ⟨areaIndex (3,6,9),true,(30789/250000)⟩, ⟨areaIndex (3,6,8),true,(14977/125000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 77,[170, 19, 164, 12, 95],⟨areaIndex (0,4,6),true,(95203/500000)⟩⟩, ⟨.polynomial 27,[171, 33, 165, 143, 96],⟨areaIndex (0,5,6),true,(150729/1000000)⟩⟩,
    ⟨.polynomial 30,[170, 138, 5, 146, 43],⟨areaIndex (0,4,8),true,(48061/100000)⟩⟩, ⟨.polynomial 30,[171, 139, 6, 147, 119],⟨areaIndex (3,1,8),true,(77889/200000)⟩⟩,
    ⟨.polynomial 31,[7, 23, 168, 140, 120],⟨areaIndex (1,6,8),true,(27867/125000)⟩⟩, ⟨.polynomial 32,[2, 5, 8, 39, 105],⟨areaIndex (0,7,8),true,(49987/200000)⟩⟩,
    ⟨.polynomial 35,[150, 6, 2, 40, 106],⟨areaIndex (3,7,8),true,(4803/20000)⟩⟩, ⟨.polynomial 36,[151, 61, 3, 140, 107],⟨areaIndex (3,8,9),true,(51443/500000)⟩⟩,
    ⟨.polynomial 38,[27, 8, 42, 3, 108],⟨areaIndex (6,7,8),true,(33649/200000)⟩⟩, ⟨.polynomial 39,[145, 129, 142, 9, 46],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩,
    ⟨.polynomial 41,[18, 135, 160, 143, 48],⟨areaIndex (2,8,9),true,(181849/1000000)⟩⟩, ⟨.polynomial 41,[19, 136, 161, 144, 37],⟨areaIndex (4,5,9),true,(152619/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(152619/500000)⟩, ⟨areaIndex (2,8,9),true,(181849/1000000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(33649/200000)⟩, ⟨areaIndex (3,8,9),true,(51443/500000)⟩, ⟨areaIndex (3,7,8),true,(4803/20000)⟩,
    ⟨areaIndex (0,7,8),true,(49987/200000)⟩, ⟨areaIndex (1,6,8),true,(27867/125000)⟩, ⟨areaIndex (3,1,8),true,(77889/200000)⟩,
    ⟨areaIndex (0,4,8),true,(48061/100000)⟩, ⟨areaIndex (0,5,6),true,(150729/1000000)⟩, ⟨areaIndex (0,4,6),true,(95203/500000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 43,[19, 132, 145, 135, 34],⟨areaIndex (4,7,9),true,(39413/200000)⟩⟩, ⟨.polynomial 78,[183, 12, 25],⟨areaIndex (0,3,4),true,(494433/1000000)⟩⟩,
    ⟨.polynomial 44,[184, 12, 156],⟨areaIndex (0,3,5),true,(336729/1000000)⟩⟩, ⟨.polynomial 45,[185, 33, 155],⟨areaIndex (0,3,1),true,(304163/1000000)⟩⟩,
    ⟨.polynomial 79,[186, 180, 27],⟨areaIndex (0,3,8),true,(38227/125000)⟩⟩, ⟨.polynomial 80,[187, 180, 27],⟨areaIndex (0,3,9),true,(77289/250000)⟩⟩,
    ⟨.polynomial 81,[184, 20, 155],⟨areaIndex (0,4,1),true,(36181/125000)⟩⟩, ⟨.polynomial 82,[24, 13, 146],⟨areaIndex (0,5,8),true,(458291/1000000)⟩⟩,
    ⟨.polynomial 46,[180, 33, 162],⟨areaIndex (2,3,5),true,(167163/500000)⟩⟩, ⟨.polynomial 47,[181, 35, 161],⟨areaIndex (2,3,1),true,(32207/100000)⟩⟩,
    ⟨.polynomial 49,[30, 11, 155],⟨areaIndex (2,4,8),true,(116919/250000)⟩⟩, ⟨.polynomial 50,[27, 132, 149],⟨areaIndex (2,7,9),false,(529149/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(529149/1000000)⟩, ⟨areaIndex (2,4,8),true,(116919/250000)⟩, ⟨areaIndex (2,3,1),true,(32207/100000)⟩,
    ⟨areaIndex (2,3,5),true,(167163/500000)⟩, ⟨areaIndex (0,5,8),true,(458291/1000000)⟩, ⟨areaIndex (0,4,1),true,(36181/125000)⟩,
    ⟨areaIndex (0,3,9),true,(77289/250000)⟩, ⟨areaIndex (0,3,8),true,(38227/125000)⟩, ⟨areaIndex (0,3,1),true,(304163/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(336729/1000000)⟩, ⟨areaIndex (0,3,4),true,(494433/1000000)⟩, ⟨areaIndex (4,7,9),true,(39413/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 51,[130, 20, 160],⟨areaIndex (3,4,1),true,(46949/62500)⟩⟩, ⟨.polynomial 83,[168, 17, 158],⟨areaIndex (3,4,8),true,(144443/500000)⟩⟩,
    ⟨.polynomial 84,[167, 19, 153],⟨areaIndex (3,5,8),true,(8523/20000)⟩⟩, ⟨.polynomial 52,[51, 118, 17],⟨areaIndex (3,1,8),false,(291161/500000)⟩⟩,
    ⟨.polynomial 53,[130, 128, 61],⟨areaIndex (4,5,8),false,(29941/50000)⟩⟩, ⟨.polynomial 85,[131, 65, 159],⟨areaIndex (4,5,9),false,(25369/62500)⟩⟩,
    ⟨.polynomial 54,[18, 163, 155],⟨areaIndex (4,5,8),true,(245619/500000)⟩⟩, ⟨.polynomial 55,[168, 131, 31],⟨areaIndex (4,7,8),false,(9701/20000)⟩⟩,
    ⟨.polynomial 56,[132, 165, 22],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩, ⟨.polynomial 57,[39, 166, 154],⟨areaIndex (4,6,8),true,(165219/500000)⟩⟩,
    ⟨.polynomial 58,[21, 167, 154],⟨areaIndex (4,7,8),true,(76613/200000)⟩⟩, ⟨.polynomial 59,[167, 162, 35],⟨areaIndex (5,1,8),true,(341321/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(341321/1000000)⟩, ⟨areaIndex (4,7,8),true,(76613/200000)⟩, ⟨areaIndex (4,6,8),true,(165219/500000)⟩,
    ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,7,8),false,(9701/20000)⟩, ⟨areaIndex (4,5,8),true,(245619/500000)⟩,
    ⟨areaIndex (4,5,9),false,(25369/62500)⟩, ⟨areaIndex (4,5,8),false,(29941/50000)⟩, ⟨areaIndex (3,1,8),false,(291161/500000)⟩,
    ⟨areaIndex (3,5,8),true,(8523/20000)⟩, ⟨areaIndex (3,4,8),true,(144443/500000)⟩, ⟨areaIndex (3,4,1),true,(46949/62500)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 60,[165, 163, 27],⟨areaIndex (5,6,8),true,(70849/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[46, 14, 136, 135, 134, 133],⟨areaIndex (2,4,9),true,(196697/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[198, 192, 54, 137, 136, 135, 134],⟨areaIndex (2,6,9),true,(20953/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[146, 11, 138, 137, 136, 135],⟨areaIndex (3,1,9),false,(590449/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[52, 6, 139, 138, 137, 136],⟨areaIndex (4,6,9),true,(18459/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[37, 141, 140, 139, 138, 137],⟨areaIndex (1,8,9),false,(227139/1000000)⟩⟩,
    ⟨.polynomial 64,[4, 31, 175],⟨areaIndex (2,4,8),true,(235773/500000)⟩⟩, ⟨.polynomial 65,[2, 176, 164],⟨areaIndex (4,6,8),true,(41709/125000)⟩⟩,
    ⟨.polynomial 10,[28, 208, 214, 47, 161],⟨areaIndex (0,1,6),true,(132227/1000000)⟩⟩, ⟨.polynomial 15,[49, 6, 195, 194, 21],⟨areaIndex (2,5,6),true,(155517/1000000)⟩⟩,
    ⟨.polynomial 69,[32, 186, 216, 21, 164],⟨areaIndex (3,4,6),true,(114883/500000)⟩⟩, ⟨.polynomial 86,[31, 21, 30, 22, 19],⟨areaIndex (0,3,4),true,(545389/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(545389/1000000)⟩, ⟨areaIndex (3,4,6),true,(114883/500000)⟩, ⟨areaIndex (2,5,6),true,(155517/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(132227/1000000)⟩, ⟨areaIndex (4,6,8),true,(41709/125000)⟩, ⟨areaIndex (2,4,8),true,(235773/500000)⟩,
    ⟨areaIndex (1,8,9),false,(227139/1000000)⟩, ⟨areaIndex (4,6,9),true,(18459/125000)⟩, ⟨areaIndex (3,1,9),false,(590449/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(20953/200000)⟩, ⟨areaIndex (2,4,9),true,(196697/1000000)⟩, ⟨areaIndex (5,6,8),true,(70849/200000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 86,[32, 22, 31, 23, 167],⟨areaIndex (3,1,8),true,(401689/1000000)⟩⟩, ⟨.polynomial 70,[219, 0, 32, 189, 167],⟨areaIndex (3,6,8),true,(65253/500000)⟩⟩,
    ⟨.polynomial 16,[28, 24, 208, 25, 22],⟨areaIndex (2,3,4),true,(4371/15625)⟩⟩, ⟨.polynomial 87,[52, 1, 24, 191, 23],⟨areaIndex (3,5,6),true,(1727/15625)⟩⟩,
    ⟨.polynomial 72,[1, 185, 9, 195, 158],⟨areaIndex (2,4,9),true,(105143/500000)⟩⟩, ⟨.polynomial 21,[28, 186, 196, 189, 159],⟨areaIndex (4,1,9),true,(101127/250000)⟩⟩,
    ⟨.polynomial 73,[7, 187, 197, 10, 160],⟨areaIndex (4,6,9),true,(78853/500000)⟩⟩, ⟨.polynomial 88,[40, 182, 35, 196, 160],⟨areaIndex (0,5,7),true,(31407/250000)⟩⟩,
    ⟨.polynomial 22,[35, 182, 206, 197, 81],⟨areaIndex (2,5,7),true,(174073/1000000)⟩⟩, ⟨.polynomial 23,[213, 184, 0, 26, 167],⟨areaIndex (4,5,7),true,(83707/500000)⟩⟩,
    ⟨.polynomial 24,[42, 194, 39, 9, 165],⟨areaIndex (0,1,8),true,(344733/1000000)⟩⟩, ⟨.polynomial 76,[34, 189, 19, 161, 26],⟨areaIndex (3,5,1),true,(12933/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(12933/62500)⟩, ⟨areaIndex (0,1,8),true,(344733/1000000)⟩, ⟨areaIndex (4,5,7),true,(83707/500000)⟩,
    ⟨areaIndex (2,5,7),true,(174073/1000000)⟩, ⟨areaIndex (0,5,7),true,(31407/250000)⟩, ⟨areaIndex (4,6,9),true,(78853/500000)⟩,
    ⟨areaIndex (4,1,9),true,(101127/250000)⟩, ⟨areaIndex (2,4,9),true,(105143/500000)⟩, ⟨areaIndex (3,5,6),true,(1727/15625)⟩,
    ⟨areaIndex (2,3,4),true,(4371/15625)⟩, ⟨areaIndex (3,6,8),true,(65253/500000)⟩, ⟨areaIndex (3,1,8),true,(401689/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 26,[197, 50, 196, 183, 27],⟨areaIndex (1,7,8),true,(81573/500000)⟩⟩, ⟨.polynomial 30,[44, 197, 2, 35, 33],⟨areaIndex (0,4,8),true,(107097/200000)⟩⟩,
    ⟨.polynomial 30,[45, 198, 3, 36, 178],⟨areaIndex (3,1,8),true,(429827/1000000)⟩⟩, ⟨.polynomial 31,[4, 19, 227, 199, 179],⟨areaIndex (1,6,8),true,(247523/1000000)⟩⟩,
    ⟨.polynomial 32,[2, 3, 5, 29, 164],⟨areaIndex (0,7,8),true,(29919/100000)⟩⟩, ⟨.polynomial 89,[3, 185, 0, 198, 33],⟨areaIndex (0,8,9),true,(80017/500000)⟩⟩,
    ⟨.polynomial 35,[40, 5, 3, 31, 166],⟨areaIndex (3,7,8),true,(288779/1000000)⟩⟩, ⟨.polynomial 36,[41, 57, 4, 200, 167],⟨areaIndex (3,8,9),true,(115917/1000000)⟩⟩,
    ⟨.polynomial 90,[24, 193, 201, 31, 39],⟨areaIndex (6,8,9),true,(106837/1000000)⟩⟩, ⟨.polynomial 38,[25, 8, 34, 5, 169],⟨areaIndex (6,7,8),true,(101759/500000)⟩⟩,
    ⟨.polynomial 39,[206, 190, 203, 9, 38],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 91,[53, 204, 5, 214, 162],⟨areaIndex (0,4,9),true,(149167/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(149167/500000)⟩, ⟨areaIndex (1,8,9),true,(164343/1000000)⟩, ⟨areaIndex (6,7,8),true,(101759/500000)⟩,
    ⟨areaIndex (6,8,9),true,(106837/1000000)⟩, ⟨areaIndex (3,8,9),true,(115917/1000000)⟩, ⟨areaIndex (3,7,8),true,(288779/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(80017/500000)⟩, ⟨areaIndex (0,7,8),true,(29919/100000)⟩, ⟨areaIndex (1,6,8),true,(247523/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(429827/1000000)⟩, ⟨areaIndex (0,4,8),true,(107097/200000)⟩, ⟨areaIndex (1,7,8),true,(81573/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 41,[19, 197, 222, 205, 42],⟨areaIndex (2,8,9),true,(51797/250000)⟩⟩, ⟨.polynomial 41,[20, 198, 223, 206, 99],⟨areaIndex (4,5,9),true,(19453/62500)⟩⟩,
    ⟨.polynomial 92,[165, 44, 217, 199, 207],⟨areaIndex (3,5,9),false,(109073/200000)⟩⟩, ⟨.polynomial 43,[21, 195, 208, 198, 33],⟨areaIndex (4,7,9),true,(2037/10000)⟩⟩,
    ⟨.polynomial 45,[246, 31, 216],⟨areaIndex (0,3,1),true,(318227/1000000)⟩⟩, ⟨.polynomial 79,[247, 241, 27],⟨areaIndex (0,3,8),true,(158253/500000)⟩⟩,
    ⟨.polynomial 93,[0, 12, 169],⟨areaIndex (0,3,9),true,(330279/1000000)⟩⟩, ⟨.polynomial 94,[195, 20, 215],⟨areaIndex (0,4,1),true,(313267/1000000)⟩⟩,
    ⟨.polynomial 95,[8, 14, 213],⟨areaIndex (0,4,8),true,(68921/125000)⟩⟩, ⟨.polynomial 82,[25, 16, 208],⟨areaIndex (0,5,8),true,(258909/500000)⟩⟩,
    ⟨.polynomial 46,[242, 36, 30],⟨areaIndex (2,3,5),true,(71809/200000)⟩⟩, ⟨.polynomial 96,[241, 10, 174],⟨areaIndex (2,3,9),true,(153927/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(153927/1000000)⟩, ⟨areaIndex (2,3,5),true,(71809/200000)⟩, ⟨areaIndex (0,5,8),true,(258909/500000)⟩,
    ⟨areaIndex (0,4,8),true,(68921/125000)⟩, ⟨areaIndex (0,4,1),true,(313267/1000000)⟩, ⟨areaIndex (0,3,9),true,(330279/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(158253/500000)⟩, ⟨areaIndex (0,3,1),true,(318227/1000000)⟩, ⟨areaIndex (4,7,9),true,(2037/10000)⟩,
    ⟨areaIndex (3,5,9),false,(109073/200000)⟩, ⟨areaIndex (4,5,9),true,(19453/62500)⟩, ⟨areaIndex (2,8,9),true,(51797/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 48,[197, 27, 26],⟨areaIndex (2,4,7),false,(554813/1000000)⟩⟩, ⟨.polynomial 50,[28, 194, 211],⟨areaIndex (2,7,9),false,(1049/2000)⟩⟩,
    ⟨.polynomial 51,[192, 23, 222],⟨areaIndex (3,4,1),true,(395783/500000)⟩⟩, ⟨.polynomial 83,[230, 19, 220],⟨areaIndex (3,4,8),true,(301917/1000000)⟩⟩,
    ⟨.polynomial 84,[229, 21, 215],⟨areaIndex (3,5,8),true,(474779/1000000)⟩⟩, ⟨.polynomial 52,[49, 180, 18],⟨areaIndex (3,1,8),false,(572367/1000000)⟩⟩,
    ⟨.polynomial 52,[27, 181, 19],⟨areaIndex (3,1,9),true,(447909/1000000)⟩⟩, ⟨.polynomial 53,[193, 191, 55],⟨areaIndex (4,5,8),false,(144303/250000)⟩⟩,
    ⟨.polynomial 85,[194, 59, 222],⟨areaIndex (4,5,9),false,(390637/1000000)⟩⟩, ⟨.polynomial 54,[19, 226, 218],⟨areaIndex (4,5,8),true,(15539/31250)⟩⟩,
    ⟨.polynomial 56,[194, 227, 23],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 57,[40, 228, 26],⟨areaIndex (4,6,8),true,(357543/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(357543/1000000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩, ⟨areaIndex (4,5,8),true,(15539/31250)⟩,
    ⟨areaIndex (4,5,9),false,(390637/1000000)⟩, ⟨areaIndex (4,5,8),false,(144303/250000)⟩, ⟨areaIndex (3,1,9),true,(447909/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(572367/1000000)⟩, ⟨areaIndex (3,5,8),true,(474779/1000000)⟩, ⟨areaIndex (3,4,8),true,(301917/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(395783/500000)⟩, ⟨areaIndex (2,7,9),false,(1049/2000)⟩, ⟨areaIndex (2,4,7),false,(554813/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 58,[20, 229, 216],⟨areaIndex (4,7,8),true,(3897/10000)⟩⟩, ⟨.polynomial 59,[229, 224, 36],⟨areaIndex (5,1,8),true,(174573/500000)⟩⟩,
    ⟨.polynomial 60,[227, 225, 28],⟨areaIndex (5,6,8),true,(194759/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[51, 18, 198, 197, 196, 195],⟨areaIndex (0,4,9),true,(59823/200000)⟩⟩,
    ⟨.polynomial 97,[16, 27],⟨areaIndex (2,4,9),true,(216669/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[208, 11, 200, 199, 198, 197],⟨areaIndex (3,1,9),false,(293867/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[55, 6, 201, 200, 199, 198],⟨areaIndex (4,6,9),true,(6407/40000)⟩⟩, ⟨.polynomial 98,[3, 37, 236],⟨areaIndex (0,4,8),true,(552149/1000000)⟩⟩,
    ⟨.polynomial 65,[1, 237, 35],⟨areaIndex (4,6,8),true,(90003/250000)⟩⟩, ⟨.polynomial 9,[28, 1, 27, 25, 224],⟨areaIndex (0,1,8),true,(8691/25000)⟩⟩,
    ⟨.polynomial 10,[29, 270, 276, 0, 223],⟨areaIndex (0,1,6),true,(17671/125000)⟩⟩, ⟨.polynomial 99,[56, 256, 266, 261, 22],⟨areaIndex (2,3,6),true,(46829/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(46829/500000)⟩, ⟨areaIndex (0,1,6),true,(17671/125000)⟩, ⟨areaIndex (0,1,8),true,(8691/25000)⟩,
    ⟨areaIndex (4,6,8),true,(90003/250000)⟩, ⟨areaIndex (0,4,8),true,(552149/1000000)⟩, ⟨areaIndex (4,6,9),true,(6407/40000)⟩,
    ⟨areaIndex (3,1,9),false,(293867/500000)⟩, ⟨areaIndex (2,4,9),true,(216669/1000000)⟩, ⟨areaIndex (0,4,9),true,(59823/200000)⟩,
    ⟨areaIndex (5,6,8),true,(194759/500000)⟩, ⟨areaIndex (5,1,8),true,(174573/500000)⟩, ⟨areaIndex (4,7,8),true,(3897/10000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 13,[25, 35, 266, 258, 218],⟨areaIndex (2,3,9),true,(31001/200000)⟩⟩, ⟨.polynomial 68,[263, 259, 8, 63, 222],⟨areaIndex (2,6,9),true,(109603/1000000)⟩⟩,
    ⟨.polynomial 15,[53, 0, 260, 259, 24],⟨areaIndex (2,5,6),true,(159429/1000000)⟩⟩, ⟨.polynomial 69,[63, 251, 281, 24, 229],⟨areaIndex (3,4,6),true,(123307/500000)⟩⟩,
    ⟨.polynomial 86,[35, 24, 34, 25, 22],⟨areaIndex (0,3,4),true,(605579/1000000)⟩⟩, ⟨.polynomial 86,[36, 25, 35, 26, 232],⟨areaIndex (3,1,8),true,(219197/500000)⟩⟩,
    ⟨.polynomial 100,[37, 25, 36, 54, 24],⟨areaIndex (0,3,5),true,(94599/250000)⟩⟩, ⟨.polynomial 70,[285, 1, 37, 255, 233],⟨areaIndex (3,6,8),true,(8703/62500)⟩⟩,
    ⟨.polynomial 87,[56, 0, 27, 256, 26],⟨areaIndex (3,5,6),true,(25497/200000)⟩⟩, ⟨.polynomial 21,[30, 250, 260, 253, 223],⟨areaIndex (4,1,9),true,(415811/1000000)⟩⟩,
    ⟨.polynomial 73,[6, 251, 261, 13, 224],⟨areaIndex (4,6,9),true,(33959/200000)⟩⟩, ⟨.polynomial 88,[4, 246, 37, 260, 224],⟨areaIndex (0,5,7),true,(141619/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(141619/1000000)⟩, ⟨areaIndex (4,6,9),true,(33959/200000)⟩, ⟨areaIndex (4,1,9),true,(415811/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(25497/200000)⟩, ⟨areaIndex (3,6,8),true,(8703/62500)⟩, ⟨areaIndex (0,3,5),true,(94599/250000)⟩,
    ⟨areaIndex (3,1,8),true,(219197/500000)⟩, ⟨areaIndex (0,3,4),true,(605579/1000000)⟩, ⟨areaIndex (3,4,6),true,(123307/500000)⟩,
    ⟨areaIndex (2,5,6),true,(159429/1000000)⟩, ⟨areaIndex (2,6,9),true,(109603/1000000)⟩, ⟨areaIndex (2,3,9),true,(31001/200000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 22,[37, 246, 270, 261, 45],⟨areaIndex (2,5,7),true,(179573/1000000)⟩⟩, ⟨.polynomial 24,[44, 257, 41, 7, 228],⟨areaIndex (0,1,8),true,(377197/1000000)⟩⟩,
    ⟨.polynomial 76,[35, 252, 20, 224, 27],⟨areaIndex (3,5,1),true,(58831/250000)⟩⟩, ⟨.polynomial 101,[36, 246, 32, 260, 28],⟨areaIndex (3,1,7),true,(30269/125000)⟩⟩,
    ⟨.polynomial 26,[261, 53, 260, 247, 29],⟨areaIndex (1,7,8),true,(167691/1000000)⟩⟩, ⟨.polynomial 102,[266, 0, 1, 252, 215],⟨areaIndex (5,1,7),true,(2959/31250)⟩⟩,
    ⟨.polynomial 30,[48, 262, 4, 38, 36],⟨areaIndex (0,4,8),true,(582733/1000000)⟩⟩, ⟨.polynomial 30,[49, 263, 5, 39, 243],⟨areaIndex (3,1,8),true,(114939/250000)⟩⟩,
    ⟨.polynomial 30,[244, 38, 6, 40, 264],⟨areaIndex (0,3,8),false,(434223/1000000)⟩⟩, ⟨.polynomial 103,[2, 31, 7, 35, 229],⟨areaIndex (0,5,8),true,(533181/1000000)⟩⟩,
    ⟨.polynomial 104,[3, 255, 0, 263, 38],⟨areaIndex (0,8,9),true,(35959/200000)⟩⟩, ⟨.polynomial 32,[4, 6, 9, 34, 231],⟨areaIndex (0,7,8),true,(166841/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(166841/500000)⟩, ⟨areaIndex (0,8,9),true,(35959/200000)⟩, ⟨areaIndex (0,5,8),true,(533181/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(434223/1000000)⟩, ⟨areaIndex (3,1,8),true,(114939/250000)⟩, ⟨areaIndex (0,4,8),true,(582733/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(2959/31250)⟩, ⟨areaIndex (1,7,8),true,(167691/1000000)⟩, ⟨areaIndex (3,1,7),true,(30269/125000)⟩,
    ⟨areaIndex (3,5,1),true,(58831/250000)⟩, ⟨areaIndex (0,1,8),true,(377197/1000000)⟩, ⟨areaIndex (2,5,7),true,(179573/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 35,[44, 7, 4, 35, 232],⟨areaIndex (3,7,8),true,(313341/1000000)⟩⟩, ⟨.polynomial 36,[45, 62, 5, 266, 233],⟨areaIndex (3,8,9),true,(125959/1000000)⟩⟩,
    ⟨.polynomial 36,[225, 234, 6, 267, 46],⟨areaIndex (1,8,9),false,(26707/125000)⟩⟩, ⟨.polynomial 105,[271, 260, 268, 37, 43],⟨areaIndex (1,8,9),true,(16807/100000)⟩⟩,
    ⟨.polynomial 105,[44, 1, 269, 38, 272],⟨areaIndex (5,8,9),false,(65457/500000)⟩⟩, ⟨.polynomial 90,[32, 262, 270, 38, 45],⟨areaIndex (6,8,9),true,(120763/1000000)⟩⟩,
    ⟨.polynomial 91,[59, 271, 7, 281, 229],⟨areaIndex (0,4,9),true,(32433/100000)⟩⟩, ⟨.polynomial 40,[30, 272, 66, 282, 230],⟨areaIndex (2,4,9),true,(2303/10000)⟩⟩,
    ⟨.polynomial 41,[0, 265, 290, 273, 47],⟨areaIndex (2,8,9),true,(4401/20000)⟩⟩, ⟨.polynomial 92,[232, 48, 284, 266, 274],⟨areaIndex (3,5,9),false,(104271/200000)⟩⟩,
    ⟨.polynomial 106,[233, 47, 285, 6, 275],⟨areaIndex (3,1,9),false,(580579/1000000)⟩⟩, ⟨.polynomial 43,[25, 263, 276, 266, 8],⟨areaIndex (4,7,9),true,(110737/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(110737/500000)⟩, ⟨areaIndex (3,1,9),false,(580579/1000000)⟩, ⟨areaIndex (3,5,9),false,(104271/200000)⟩,
    ⟨areaIndex (2,8,9),true,(4401/20000)⟩, ⟨areaIndex (2,4,9),true,(2303/10000)⟩, ⟨areaIndex (0,4,9),true,(32433/100000)⟩,
    ⟨areaIndex (6,8,9),true,(120763/1000000)⟩, ⟨areaIndex (5,8,9),false,(65457/500000)⟩, ⟨areaIndex (1,8,9),true,(16807/100000)⟩,
    ⟨areaIndex (1,8,9),false,(26707/125000)⟩, ⟨areaIndex (3,8,9),true,(125959/1000000)⟩, ⟨areaIndex (3,7,8),true,(313341/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 45,[314, 37, 284],⟨areaIndex (0,3,1),true,(40921/125000)⟩⟩, ⟨.polynomial 79,[315, 309, 29],⟨areaIndex (0,3,8),true,(5082/15625)⟩⟩,
    ⟨.polynomial 94,[262, 24, 282],⟨areaIndex (0,4,1),true,(345731/1000000)⟩⟩, ⟨.polynomial 95,[8, 16, 280],⟨areaIndex (0,4,8),true,(4777/8000)⟩⟩,
    ⟨.polynomial 82,[28, 16, 275],⟨areaIndex (0,5,8),true,(568301/1000000)⟩⟩, ⟨.polynomial 46,[41, 38, 32],⟨areaIndex (2,3,5),true,(95143/250000)⟩⟩,
    ⟨.polynomial 96,[308, 9, 241],⟨areaIndex (2,3,9),true,(166789/1000000)⟩⟩, ⟨.polynomial 107,[30, 261, 278],⟨areaIndex (2,7,8),false,(623727/1000000)⟩⟩,
    ⟨.polynomial 108,[302, 11, 15],⟨areaIndex (2,5,8),true,(24473/31250)⟩⟩, ⟨.polynomial 51,[259, 25, 289],⟨areaIndex (3,4,1),true,(164299/200000)⟩⟩,
    ⟨.polynomial 83,[297, 20, 287],⟨areaIndex (3,4,8),true,(311959/1000000)⟩⟩, ⟨.polynomial 84,[296, 22, 282],⟨areaIndex (3,5,8),true,(499341/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(499341/1000000)⟩, ⟨areaIndex (3,4,8),true,(311959/1000000)⟩, ⟨areaIndex (3,4,1),true,(164299/200000)⟩,
    ⟨areaIndex (2,5,8),true,(24473/31250)⟩, ⟨areaIndex (2,7,8),false,(623727/1000000)⟩, ⟨areaIndex (2,3,9),true,(166789/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(95143/250000)⟩, ⟨areaIndex (0,5,8),true,(568301/1000000)⟩, ⟨areaIndex (0,4,8),true,(4777/8000)⟩,
    ⟨areaIndex (0,4,1),true,(345731/1000000)⟩, ⟨areaIndex (0,3,8),true,(5082/15625)⟩, ⟨areaIndex (0,3,1),true,(40921/125000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 109,[297, 14, 282],⟨areaIndex (3,7,9),false,(67071/200000)⟩⟩, ⟨.polynomial 110,[15, 248, 282],⟨areaIndex (3,5,8),false,(71827/125000)⟩⟩,
    ⟨.polynomial 110,[2, 249, 283],⟨areaIndex (3,5,9),true,(1394/3125)⟩⟩, ⟨.polynomial 52,[16, 250, 23],⟨areaIndex (3,1,8),false,(55877/100000)⟩⟩,
    ⟨.polynomial 52,[32, 251, 24],⟨areaIndex (3,1,9),true,(96313/200000)⟩⟩, ⟨.polynomial 111,[4, 252, 281],⟨areaIndex (3,7,8),false,(48577/125000)⟩⟩,
    ⟨.polynomial 85,[264, 67, 292],⟨areaIndex (4,5,9),false,(382191/1000000)⟩⟩, ⟨.polynomial 56,[263, 296, 27],⟨areaIndex (4,1,9),false,(472301/1000000)⟩⟩,
    ⟨.polynomial 57,[45, 297, 26],⟨areaIndex (4,6,8),true,(191779/500000)⟩⟩, ⟨.polynomial 58,[21, 298, 285],⟨areaIndex (4,7,8),true,(203737/500000)⟩⟩,
    ⟨.polynomial 59,[40, 293, 41],⟨areaIndex (5,1,8),true,(355379/1000000)⟩⟩, ⟨.polynomial 112,[41, 293, 290],⟨areaIndex (5,1,9),true,(17543/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(17543/62500)⟩, ⟨areaIndex (5,1,8),true,(355379/1000000)⟩, ⟨areaIndex (4,7,8),true,(203737/500000)⟩,
    ⟨areaIndex (4,6,8),true,(191779/500000)⟩, ⟨areaIndex (4,1,9),false,(472301/1000000)⟩, ⟨areaIndex (4,5,9),false,(382191/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(48577/125000)⟩, ⟨areaIndex (3,1,9),true,(96313/200000)⟩, ⟨areaIndex (3,1,8),false,(55877/100000)⟩,
    ⟨areaIndex (3,5,9),true,(1394/3125)⟩, ⟨areaIndex (3,5,8),false,(71827/125000)⟩, ⟨areaIndex (3,7,9),false,(67071/200000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[55, 20, 267, 266, 265, 264],⟨areaIndex (0,4,9),true,(32801/100000)⟩⟩, ⟨.polynomial 97,[18, 28],⟨areaIndex (2,4,9),true,(232103/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[58, 5, 269, 268, 267, 266],⟨areaIndex (4,6,9),true,(34373/200000)⟩⟩, ⟨.polynomial 98,[2, 40, 304],⟨areaIndex (0,4,8),true,(120161/200000)⟩⟩,
    ⟨.polynomial 64,[2, 31, 305],⟨areaIndex (2,4,8),true,(545153/1000000)⟩⟩, ⟨.polynomial 65,[2, 306, 35],⟨areaIndex (4,6,8),true,(96407/250000)⟩⟩,
    ⟨.polynomial 9,[29, 2, 28, 27, 293],⟨areaIndex (0,1,8),true,(390989/1000000)⟩⟩, ⟨.polynomial 113,[62, 339, 345, 3, 46],⟨areaIndex (0,4,6),true,(129189/500000)⟩⟩,
    ⟨.polynomial 10,[31, 340, 346, 1, 47],⟨areaIndex (0,1,6),true,(76927/500000)⟩⟩, ⟨.polynomial 67,[331, 24, 4, 66, 290],⟨areaIndex (2,6,8),true,(89113/500000)⟩⟩,
    ⟨.polynomial 114,[57, 0, 25, 327, 26],⟨areaIndex (2,5,6),true,(2101/12500)⟩⟩, ⟨.polynomial 86,[34, 24, 33, 25, 19],⟨areaIndex (0,3,4),true,(330471/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(330471/500000)⟩, ⟨areaIndex (2,5,6),true,(2101/12500)⟩, ⟨areaIndex (2,6,8),true,(89113/500000)⟩,
    ⟨areaIndex (0,1,6),true,(76927/500000)⟩, ⟨areaIndex (0,4,6),true,(129189/500000)⟩, ⟨areaIndex (0,1,8),true,(390989/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(96407/250000)⟩, ⟨areaIndex (2,4,8),true,(545153/1000000)⟩, ⟨areaIndex (0,4,8),true,(120161/200000)⟩,
    ⟨areaIndex (4,6,9),true,(34373/200000)⟩, ⟨areaIndex (2,4,9),true,(232103/1000000)⟩, ⟨areaIndex (0,4,9),true,(32801/100000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 86,[35, 25, 34, 26, 299],⟨areaIndex (3,1,8),true,(467107/1000000)⟩⟩, ⟨.polynomial 100,[36, 25, 35, 58, 21],⟨areaIndex (0,3,5),true,(429527/1000000)⟩⟩,
    ⟨.polynomial 70,[352, 1, 36, 322, 300],⟨areaIndex (3,6,8),true,(146157/1000000)⟩⟩, ⟨.polynomial 115,[3, 17, 349, 28, 299],⟨areaIndex (3,4,7),true,(411223/1000000)⟩⟩,
    ⟨.polynomial 116,[8, 18, 350, 10, 300],⟨areaIndex (4,6,7),true,(97279/500000)⟩⟩, ⟨.polynomial 21,[31, 318, 328, 321, 291],⟨areaIndex (4,1,9),true,(106047/250000)⟩⟩,
    ⟨.polynomial 88,[4, 313, 37, 327, 28],⟨areaIndex (0,5,7),true,(32299/200000)⟩⟩, ⟨.polynomial 22,[37, 313, 337, 328, 45],⟨areaIndex (2,5,7),true,(191683/1000000)⟩⟩,
    ⟨.polynomial 24,[43, 324, 41, 7, 295],⟨areaIndex (0,1,8),true,(409319/1000000)⟩⟩, ⟨.polynomial 101,[35, 312, 28, 326, 25],⟨areaIndex (3,1,7),true,(256583/1000000)⟩⟩,
    ⟨.polynomial 26,[327, 54, 326, 313, 26],⟨areaIndex (1,7,8),true,(42437/250000)⟩⟩, ⟨.polynomial 117,[7, 318, 332, 25, 29],⟨areaIndex (4,5,7),true,(195923/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(195923/1000000)⟩, ⟨areaIndex (1,7,8),true,(42437/250000)⟩, ⟨areaIndex (3,1,7),true,(256583/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(409319/1000000)⟩, ⟨areaIndex (2,5,7),true,(191683/1000000)⟩, ⟨areaIndex (0,5,7),true,(32299/200000)⟩,
    ⟨areaIndex (4,1,9),true,(106047/250000)⟩, ⟨areaIndex (4,6,7),true,(97279/500000)⟩, ⟨areaIndex (3,4,7),true,(411223/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(146157/1000000)⟩, ⟨areaIndex (0,3,5),true,(429527/1000000)⟩, ⟨areaIndex (3,1,8),true,(467107/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 102,[333, 1, 2, 319, 30],⟨areaIndex (5,1,7),true,(4081/40000)⟩⟩, ⟨.polynomial 30,[47, 329, 4, 38, 309],⟨areaIndex (3,1,8),true,(487153/1000000)⟩⟩,
    ⟨.polynomial 30,[310, 34, 5, 39, 330],⟨areaIndex (0,3,8),false,(400113/1000000)⟩⟩, ⟨.polynomial 31,[6, 21, 359, 331, 311],⟨areaIndex (1,6,8),true,(306543/1000000)⟩⟩,
    ⟨.polynomial 35,[41, 5, 2, 30, 296],⟨areaIndex (3,7,8),true,(342877/1000000)⟩⟩, ⟨.polynomial 36,[42, 61, 3, 330, 297],⟨areaIndex (3,8,9),true,(133269/1000000)⟩⟩,
    ⟨.polynomial 36,[289, 298, 4, 331, 43],⟨areaIndex (1,8,9),false,(198611/1000000)⟩⟩, ⟨.polynomial 37,[44, 319, 2, 332, 290],⟨areaIndex (4,7,8),true,(416377/1000000)⟩⟩,
    ⟨.polynomial 118,[6, 320, 2, 9, 38],⟨areaIndex (1,8,9),true,(174793/1000000)⟩⟩, ⟨.polynomial 38,[27, 10, 1, 5, 301],⟨areaIndex (6,7,8),true,(2633/10000)⟩⟩,
    ⟨.polynomial 40,[51, 335, 61, 345, 293],⟨areaIndex (2,4,9),true,(245971/1000000)⟩⟩, ⟨.polynomial 41,[0, 328, 353, 336, 40],⟨areaIndex (2,8,9),true,(114363/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(114363/500000)⟩, ⟨areaIndex (2,4,9),true,(245971/1000000)⟩, ⟨areaIndex (6,7,8),true,(2633/10000)⟩,
    ⟨areaIndex (1,8,9),true,(174793/1000000)⟩, ⟨areaIndex (4,7,8),true,(416377/1000000)⟩, ⟨areaIndex (1,8,9),false,(198611/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(133269/1000000)⟩, ⟨areaIndex (3,7,8),true,(342877/1000000)⟩, ⟨areaIndex (1,6,8),true,(306543/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(400113/1000000)⟩, ⟨areaIndex (3,1,8),true,(487153/1000000)⟩, ⟨areaIndex (5,1,7),true,(4081/40000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 92,[347, 329, 45, 337, 295],⟨areaIndex (4,5,9),true,(342773/1000000)⟩⟩, ⟨.polynomial 92,[296, 42, 348, 330, 338],⟨areaIndex (3,5,9),false,(63509/125000)⟩⟩,
    ⟨.polynomial 106,[297, 42, 349, 5, 339],⟨areaIndex (3,1,9),false,(113599/200000)⟩⟩, ⟨.polynomial 43,[21, 327, 340, 330, 8],⟨areaIndex (4,7,9),true,(121087/500000)⟩⟩,
    ⟨.polynomial 45,[378, 31, 348],⟨areaIndex (0,3,1),true,(169927/500000)⟩⟩, ⟨.polynomial 119,[0, 14, 15],⟨areaIndex (0,1,8),true,(213447/500000)⟩⟩,
    ⟨.polynomial 79,[380, 374, 27],⟨areaIndex (0,3,8),true,(332157/1000000)⟩⟩, ⟨.polynomial 120,[377, 24, 19],⟨areaIndex (0,4,5),true,(225209/500000)⟩⟩,
    ⟨.polynomial 94,[328, 2, 348],⟨areaIndex (0,4,1),true,(98857/250000)⟩⟩, ⟨.polynomial 48,[326, 25, 21],⟨areaIndex (2,4,7),false,(254347/500000)⟩⟩,
    ⟨.polynomial 121,[368, 363, 29],⟨areaIndex (2,4,7),true,(190279/500000)⟩⟩, ⟨.polynomial 121,[369, 1, 364],⟨areaIndex (4,6,7),false,(161347/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,6,7),false,(161347/500000)⟩, ⟨areaIndex (2,4,7),true,(190279/500000)⟩, ⟨areaIndex (2,4,7),false,(254347/500000)⟩,
    ⟨areaIndex (0,4,1),true,(98857/250000)⟩, ⟨areaIndex (0,4,5),true,(225209/500000)⟩, ⟨areaIndex (0,3,8),true,(332157/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(213447/500000)⟩, ⟨areaIndex (0,3,1),true,(169927/500000)⟩, ⟨areaIndex (4,7,9),true,(121087/500000)⟩,
    ⟨areaIndex (3,1,9),false,(113599/200000)⟩, ⟨areaIndex (3,5,9),false,(63509/125000)⟩, ⟨areaIndex (4,5,9),true,(342773/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 49,[13, 12, 349],⟨areaIndex (2,4,8),true,(567697/1000000)⟩⟩, ⟨.polynomial 122,[38, 327, 39],⟨areaIndex (5,6,8),false,(274997/500000)⟩⟩,
    ⟨.polynomial 107,[30, 328, 345],⟨areaIndex (2,7,8),false,(611617/1000000)⟩⟩, ⟨.polynomial 123,[368, 41, 17],⟨areaIndex (2,7,8),true,(267263/500000)⟩⟩,
    ⟨.polynomial 123,[369, 1, 18],⟨areaIndex (2,6,8),false,(255317/1000000)⟩⟩, ⟨.polynomial 123,[370, 43, 2],⟨areaIndex (6,7,8),false,(340391/1000000)⟩⟩,
    ⟨.polynomial 51,[328, 28, 358],⟨areaIndex (3,4,1),true,(212223/250000)⟩⟩, ⟨.polynomial 83,[366, 25, 356],⟨areaIndex (3,4,8),true,(319269/1000000)⟩⟩,
    ⟨.polynomial 124,[66, 30, 57],⟨areaIndex (3,5,1),true,(66979/250000)⟩⟩, ⟨.polynomial 84,[366, 28, 352],⟨areaIndex (3,5,8),true,(528877/1000000)⟩⟩,
    ⟨.polynomial 109,[367, 20, 352],⟨areaIndex (3,7,9),false,(40259/125000)⟩⟩, ⟨.polynomial 110,[21, 318, 352],⟨areaIndex (3,5,8),false,(561333/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(561333/1000000)⟩, ⟨areaIndex (3,7,9),false,(40259/125000)⟩, ⟨areaIndex (3,5,8),true,(528877/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(66979/250000)⟩, ⟨areaIndex (3,4,8),true,(319269/1000000)⟩, ⟨areaIndex (3,4,1),true,(212223/250000)⟩,
    ⟨areaIndex (6,7,8),false,(340391/1000000)⟩, ⟨areaIndex (2,6,8),false,(255317/1000000)⟩, ⟨areaIndex (2,7,8),true,(267263/500000)⟩,
    ⟨areaIndex (2,7,8),false,(611617/1000000)⟩, ⟨areaIndex (5,6,8),false,(274997/500000)⟩, ⟨areaIndex (2,4,8),true,(567697/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 110,[2, 319, 353],⟨areaIndex (3,5,9),true,(14863/31250)⟩⟩, ⟨.polynomial 125,[35, 67, 38],⟨areaIndex (3,1,7),true,(53657/200000)⟩⟩,
    ⟨.polynomial 52,[23, 321, 29],⟨areaIndex (3,1,8),false,(539463/1000000)⟩⟩, ⟨.polynomial 111,[4, 322, 351],⟨areaIndex (3,7,8),false,(375333/1000000)⟩⟩,
    ⟨.polynomial 126,[334, 40, 39],⟨areaIndex (4,1,7),true,(22557/200000)⟩⟩, ⟨.polynomial 85,[335, 69, 65],⟨areaIndex (4,5,9),false,(47097/125000)⟩⟩,
    ⟨.polynomial 54,[29, 367, 359],⟨areaIndex (4,5,8),true,(528773/1000000)⟩⟩, ⟨.polynomial 127,[2, 27, 358],⟨areaIndex (4,1,9),true,(447959/1000000)⟩⟩,
    ⟨.polynomial 56,[0, 369, 35],⟨areaIndex (4,1,8),true,(89469/125000)⟩⟩, ⟨.polynomial 56,[337, 370, 36],⟨areaIndex (4,1,9),false,(232789/500000)⟩⟩,
    ⟨.polynomial 58,[30, 371, 358],⟨areaIndex (4,7,8),true,(214087/500000)⟩⟩, ⟨.polynomial 1,[24, 51, 47],⟨areaIndex (2,4,5),true,(192041/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(192041/250000)⟩, ⟨areaIndex (4,7,8),true,(214087/500000)⟩, ⟨areaIndex (4,1,9),false,(232789/500000)⟩,
    ⟨areaIndex (4,1,8),true,(89469/125000)⟩, ⟨areaIndex (4,1,9),true,(447959/1000000)⟩, ⟨areaIndex (4,5,8),true,(528773/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(47097/125000)⟩, ⟨areaIndex (4,1,7),true,(22557/200000)⟩, ⟨areaIndex (3,7,8),false,(375333/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(539463/1000000)⟩, ⟨areaIndex (3,1,7),true,(53657/200000)⟩, ⟨areaIndex (3,5,9),true,(14863/31250)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 128,[52, 20, 367],⟨areaIndex (2,5,8),true,(819209/1000000)⟩⟩, ⟨.polynomial 129,[3, 33, 364],⟨areaIndex (4,1,7),false,(32601/250000)⟩⟩,
    ⟨.polynomial 129,[4, 9, 365],⟨areaIndex (4,7,9),false,(259793/1000000)⟩⟩, ⟨.polynomial 130,[397, 23, 26, 392, 22],⟨areaIndex (2,4,7),true,(25093/62500)⟩⟩,
    ⟨.polynomial 130,[398, 24, 27, 393, 30],⟨areaIndex (2,6,8),true,(201509/1000000)⟩⟩, ⟨.polynomial 114,[57, 0, 4, 394, 26],⟨areaIndex (2,5,6),true,(187719/1000000)⟩⟩,
    ⟨.polynomial 86,[37, 22, 35, 23, 15],⟨areaIndex (0,3,4),true,(180953/250000)⟩⟩, ⟨.polynomial 86,[38, 23, 36, 24, 366],⟨areaIndex (3,1,8),true,(61733/125000)⟩⟩,
    ⟨.polynomial 86,[367, 17, 37, 25, 24],⟨areaIndex (0,3,1),false,(18111/40000)⟩⟩, ⟨.polynomial 70,[419, 1, 38, 389, 0],⟨areaIndex (3,6,8),true,(2651/15625)⟩⟩,
    ⟨.polynomial 87,[25, 0, 24, 390, 19],⟨areaIndex (3,5,6),true,(43859/250000)⟩⟩, ⟨.polynomial 131,[391, 54, 21, 1, 20],⟨areaIndex (3,6,7),true,(71743/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(71743/500000)⟩, ⟨areaIndex (3,5,6),true,(43859/250000)⟩, ⟨areaIndex (3,6,8),true,(2651/15625)⟩,
    ⟨areaIndex (0,3,1),false,(18111/40000)⟩, ⟨areaIndex (3,1,8),true,(61733/125000)⟩, ⟨areaIndex (0,3,4),true,(180953/250000)⟩,
    ⟨areaIndex (2,5,6),true,(187719/1000000)⟩, ⟨areaIndex (2,6,8),true,(201509/1000000)⟩, ⟨areaIndex (2,4,7),true,(25093/62500)⟩,
    ⟨areaIndex (4,7,9),false,(259793/1000000)⟩, ⟨areaIndex (4,1,7),false,(32601/250000)⟩, ⟨areaIndex (2,5,8),true,(819209/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 132,[5, 17, 40, 28, 368],⟨areaIndex (3,4,5),true,(725791/1000000)⟩⟩, ⟨.polynomial 133,[6, 16, 40, 29, 369],⟨areaIndex (3,4,1),true,(888143/1000000)⟩⟩,
    ⟨.polynomial 115,[7, 15, 420, 30, 370],⟨areaIndex (3,4,7),true,(234063/500000)⟩⟩, ⟨.polynomial 21,[1, 388, 398, 18, 361],⟨areaIndex (4,1,9),true,(448931/1000000)⟩⟩,
    ⟨.polynomial 134,[362, 13, 399, 17, 389],⟨areaIndex (3,4,7),false,(499987/1000000)⟩⟩, ⟨.polynomial 135,[359, 14, 23, 15, 1],⟨areaIndex (4,5,7),false,(216597/1000000)⟩⟩,
    ⟨.polynomial 136,[12, 32, 17, 7, 40],⟨areaIndex (2,3,5),true,(441821/1000000)⟩⟩, ⟨.polynomial 137,[13, 30, 409, 8, 373],⟨areaIndex (5,6,9),true,(82387/200000)⟩⟩,
    ⟨.polynomial 138,[1, 387, 19, 401, 32],⟨areaIndex (2,5,7),true,(208923/1000000)⟩⟩, ⟨.polynomial 23,[371, 3, 21, 388, 26],⟨areaIndex (2,5,7),false,(232041/1000000)⟩⟩,
    ⟨.polynomial 139,[1, 387, 412, 389, 372],⟨areaIndex (5,7,9),true,(93687/1000000)⟩⟩, ⟨.polynomial 140,[10, 390, 404, 28, 35],⟨areaIndex (4,5,7),true,(51963/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(51963/250000)⟩, ⟨areaIndex (5,7,9),true,(93687/1000000)⟩, ⟨areaIndex (2,5,7),false,(232041/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(208923/1000000)⟩, ⟨areaIndex (5,6,9),true,(82387/200000)⟩, ⟨areaIndex (2,3,5),true,(441821/1000000)⟩,
    ⟨areaIndex (4,5,7),false,(216597/1000000)⟩, ⟨areaIndex (3,4,7),false,(499987/1000000)⟩, ⟨areaIndex (4,1,9),true,(448931/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(234063/500000)⟩, ⟨areaIndex (3,4,1),true,(888143/1000000)⟩, ⟨areaIndex (3,4,5),true,(725791/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 141,[13, 1, 405, 4, 58],⟨areaIndex (5,6,7),true,(13469/125000)⟩⟩, ⟨.polynomial 142,[21, 13, 414, 10, 49],⟨areaIndex (2,3,7),true,(62687/200000)⟩⟩,
    ⟨.polynomial 143,[0, 27, 22, 69, 9],⟨areaIndex (2,7,8),true,(108749/200000)⟩⟩, ⟨.polynomial 144,[1, 394, 0, 408, 35],⟨areaIndex (2,5,7),true,(26549/125000)⟩⟩,
    ⟨.polynomial 145,[24, 3, 417, 4, 6],⟨areaIndex (4,6,7),true,(134871/500000)⟩⟩, ⟨.polynomial 146,[25, 396, 1, 30, 11],⟨areaIndex (2,7,8),true,(592247/1000000)⟩⟩,
    ⟨.polynomial 146,[26, 397, 2, 31, 51],⟨areaIndex (4,5,7),true,(209737/1000000)⟩⟩, ⟨.polynomial 146,[52, 13, 27, 398, 32],⟨areaIndex (2,5,7),false,(222191/1000000)⟩⟩,
    ⟨.polynomial 147,[0, 50, 421, 399, 2],⟨areaIndex (5,6,7),false,(1131/10000)⟩⟩, ⟨.polynomial 148,[414, 4, 21, 2, 0],⟨areaIndex (3,4,7),true,(487889/1000000)⟩⟩,
    ⟨.polynomial 117,[0, 401, 415, 35, 16],⟨areaIndex (3,7,8),true,(24583/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24583/62500)⟩, ⟨areaIndex (3,4,7),true,(487889/1000000)⟩, ⟨areaIndex (5,6,7),false,(1131/10000)⟩,
    ⟨areaIndex (2,5,7),false,(222191/1000000)⟩, ⟨areaIndex (4,5,7),true,(209737/1000000)⟩, ⟨areaIndex (2,7,8),true,(592247/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(134871/500000)⟩, ⟨areaIndex (2,5,7),true,(26549/125000)⟩, ⟨areaIndex (2,7,8),true,(108749/200000)⟩,
    ⟨areaIndex (2,3,7),true,(62687/200000)⟩, ⟨areaIndex (5,6,7),true,(13469/125000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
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
  exact false_of_endpoints (l := 0) (u := 43)
    (index := areaIndex (3,7,8)) (low := (24583/62500)) (high := (375333/1000000)) hb30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmpm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
