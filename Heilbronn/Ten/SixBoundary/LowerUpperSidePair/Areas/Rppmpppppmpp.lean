module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpppppmpp

/-! Scalar-area row `rppmpppppmpp` of the six-contact BIRR proof. -/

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

namespace rppmpppppmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,9),false,(22417750204943/39359031250000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩,
    ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩,
    ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,5,9),false,(182980310857/252545969500)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(279/1000)⟩, ⟨areaIndex (1,6,8),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
    ⟨areaIndex (5,6,8),true,(279/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(279/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,9) false ((22417750204943/39359031250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC060 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,5,9) false ((182980310857/252545969500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC055 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,3,5) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,5,9) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,4,5) 7)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (3,4,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (3,5,8) 7)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.fan (4,5,8) 9)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨2,0,5,1,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨2,3,5,8,9⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨2,4,5,6,7⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨2,4,5,6,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨2,5,6,7,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,2,5,1,7⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨4,2,3,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨5,0,2,1,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨5,2,3,7,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨5,2,4,1,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨5,2,4,7,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨6,0,3,1,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨6,0,3,1,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,2,4,5,7⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨6,2,5,7,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨6,2,5,7,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨7,2,3,5,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨8,2,3,4,5⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.plucker ⟨8,2,3,4,9⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨8,2,4,5,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨8,2,5,1,7⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,2,5,1,7⟩)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (0,3,6,8))

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.affine (2,3,5,6))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (2,3,7,8))

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.affine (2,4,5,7))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (2,4,6,7))

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.affine (2,4,8,9))

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.affine (2,5,7,9))

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.affine (3,5,7,8))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (3,1,7,8))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (3,1,8,9))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.affine (4,5,8,9))

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.affine (4,6,8,9))

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.affine (4,7,8,9))

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.affine (5,6,7,8))

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.affine (5,6,7,9))

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.quad (0,3,8,9) [6] true)

def clause60 : Clause := [(rel60.index facts true).getD []]

def terms61 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply signed_clause hs terms61 _ (by decide +kernel)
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
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel62 : Relation := (.fan (0,2,9) 6)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (0,4,8) 9)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.fan (0,5,9) 7)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.fan (2,4,8) 9)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.fan (3,5,9) 7)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.fan (4,7,8) 9)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨2,4,5,6,9⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨2,5,1,7,9⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨3,0,1,6,9⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨5,2,3,1,7⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨7,0,3,5,9⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨7,2,3,5,1⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.affine (0,3,4,6))

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.affine (0,3,6,7))

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.affine (0,3,6,9))

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.affine (0,4,8,9))

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (0,5,7,8))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.affine (2,6,7,8))

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.affine (3,4,8,9))

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.fan (2,7,9) 6)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨5,4,1,7,8⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨8,0,4,6,7⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.affine (2,5,7,8))

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.affine (2,6,7,9))

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.affine (3,5,8,9))

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.affine (4,5,6,7))

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.fan (2,5,8) 7)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨2,3,4,6,7⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.affine (2,3,6,7))

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (3,4,5,7))

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨1,2,7,8,9⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.fan (2,1,9) 7)

def clause112 : Clause := [(rel112.index facts false).getD []]

def rel113 : Relation := (.plucker ⟨4,2,5,1,7⟩)

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.plucker ⟨7,2,5,1,8⟩)

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause116 : Clause := [(rel116.index facts true).getD []]

def rel117 : Relation := (.plucker ⟨7,4,5,1,8⟩)

def clause117 : Clause := [(rel117.index facts true).getD []]

def rel118 : Relation := (.plucker ⟨7,4,5,6,8⟩)

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.fan (2,5,8) 6)

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.plucker ⟨2,4,5,7,8⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.plucker ⟨2,4,6,7,8⟩)

def clause121 : Clause := [(rel121.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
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
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,9) [6] true (by decide +kernel),
    clause61_holds p hs,
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 false (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 true (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[24, 82, 48],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[20, 72, 51],⟨areaIndex (2,5,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 2,[19, 65, 45],⟨areaIndex (2,4,7),false,(7103/10000)⟩⟩, ⟨.polynomial 3,[16, 59, 36],⟨areaIndex (2,5,7),false,(419573/1000000)⟩⟩,
    ⟨.polynomial 3,[17, 67, 37],⟨areaIndex (2,7,9),false,(605573/1000000)⟩⟩, ⟨.polynomial 4,[15, 54, 48],⟨areaIndex (3,4,7),false,(334769/500000)⟩⟩,
    ⟨.polynomial 5,[15, 58, 46],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 6,[15, 56, 41],⟨areaIndex (3,7,8),false,(201267/500000)⟩⟩,
    ⟨.polynomial 7,[13, 48, 40],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩, ⟨.polynomial 8,[94, 70, 92, 73, 20],⟨areaIndex (0,2,5),true,(107373/1000000)⟩⟩,
    ⟨.polynomial 9,[83, 65, 79, 71, 24],⟨areaIndex (2,3,9),true,(50479/500000)⟩⟩, ⟨.polynomial 10,[79, 70, 78, 74, 8],⟨areaIndex (2,5,6),true,(51521/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(51521/500000)⟩, ⟨areaIndex (2,3,9),true,(50479/500000)⟩, ⟨areaIndex (0,2,5),true,(107373/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,7,8),false,(201267/500000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,4,7),false,(334769/500000)⟩, ⟨areaIndex (2,7,9),false,(605573/1000000)⟩, ⟨areaIndex (2,5,7),false,(419573/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(7103/10000)⟩, ⟨areaIndex (2,5,6),false,(3263/10000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[79, 74, 77, 0, 29],⟨areaIndex (2,6,8),true,(26021/250000)⟩⟩, ⟨.polynomial 12,[76, 71, 74, 72, 8],⟨areaIndex (2,5,6),true,(60431/500000)⟩⟩,
    ⟨.polynomial 13,[84, 67, 83, 68, 6],⟨areaIndex (2,3,4),true,(214863/1000000)⟩⟩, ⟨.polynomial 13,[85, 68, 84, 69, 35],⟨areaIndex (3,7,8),true,(186137/1000000)⟩⟩,
    ⟨.polynomial 14,[88, 65, 86, 67, 35],⟨areaIndex (3,1,7),true,(6331/62500)⟩⟩, ⟨.polynomial 15,[2, 59, 85, 70, 32],⟨areaIndex (3,4,5),true,(389971/1000000)⟩⟩,
    ⟨.polynomial 16,[3, 59, 84, 71, 33],⟨areaIndex (3,4,7),true,(3311/15625)⟩⟩, ⟨.polynomial 17,[1, 59, 71, 61, 28],⟨areaIndex (4,5,9),true,(37449/200000)⟩⟩,
    ⟨.polynomial 18,[10, 58, 97, 81, 41],⟨areaIndex (2,5,1),true,(102861/1000000)⟩⟩, ⟨.polynomial 19,[94, 54, 82, 70, 28],⟨areaIndex (2,5,7),true,(19859/125000)⟩⟩,
    ⟨.polynomial 20,[1, 64, 84, 67, 39],⟨areaIndex (5,1,8),true,(104027/1000000)⟩⟩, ⟨.polynomial 21,[2, 3, 84, 68, 40],⟨areaIndex (5,1,9),true,(93497/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(93497/1000000)⟩, ⟨areaIndex (5,1,8),true,(104027/1000000)⟩, ⟨areaIndex (2,5,7),true,(19859/125000)⟩,
    ⟨areaIndex (2,5,1),true,(102861/1000000)⟩, ⟨areaIndex (4,5,9),true,(37449/200000)⟩, ⟨areaIndex (3,4,7),true,(3311/15625)⟩,
    ⟨areaIndex (3,4,5),true,(389971/1000000)⟩, ⟨areaIndex (3,1,7),true,(6331/62500)⟩, ⟨areaIndex (3,7,8),true,(186137/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(214863/1000000)⟩, ⟨areaIndex (2,5,6),true,(60431/500000)⟩, ⟨areaIndex (2,6,8),true,(26021/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[92, 58, 2, 66, 38],⟨areaIndex (4,5,7),true,(121463/1000000)⟩⟩, ⟨.polynomial 23,[107, 56, 100, 73, 24],⟨areaIndex (3,6,8),true,(27183/250000)⟩⟩,
    ⟨.polynomial 24,[108, 56, 100, 74, 25],⟨areaIndex (3,6,9),true,(27183/250000)⟩⟩, ⟨.polynomial 25,[94, 64, 86, 71, 25],⟨areaIndex (4,6,7),true,(4241/40000)⟩⟩,
    ⟨.polynomial 26,[87, 64, 15, 65, 26],⟨areaIndex (6,7,8),true,(1706/15625)⟩⟩, ⟨.polynomial 27,[88, 64, 87, 66, 27],⟨areaIndex (6,7,9),true,(4241/40000)⟩⟩,
    ⟨.polynomial 28,[111, 71, 108, 14, 24],⟨areaIndex (0,7,8),true,(28423/200000)⟩⟩, ⟨.polynomial 29,[112, 65, 0, 80, 23],⟨areaIndex (0,5,7),true,(24323/250000)⟩⟩,
    ⟨.polynomial 30,[102, 65, 88, 81, 28],⟨areaIndex (3,7,9),true,(61841/500000)⟩⟩, ⟨.polynomial 31,[113, 59, 2, 79, 25],⟨areaIndex (0,8,9),true,(24323/250000)⟩⟩,
    ⟨.polynomial 32,[103, 76, 96, 87, 42],⟨areaIndex (2,4,8),true,(93271/250000)⟩⟩, ⟨.polynomial 33,[50, 28, 104, 75, 88],⟨areaIndex (2,8,9),false,(2479/8000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(2479/8000)⟩, ⟨areaIndex (2,4,8),true,(93271/250000)⟩, ⟨areaIndex (0,8,9),true,(24323/250000)⟩,
    ⟨areaIndex (3,7,9),true,(61841/500000)⟩, ⟨areaIndex (0,5,7),true,(24323/250000)⟩, ⟨areaIndex (0,7,8),true,(28423/200000)⟩,
    ⟨areaIndex (6,7,9),true,(4241/40000)⟩, ⟨areaIndex (6,7,8),true,(1706/15625)⟩, ⟨areaIndex (4,6,7),true,(4241/40000)⟩,
    ⟨areaIndex (3,6,9),true,(27183/250000)⟩, ⟨areaIndex (3,6,8),true,(27183/250000)⟩, ⟨areaIndex (4,5,7),true,(121463/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[1, 68, 98, 76, 41],⟨areaIndex (2,8,9),true,(75393/500000)⟩⟩, ⟨.polynomial 35,[99, 66, 94, 14, 49],⟨areaIndex (5,7,8),true,(100913/1000000)⟩⟩,
    ⟨.polynomial 36,[117, 78, 4, 90, 31],⟨areaIndex (0,4,9),true,(47853/200000)⟩⟩, ⟨.polynomial 37,[0, 71, 115, 79, 30],⟨areaIndex (0,8,9),true,(20417/200000)⟩⟩,
    ⟨.polynomial 38,[29, 80, 3, 92, 33],⟨areaIndex (2,4,9),true,(160071/1000000)⟩⟩, ⟨.polynomial 39,[0, 73, 102, 81, 32],⟨areaIndex (2,8,9),true,(168231/1000000)⟩⟩,
    ⟨.polynomial 39,[1, 74, 103, 82, 6],⟨areaIndex (4,5,9),true,(64081/250000)⟩⟩, ⟨.polynomial 40,[104, 71, 99, 19, 54],⟨areaIndex (5,7,9),true,(53769/500000)⟩⟩,
    ⟨.polynomial 41,[104, 76, 2, 20, 57],⟨areaIndex (1,8,9),true,(101407/1000000)⟩⟩, ⟨.polynomial 42,[97, 72, 18, 85, 38],⟨areaIndex (4,6,9),true,(128271/1000000)⟩⟩,
    ⟨.polynomial 43,[98, 72, 13, 86, 39],⟨areaIndex (4,7,9),true,(137777/1000000)⟩⟩, ⟨.polynomial 44,[129, 122, 21],⟨areaIndex (0,3,8),true,(73683/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(73683/250000)⟩, ⟨areaIndex (4,7,9),true,(137777/1000000)⟩, ⟨areaIndex (4,6,9),true,(128271/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(101407/1000000)⟩, ⟨areaIndex (5,7,9),true,(53769/500000)⟩, ⟨areaIndex (4,5,9),true,(64081/250000)⟩,
    ⟨areaIndex (2,8,9),true,(168231/1000000)⟩, ⟨areaIndex (2,4,9),true,(160071/1000000)⟩, ⟨areaIndex (0,8,9),true,(20417/200000)⟩,
    ⟨areaIndex (0,4,9),true,(47853/200000)⟩, ⟨areaIndex (5,7,8),true,(100913/1000000)⟩, ⟨areaIndex (2,8,9),true,(75393/500000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 45,[119, 34, 98],⟨areaIndex (2,3,5),true,(153431/500000)⟩⟩, ⟨.polynomial 46,[119, 67, 33],⟨areaIndex (2,7,8),true,(325637/1000000)⟩⟩,
    ⟨.polynomial 47,[67, 28, 25],⟨areaIndex (2,4,7),false,(123193/200000)⟩⟩, ⟨.polynomial 48,[118, 110, 23],⟨areaIndex (2,4,7),true,(11681/40000)⟩⟩,
    ⟨.polynomial 49,[11, 10, 92],⟨areaIndex (2,4,8),true,(210651/500000)⟩⟩, ⟨.polynomial 50,[31, 66, 9],⟨areaIndex (2,7,9),false,(525163/1000000)⟩⟩,
    ⟨.polynomial 51,[103, 62, 16],⟨areaIndex (3,7,8),false,(394621/1000000)⟩⟩, ⟨.polynomial 51,[104, 39, 17],⟨areaIndex (3,5,8),true,(7601/20000)⟩⟩,
    ⟨.polynomial 52,[39, 40, 85],⟨areaIndex (3,1,8),true,(380433/1000000)⟩⟩, ⟨.polynomial 53,[0, 50, 12],⟨areaIndex (3,1,9),true,(335579/1000000)⟩⟩,
    ⟨.polynomial 54,[15, 98, 90],⟨areaIndex (4,5,8),true,(110581/250000)⟩⟩, ⟨.polynomial 55,[13, 99, 86],⟨areaIndex (4,6,8),true,(314271/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(314271/1000000)⟩, ⟨areaIndex (4,5,8),true,(110581/250000)⟩, ⟨areaIndex (3,1,9),true,(335579/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(380433/1000000)⟩, ⟨areaIndex (3,5,8),true,(7601/20000)⟩, ⟨areaIndex (3,7,8),false,(394621/1000000)⟩,
    ⟨areaIndex (2,7,9),false,(525163/1000000)⟩, ⟨areaIndex (2,4,8),true,(210651/500000)⟩, ⟨areaIndex (2,4,7),true,(11681/40000)⟩,
    ⟨areaIndex (2,4,7),false,(123193/200000)⟩, ⟨areaIndex (2,7,8),true,(325637/1000000)⟩, ⟨areaIndex (2,3,5),true,(153431/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 56,[13, 100, 86],⟨areaIndex (4,7,8),true,(323777/1000000)⟩⟩, ⟨.polynomial 57,[98, 23, 32],⟨areaIndex (5,6,8),true,(303097/1000000)⟩⟩,
    ⟨.polynomial 58,[99, 18, 32],⟨areaIndex (5,6,9),true,(306563/1000000)⟩⟩, ⟨.polynomial 59,[72],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 60,[57],⟨areaIndex (0,3,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[146, 143, 34, 68, 67, 66, 65],⟨areaIndex (0,7,9),true,(78561/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[18, 88, 69, 68, 67, 66],⟨areaIndex (0,8,9),false,(7793/31250)⟩⟩, ⟨.polynomial 61,[2, 27],⟨areaIndex (0,4,9),true,(121447/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[53, 15, 71, 70, 69, 68],⟨areaIndex (2,4,9),true,(173499/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[140, 136, 56, 72, 71, 70, 69],⟨areaIndex (2,6,9),true,(48011/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[140, 18, 20, 73, 72, 71, 70],⟨areaIndex (2,7,9),true,(295271/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[140, 86, 74, 73, 72, 71],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (2,7,9),true,(295271/1000000)⟩, ⟨areaIndex (2,6,9),true,(48011/500000)⟩,
    ⟨areaIndex (2,4,9),true,(173499/1000000)⟩, ⟨areaIndex (0,4,9),true,(121447/500000)⟩, ⟨areaIndex (0,8,9),false,(7793/31250)⟩,
    ⟨areaIndex (0,7,9),true,(78561/500000)⟩, ⟨areaIndex (0,3,9),true,(302739/1000000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(306563/1000000)⟩, ⟨areaIndex (5,6,8),true,(303097/1000000)⟩, ⟨areaIndex (4,7,8),true,(323777/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[82, 80, 75, 74, 73, 72],⟨areaIndex (3,5,9),false,(54939/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, false⟩,[54, 12, 76, 75, 74, 73],⟨areaIndex (4,7,9),true,(73047/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[125, 119, 51, 77, 76, 75, 74],⟨areaIndex (5,1,9),true,(96007/1000000)⟩⟩, ⟨.polynomial 62,[159, 149, 5],⟨areaIndex (0,2,9),true,(141011/500000)⟩⟩,
    ⟨.polynomial 63,[8, 36, 116],⟨areaIndex (0,4,8),true,(437979/1000000)⟩⟩, ⟨.polynomial 64,[45, 11, 33],⟨areaIndex (0,5,9),true,(11311/31250)⟩⟩,
    ⟨.polynomial 65,[9, 36, 118],⟨areaIndex (2,4,8),true,(43473/100000)⟩⟩, ⟨.polynomial 3,[92, 8, 35],⟨areaIndex (2,5,7),false,(97191/250000)⟩⟩,
    ⟨.polynomial 66,[7, 129, 36],⟨areaIndex (3,7,9),false,(87213/250000)⟩⟩, ⟨.polynomial 67,[7, 121, 107],⟨areaIndex (4,7,8),true,(166047/500000)⟩⟩,
    ⟨.polynomial 68,[18, 157, 164, 5, 105],⟨areaIndex (0,4,6),true,(451/2500)⟩⟩, ⟨.polynomial 69,[164, 6, 35, 161, 108],⟨areaIndex (0,7,8),true,(189221/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(189221/1000000)⟩, ⟨areaIndex (0,4,6),true,(451/2500)⟩, ⟨areaIndex (4,7,8),true,(166047/500000)⟩,
    ⟨areaIndex (3,7,9),false,(87213/250000)⟩, ⟨areaIndex (2,5,7),false,(97191/250000)⟩, ⟨areaIndex (2,4,8),true,(43473/100000)⟩,
    ⟨areaIndex (0,5,9),true,(11311/31250)⟩, ⟨areaIndex (0,4,8),true,(437979/1000000)⟩, ⟨areaIndex (0,2,9),true,(141011/500000)⟩,
    ⟨areaIndex (5,1,9),true,(96007/1000000)⟩, ⟨areaIndex (4,7,9),true,(73047/500000)⟩, ⟨areaIndex (3,5,9),false,(54939/100000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 70,[166, 0, 165, 159, 107],⟨areaIndex (0,6,7),true,(49703/500000)⟩⟩, ⟨.polynomial 8,[170, 146, 9, 64, 96],⟨areaIndex (0,2,5),true,(111007/1000000)⟩⟩,
    ⟨.polynomial 10,[154, 145, 153, 64, 35],⟨areaIndex (2,5,6),true,(2012/15625)⟩⟩, ⟨.polynomial 11,[154, 149, 8, 0, 104],⟨areaIndex (2,6,8),true,(26893/200000)⟩⟩,
    ⟨.polynomial 71,[155, 149, 19, 1, 105],⟨areaIndex (2,6,9),true,(19387/200000)⟩⟩, ⟨.polynomial 72,[68, 18, 67, 149, 102],⟨areaIndex (2,1,7),true,(177657/1000000)⟩⟩,
    ⟨.polynomial 12,[68, 1, 151, 149, 36],⟨areaIndex (2,5,6),true,(152223/1000000)⟩⟩, ⟨.polynomial 73,[173, 34, 43, 139, 115],⟨areaIndex (3,6,8),true,(6227/50000)⟩⟩,
    ⟨.polynomial 74,[174, 34, 27, 140, 116],⟨areaIndex (3,6,9),true,(7359/62500)⟩⟩, ⟨.polynomial 13,[163, 146, 162, 74, 38],⟨areaIndex (2,3,4),true,(123597/500000)⟩⟩,
    ⟨.polynomial 13,[164, 147, 163, 75, 114],⟨areaIndex (3,7,8),true,(13121/62500)⟩⟩, ⟨.polynomial 75,[12, 13, 173, 35, 117],⟨areaIndex (4,6,7),true,(30717/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(30717/250000)⟩, ⟨areaIndex (3,7,8),true,(13121/62500)⟩, ⟨areaIndex (2,3,4),true,(123597/500000)⟩,
    ⟨areaIndex (3,6,9),true,(7359/62500)⟩, ⟨areaIndex (3,6,8),true,(6227/50000)⟩, ⟨areaIndex (2,5,6),true,(152223/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(177657/1000000)⟩, ⟨areaIndex (2,6,9),true,(19387/200000)⟩, ⟨areaIndex (2,6,8),true,(26893/200000)⟩,
    ⟨areaIndex (2,5,6),true,(2012/15625)⟩, ⟨areaIndex (0,2,5),true,(111007/1000000)⟩, ⟨areaIndex (0,6,7),true,(49703/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 76,[2, 36, 163, 149, 111],⟨areaIndex (3,4,6),true,(159377/1000000)⟩⟩, ⟨.polynomial 16,[3, 15, 45, 150, 112],⟨areaIndex (3,4,7),true,(5031/20000)⟩⟩,
    ⟨.polynomial 77,[4, 138, 19, 150, 107],⟨areaIndex (2,4,9),true,(190871/1000000)⟩⟩, ⟨.polynomial 18,[13, 24, 176, 160, 120],⟨areaIndex (2,5,1),true,(25947/250000)⟩⟩,
    ⟨.polynomial 78,[51, 139, 0, 149, 20],⟨areaIndex (3,5,1),true,(19647/200000)⟩⟩, ⟨.polynomial 19,[52, 57, 162, 150, 28],⟨areaIndex (2,5,7),true,(22193/125000)⟩⟩,
    ⟨.polynomial 20,[2, 43, 164, 147, 119],⟨areaIndex (5,1,8),true,(30807/250000)⟩⟩, ⟨.polynomial 21,[3, 60, 164, 148, 120],⟨areaIndex (5,1,9),true,(10169/100000)⟩⟩,
    ⟨.polynomial 26,[163, 42, 16, 141, 102],⟨areaIndex (6,7,8),true,(124711/1000000)⟩⟩, ⟨.polynomial 27,[164, 42, 16, 142, 103],⟨areaIndex (6,7,9),true,(57501/500000)⟩⟩,
    ⟨.polynomial 79,[187, 62, 40, 155, 25],⟨areaIndex (0,5,7),true,(31973/250000)⟩⟩, ⟨.polynomial 80,[177, 146, 17, 156, 27],⟨areaIndex (3,1,7),true,(109241/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,1,7),true,(109241/1000000)⟩, ⟨areaIndex (0,5,7),true,(31973/250000)⟩, ⟨areaIndex (6,7,9),true,(57501/500000)⟩,
    ⟨areaIndex (6,7,8),true,(124711/1000000)⟩, ⟨areaIndex (5,1,9),true,(10169/100000)⟩, ⟨areaIndex (5,1,8),true,(30807/250000)⟩,
    ⟨areaIndex (2,5,7),true,(22193/125000)⟩, ⟨areaIndex (3,5,1),true,(19647/200000)⟩, ⟨areaIndex (2,5,1),true,(25947/250000)⟩,
    ⟨areaIndex (2,4,9),true,(190871/1000000)⟩, ⟨areaIndex (3,4,7),true,(5031/20000)⟩, ⟨areaIndex (3,4,6),true,(159377/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 31,[60, 134, 24, 154, 53],⟨areaIndex (0,8,9),true,(28513/250000)⟩⟩, ⟨.polynomial 35,[171, 138, 59, 6, 121],⟨areaIndex (5,7,8),true,(112889/1000000)⟩⟩,
    ⟨.polynomial 81,[163, 142, 54, 150, 115],⟨areaIndex (3,8,9),true,(11641/125000)⟩⟩, ⟨.polynomial 36,[46, 151, 2, 163, 104],⟨areaIndex (0,4,9),true,(33127/125000)⟩⟩,
    ⟨.polynomial 82,[47, 138, 46, 1, 45],⟨areaIndex (3,7,9),true,(21447/125000)⟩⟩, ⟨.polynomial 37,[1, 145, 35, 153, 104],⟨areaIndex (0,8,9),true,(123497/1000000)⟩⟩,
    ⟨.polynomial 39,[15, 146, 175, 154, 105],⟨areaIndex (2,8,9),true,(174297/1000000)⟩⟩, ⟨.polynomial 39,[16, 147, 176, 155, 43],⟨areaIndex (4,5,9),true,(60913/200000)⟩⟩,
    ⟨.polynomial 40,[177, 144, 45, 12, 127],⟨areaIndex (5,7,9),true,(112213/1000000)⟩⟩, ⟨.polynomial 42,[169, 144, 24, 157, 110],⟨areaIndex (4,6,9),true,(134001/1000000)⟩⟩,
    ⟨.polynomial 43,[170, 144, 5, 158, 111],⟨areaIndex (4,7,9),true,(16823/100000)⟩⟩, ⟨.polynomial 83,[201, 36, 22],⟨areaIndex (0,3,4),true,(432777/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(432777/1000000)⟩, ⟨areaIndex (4,7,9),true,(16823/100000)⟩, ⟨areaIndex (4,6,9),true,(134001/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(112213/1000000)⟩, ⟨areaIndex (4,5,9),true,(60913/200000)⟩, ⟨areaIndex (2,8,9),true,(174297/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(123497/1000000)⟩, ⟨areaIndex (3,7,9),true,(21447/125000)⟩, ⟨areaIndex (0,4,9),true,(33127/125000)⟩,
    ⟨areaIndex (3,8,9),true,(11641/125000)⟩, ⟨areaIndex (5,7,8),true,(112889/1000000)⟩, ⟨areaIndex (0,8,9),true,(28513/250000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 84,[202, 35, 167],⟨areaIndex (0,3,7),true,(142703/500000)⟩⟩, ⟨.polynomial 44,[203, 196, 29],⟨areaIndex (0,3,8),true,(15527/50000)⟩⟩,
    ⟨.polynomial 85,[204, 196, 29],⟨areaIndex (0,3,9),true,(4746/15625)⟩⟩, ⟨.polynomial 86,[11, 9, 163],⟨areaIndex (0,4,8),true,(481513/1000000)⟩⟩,
    ⟨.polynomial 87,[17, 40, 14],⟨areaIndex (0,5,8),true,(215001/500000)⟩⟩, ⟨.polynomial 45,[196, 34, 175],⟨areaIndex (2,3,5),true,(338223/1000000)⟩⟩,
    ⟨.polynomial 48,[193, 185, 30],⟨areaIndex (2,4,7),true,(77217/250000)⟩⟩, ⟨.polynomial 49,[28, 12, 167],⟨areaIndex (2,4,8),true,(57271/125000)⟩⟩,
    ⟨.polynomial 50,[26, 141, 11],⟨areaIndex (2,7,9),false,(62727/125000)⟩⟩, ⟨.polynomial 88,[188, 41, 24],⟨areaIndex (2,7,8),true,(22011/62500)⟩⟩,
    ⟨.polynomial 89,[182, 19, 170],⟨areaIndex (3,4,8),true,(34891/125000)⟩⟩, ⟨.polynomial 51,[180, 139, 21],⟨areaIndex (3,7,8),false,(76529/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(76529/200000)⟩, ⟨areaIndex (3,4,8),true,(34891/125000)⟩, ⟨areaIndex (2,7,8),true,(22011/62500)⟩,
    ⟨areaIndex (2,7,9),false,(62727/125000)⟩, ⟨areaIndex (2,4,8),true,(57271/125000)⟩, ⟨areaIndex (2,4,7),true,(77217/250000)⟩,
    ⟨areaIndex (2,3,5),true,(338223/1000000)⟩, ⟨areaIndex (0,5,8),true,(215001/500000)⟩, ⟨areaIndex (0,4,8),true,(481513/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(4746/15625)⟩, ⟨areaIndex (0,3,8),true,(15527/50000)⟩, ⟨areaIndex (0,3,7),true,(142703/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 51,[181, 37, 22],⟨areaIndex (3,5,8),true,(16633/40000)⟩⟩, ⟨.polynomial 52,[25, 38, 162],⟨areaIndex (3,1,8),true,(412177/1000000)⟩⟩,
    ⟨.polynomial 54,[18, 174, 166],⟨areaIndex (4,5,8),true,(98113/200000)⟩⟩, ⟨.polynomial 55,[17, 175, 162],⟨areaIndex (4,6,8),true,(320001/1000000)⟩⟩,
    ⟨.polynomial 56,[17, 176, 162],⟨areaIndex (4,7,8),true,(35423/100000)⟩⟩, ⟨.polynomial 58,[174, 20, 31],⟨areaIndex (5,6,9),true,(64043/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[17, 216, 54, 141, 140, 139, 138],⟨areaIndex (0,7,9),true,(42929/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[45, 11, 142, 141, 140, 139],⟨areaIndex (2,4,9),true,(192371/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[211, 207, 52, 143, 142, 141, 140],⟨areaIndex (2,6,9),true,(26077/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[211, 14, 11, 144, 143, 142, 141],⟨areaIndex (2,7,9),true,(153551/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[41, 187, 39, 145, 144, 143, 142],⟨areaIndex (5,1,9),true,(102671/1000000)⟩⟩, ⟨.polynomial 62,[227, 217, 2],⟨areaIndex (0,2,9),true,(72577/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(72577/250000)⟩, ⟨areaIndex (5,1,9),true,(102671/1000000)⟩, ⟨areaIndex (2,7,9),true,(153551/500000)⟩,
    ⟨areaIndex (2,6,9),true,(26077/250000)⟩, ⟨areaIndex (2,4,9),true,(192371/1000000)⟩, ⟨areaIndex (0,7,9),true,(42929/250000)⟩,
    ⟨areaIndex (5,6,9),true,(64043/200000)⟩, ⟨areaIndex (4,7,8),true,(35423/100000)⟩, ⟨areaIndex (4,6,8),true,(320001/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(98113/200000)⟩, ⟨areaIndex (3,1,8),true,(412177/1000000)⟩, ⟨areaIndex (3,5,8),true,(16633/40000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 64,[37, 5, 27],⟨areaIndex (0,5,9),true,(411821/1000000)⟩⟩, ⟨.polynomial 2,[162, 18, 43],⟨areaIndex (4,5,7),false,(12809/31250)⟩⟩,
    ⟨.polynomial 65,[6, 31, 186],⟨areaIndex (2,4,8),true,(114917/250000)⟩⟩, ⟨.polynomial 3,[160, 5, 30],⟨areaIndex (2,5,7),false,(186129/500000)⟩⟩,
    ⟨.polynomial 90,[207, 7, 42],⟨areaIndex (2,7,9),true,(31231/100000)⟩⟩, ⟨.polynomial 68,[29, 224, 231, 25, 172],⟨areaIndex (0,4,6),true,(19411/100000)⟩⟩,
    ⟨.polynomial 69,[29, 26, 28, 228, 175],⟨areaIndex (0,7,8),true,(210343/1000000)⟩⟩, ⟨.polynomial 70,[233, 0, 30, 226, 174],⟨areaIndex (0,6,7),true,(421/4000)⟩⟩,
    ⟨.polynomial 8,[237, 213, 8, 52, 163],⟨areaIndex (0,2,5),true,(112337/1000000)⟩⟩, ⟨.polynomial 11,[220, 215, 6, 62, 170],⟨areaIndex (2,6,8),true,(150077/1000000)⟩⟩,
    ⟨.polynomial 71,[221, 215, 14, 63, 171],⟨areaIndex (2,6,9),true,(2617/25000)⟩⟩, ⟨.polynomial 72,[55, 6, 53, 215, 168],⟨areaIndex (2,1,7),true,(3072/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(3072/15625)⟩, ⟨areaIndex (2,6,9),true,(2617/25000)⟩, ⟨areaIndex (2,6,8),true,(150077/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(112337/1000000)⟩, ⟨areaIndex (0,6,7),true,(421/4000)⟩, ⟨areaIndex (0,7,8),true,(210343/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(19411/100000)⟩, ⟨areaIndex (2,7,9),true,(31231/100000)⟩, ⟨areaIndex (2,5,7),false,(186129/500000)⟩,
    ⟨areaIndex (2,4,8),true,(114917/250000)⟩, ⟨areaIndex (4,5,7),false,(12809/31250)⟩, ⟨areaIndex (0,5,9),true,(411821/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 12,[54, 1, 217, 215, 27],⟨areaIndex (2,5,6),true,(41413/250000)⟩⟩, ⟨.polynomial 73,[239, 23, 35, 205, 181],⟨areaIndex (3,6,8),true,(2083/15625)⟩⟩,
    ⟨.polynomial 13,[228, 27, 227, 60, 26],⟨areaIndex (2,3,4),true,(13233/50000)⟩⟩, ⟨.polynomial 75,[9, 22, 237, 23, 181],⟨areaIndex (4,6,7),true,(135801/1000000)⟩⟩,
    ⟨.polynomial 16,[1, 23, 33, 29, 175],⟨areaIndex (3,4,7),true,(276767/1000000)⟩⟩, ⟨.polynomial 77,[2, 201, 14, 213, 170],⟨areaIndex (2,4,9),true,(10137/50000)⟩⟩,
    ⟨.polynomial 18,[9, 19, 239, 223, 183],⟨areaIndex (2,5,1),true,(52499/500000)⟩⟩, ⟨.polynomial 78,[37, 202, 0, 212, 15],⟨areaIndex (3,5,1),true,(13841/125000)⟩⟩,
    ⟨.polynomial 19,[38, 47, 225, 213, 91],⟨areaIndex (2,5,7),true,(186561/1000000)⟩⟩, ⟨.polynomial 21,[2, 49, 226, 210, 182],⟨areaIndex (5,1,9),true,(107687/1000000)⟩⟩,
    ⟨.polynomial 22,[234, 56, 1, 31, 180],⟨areaIndex (4,5,7),true,(94759/500000)⟩⟩, ⟨.polynomial 91,[212, 57, 32, 206, 21],⟨areaIndex (5,1,8),true,(68459/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(68459/500000)⟩, ⟨areaIndex (4,5,7),true,(94759/500000)⟩, ⟨areaIndex (5,1,9),true,(107687/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(186561/1000000)⟩, ⟨areaIndex (3,5,1),true,(13841/125000)⟩, ⟨areaIndex (2,5,1),true,(52499/500000)⟩,
    ⟨areaIndex (2,4,9),true,(10137/50000)⟩, ⟨areaIndex (3,4,7),true,(276767/1000000)⟩, ⟨areaIndex (4,6,7),true,(135801/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(13233/50000)⟩, ⟨areaIndex (3,6,8),true,(2083/15625)⟩, ⟨areaIndex (2,5,6),true,(41413/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 27,[227, 30, 13, 205, 166],⟨areaIndex (6,7,9),true,(1211/10000)⟩⟩, ⟨.polynomial 80,[239, 208, 13, 218, 21],⟨areaIndex (3,1,7),true,(118819/1000000)⟩⟩,
    ⟨.polynomial 92,[48, 33, 19, 39, 192],⟨areaIndex (3,7,8),true,(232561/1000000)⟩⟩, ⟨.polynomial 93,[47, 203, 46, 211, 176],⟨areaIndex (0,8,9),true,(128803/1000000)⟩⟩,
    ⟨.polynomial 94,[247, 35, 21, 36, 194],⟨areaIndex (6,7,8),true,(138191/1000000)⟩⟩, ⟨.polynomial 81,[42, 205, 40, 213, 178],⟨areaIndex (3,8,9),true,(98201/1000000)⟩⟩,
    ⟨.polynomial 95,[39, 203, 37, 6, 178],⟨areaIndex (5,7,8),true,(128343/1000000)⟩⟩, ⟨.polynomial 36,[52, 215, 3, 227, 168],⟨areaIndex (0,4,9),true,(137517/500000)⟩⟩,
    ⟨.polynomial 37,[0, 208, 31, 216, 167],⟨areaIndex (0,8,9),true,(135293/1000000)⟩⟩, ⟨.polynomial 39,[15, 209, 238, 217, 168],⟨areaIndex (2,8,9),true,(35327/200000)⟩⟩,
    ⟨.polynomial 39,[16, 210, 239, 218, 106],⟨areaIndex (4,5,9),true,(6173/20000)⟩⟩, ⟨.polynomial 96,[17, 205, 30, 219, 107],⟨areaIndex (4,7,9),true,(44319/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(44319/250000)⟩, ⟨areaIndex (4,5,9),true,(6173/20000)⟩, ⟨areaIndex (2,8,9),true,(35327/200000)⟩,
    ⟨areaIndex (0,8,9),true,(135293/1000000)⟩, ⟨areaIndex (0,4,9),true,(137517/500000)⟩, ⟨areaIndex (5,7,8),true,(128343/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(98201/1000000)⟩, ⟨areaIndex (6,7,8),true,(138191/1000000)⟩, ⟨areaIndex (0,8,9),true,(128803/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(232561/1000000)⟩, ⟨areaIndex (3,1,7),true,(118819/1000000)⟩, ⟨areaIndex (6,7,9),true,(1211/10000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 40,[241, 208, 31, 14, 191],⟨areaIndex (5,7,9),true,(29123/250000)⟩⟩, ⟨.polynomial 84,[263, 29, 228],⟨areaIndex (0,3,7),true,(233/800)⟩⟩,
    ⟨.polynomial 44,[264, 257, 24],⟨areaIndex (0,3,8),true,(19957/62500)⟩⟩, ⟨.polynomial 86,[7, 6, 223],⟨areaIndex (0,4,8),true,(503327/1000000)⟩⟩,
    ⟨.polynomial 45,[255, 27, 234],⟨areaIndex (2,3,5),true,(87913/250000)⟩⟩, ⟨.polynomial 47,[202, 20, 18],⟨areaIndex (2,4,7),false,(520221/1000000)⟩⟩,
    ⟨.polynomial 48,[253, 245, 26],⟨areaIndex (2,4,7),true,(321801/1000000)⟩⟩, ⟨.polynomial 49,[25, 9, 227],⟨areaIndex (2,4,8),true,(3779/8000)⟩⟩,
    ⟨.polynomial 97,[23, 202, 13],⟨areaIndex (2,7,8),false,(145349/250000)⟩⟩, ⟨.polynomial 50,[24, 202, 8],⟨areaIndex (2,7,9),false,(12213/25000)⟩⟩,
    ⟨.polynomial 88,[249, 36, 17],⟨areaIndex (2,7,8),true,(95317/250000)⟩⟩, ⟨.polynomial 98,[250, 36, 22],⟨areaIndex (2,7,9),true,(15939/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(15939/50000)⟩, ⟨areaIndex (2,7,8),true,(95317/250000)⟩, ⟨areaIndex (2,7,9),false,(12213/25000)⟩,
    ⟨areaIndex (2,7,8),false,(145349/250000)⟩, ⟨areaIndex (2,4,8),true,(3779/8000)⟩, ⟨areaIndex (2,4,7),true,(321801/1000000)⟩,
    ⟨areaIndex (2,4,7),false,(520221/1000000)⟩, ⟨areaIndex (2,3,5),true,(87913/250000)⟩, ⟨areaIndex (0,4,8),true,(503327/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(19957/62500)⟩, ⟨areaIndex (0,3,7),true,(233/800)⟩, ⟨areaIndex (5,7,9),true,(29123/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 89,[244, 18, 232],⟨areaIndex (3,4,8),true,(284201/1000000)⟩⟩, ⟨.polynomial 51,[242, 201, 18],⟨areaIndex (3,7,8),false,(367191/1000000)⟩⟩,
    ⟨.polynomial 51,[243, 23, 19],⟨areaIndex (3,5,8),true,(28369/62500)⟩⟩, ⟨.polynomial 99,[0, 188, 227],⟨areaIndex (3,5,9),true,(400643/1000000)⟩⟩,
    ⟨.polynomial 52,[26, 25, 225],⟨areaIndex (3,1,8),true,(22219/50000)⟩⟩, ⟨.polynomial 100,[30, 37, 234],⟨areaIndex (4,5,6),true,(418319/1000000)⟩⟩,
    ⟨.polynomial 54,[19, 238, 230],⟨areaIndex (4,5,8),true,(9893/20000)⟩⟩, ⟨.polynomial 56,[19, 239, 225],⟨areaIndex (4,7,8),true,(90819/250000)⟩⟩,
    ⟨.polynomial 57,[237, 25, 27],⟨areaIndex (5,6,8),true,(179767/500000)⟩⟩, ⟨.polynomial 58,[238, 20, 32],⟨areaIndex (5,6,9),true,(10331/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[273, 269, 48, 205, 204, 203, 202],⟨areaIndex (2,6,9),true,(54283/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[39, 248, 35, 206, 205, 204, 203],⟨areaIndex (5,1,9),true,(27453/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(27453/250000)⟩, ⟨areaIndex (2,6,9),true,(54283/500000)⟩, ⟨areaIndex (5,6,9),true,(10331/31250)⟩,
    ⟨areaIndex (5,6,8),true,(179767/500000)⟩, ⟨areaIndex (4,7,8),true,(90819/250000)⟩, ⟨areaIndex (4,5,8),true,(9893/20000)⟩,
    ⟨areaIndex (4,5,6),true,(418319/1000000)⟩, ⟨areaIndex (3,1,8),true,(22219/50000)⟩, ⟨areaIndex (3,5,9),true,(400643/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(28369/62500)⟩, ⟨areaIndex (3,7,8),false,(367191/1000000)⟩, ⟨areaIndex (3,4,8),true,(284201/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 62,[288, 278, 1],⟨areaIndex (0,2,9),true,(147283/500000)⟩⟩, ⟨.polynomial 2,[18, 40, 38],⟨areaIndex (2,4,5),true,(17447/25000)⟩⟩,
    ⟨.polynomial 2,[223, 19, 41],⟨areaIndex (4,5,7),false,(193969/500000)⟩⟩, ⟨.polynomial 101,[42, 16, 32],⟨areaIndex (2,5,8),true,(174043/250000)⟩⟩,
    ⟨.polynomial 3,[221, 16, 27],⟨areaIndex (2,5,7),false,(356301/1000000)⟩⟩, ⟨.polynomial 90,[268, 6, 40],⟨areaIndex (2,7,9),true,(161333/500000)⟩⟩,
    ⟨.polynomial 69,[28, 26, 27, 288, 235],⟨areaIndex (0,7,8),true,(22297/100000)⟩⟩, ⟨.polynomial 70,[293, 0, 29, 286, 234],⟨areaIndex (0,6,7),true,(27293/250000)⟩⟩,
    ⟨.polynomial 8,[297, 273, 7, 49, 223],⟨areaIndex (0,2,5),true,(22657/200000)⟩⟩, ⟨.polynomial 102,[54, 272, 283, 280, 27],⟨areaIndex (2,3,6),true,(9719/100000)⟩⟩,
    ⟨.polynomial 11,[281, 6, 26, 57, 231],⟨areaIndex (2,6,8),true,(159537/1000000)⟩⟩, ⟨.polynomial 71,[282, 276, 53, 58, 232],⟨areaIndex (2,6,9),true,(109479/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(109479/1000000)⟩, ⟨areaIndex (2,6,8),true,(159537/1000000)⟩, ⟨areaIndex (2,3,6),true,(9719/100000)⟩,
    ⟨areaIndex (0,2,5),true,(22657/200000)⟩, ⟨areaIndex (0,6,7),true,(27293/250000)⟩, ⟨areaIndex (0,7,8),true,(22297/100000)⟩,
    ⟨areaIndex (2,7,9),true,(161333/500000)⟩, ⟨areaIndex (2,5,7),false,(356301/1000000)⟩, ⟨areaIndex (2,5,8),true,(174043/250000)⟩,
    ⟨areaIndex (4,5,7),false,(193969/500000)⟩, ⟨areaIndex (2,4,5),true,(17447/25000)⟩, ⟨areaIndex (0,2,9),true,(147283/500000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 72,[53, 6, 51, 276, 229],⟨areaIndex (2,1,7),true,(51591/250000)⟩⟩, ⟨.polynomial 12,[52, 1, 278, 276, 27],⟨areaIndex (2,5,6),true,(86963/500000)⟩⟩,
    ⟨.polynomial 73,[300, 21, 35, 266, 242],⟨areaIndex (3,6,8),true,(14087/100000)⟩⟩, ⟨.polynomial 13,[289, 26, 288, 58, 25],⟨areaIndex (2,3,4),true,(7151/25000)⟩⟩,
    ⟨.polynomial 103,[56, 1, 25, 268, 226],⟨areaIndex (3,5,6),true,(93331/1000000)⟩⟩, ⟨.polynomial 16,[1, 21, 34, 28, 236],⟨areaIndex (3,4,7),true,(37557/125000)⟩⟩,
    ⟨.polynomial 77,[2, 262, 34, 274, 231],⟨areaIndex (2,4,9),true,(212281/1000000)⟩⟩, ⟨.polynomial 104,[1, 263, 275, 23, 232],⟨areaIndex (4,7,9),true,(185779/1000000)⟩⟩,
    ⟨.polynomial 18,[11, 20, 301, 285, 245],⟨areaIndex (2,5,1),true,(106249/1000000)⟩⟩, ⟨.polynomial 78,[40, 264, 0, 274, 16],⟨areaIndex (3,5,1),true,(119519/1000000)⟩⟩,
    ⟨.polynomial 19,[41, 45, 287, 275, 153],⟨areaIndex (2,5,7),true,(192043/1000000)⟩⟩, ⟨.polynomial 22,[21, 52, 0, 28, 241],⟨areaIndex (4,5,7),true,(41183/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(41183/200000)⟩, ⟨areaIndex (2,5,7),true,(192043/1000000)⟩, ⟨areaIndex (3,5,1),true,(119519/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(106249/1000000)⟩, ⟨areaIndex (4,7,9),true,(185779/1000000)⟩, ⟨areaIndex (2,4,9),true,(212281/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(37557/125000)⟩, ⟨areaIndex (3,5,6),true,(93331/1000000)⟩, ⟨areaIndex (2,3,4),true,(7151/25000)⟩,
    ⟨areaIndex (3,6,8),true,(14087/100000)⟩, ⟨areaIndex (2,5,6),true,(86963/500000)⟩, ⟨areaIndex (2,1,7),true,(51591/250000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 91,[273, 53, 29, 267, 21],⟨areaIndex (5,1,8),true,(149349/1000000)⟩⟩, ⟨.polynomial 25,[296, 266, 288, 31, 227],⟨areaIndex (4,6,7),true,(36433/250000)⟩⟩,
    ⟨.polynomial 26,[289, 29, 15, 267, 228],⟨areaIndex (6,7,8),true,(73971/500000)⟩⟩, ⟨.polynomial 27,[290, 29, 15, 268, 229],⟨areaIndex (6,7,9),true,(62713/500000)⟩⟩,
    ⟨.polynomial 105,[302, 32, 45, 61, 43],⟨areaIndex (3,4,7),true,(6061/20000)⟩⟩, ⟨.polynomial 80,[303, 272, 16, 282, 24],⟨areaIndex (3,1,7),true,(126687/1000000)⟩⟩,
    ⟨.polynomial 106,[304, 59, 43, 283, 40],⟨areaIndex (2,5,7),true,(194083/1000000)⟩⟩, ⟨.polynomial 92,[52, 35, 24, 42, 257],⟨areaIndex (3,7,8),true,(247243/1000000)⟩⟩,
    ⟨.polynomial 81,[43, 268, 41, 276, 241],⟨areaIndex (3,8,9),true,(104299/1000000)⟩⟩, ⟨.polynomial 95,[38, 266, 37, 8, 241],⟨areaIndex (5,7,8),true,(136707/1000000)⟩⟩,
    ⟨.polynomial 39,[15, 270, 299, 278, 229],⟨areaIndex (2,8,9),true,(35703/200000)⟩⟩, ⟨.polynomial 41,[299, 271, 0, 35, 252],⟨areaIndex (1,8,9),true,(106301/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(106301/1000000)⟩, ⟨areaIndex (2,8,9),true,(35703/200000)⟩, ⟨areaIndex (5,7,8),true,(136707/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(104299/1000000)⟩, ⟨areaIndex (3,7,8),true,(247243/1000000)⟩, ⟨areaIndex (2,5,7),true,(194083/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(126687/1000000)⟩, ⟨areaIndex (3,4,7),true,(6061/20000)⟩, ⟨areaIndex (6,7,9),true,(62713/500000)⟩,
    ⟨areaIndex (6,7,8),true,(73971/500000)⟩, ⟨areaIndex (4,6,7),true,(36433/250000)⟩, ⟨areaIndex (5,1,8),true,(149349/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 107,[292, 272, 44, 280, 233],⟨areaIndex (4,5,9),true,(156941/500000)⟩⟩, ⟨.polynomial 84,[323, 29, 288],⟨areaIndex (0,3,7),true,(73793/250000)⟩⟩,
    ⟨.polynomial 44,[324, 317, 23],⟨areaIndex (0,3,8),true,(32687/100000)⟩⟩, ⟨.polynomial 45,[29, 25, 22],⟨areaIndex (2,3,5),true,(364447/1000000)⟩⟩,
    ⟨.polynomial 45,[263, 30, 23],⟨areaIndex (2,5,6),false,(321779/1000000)⟩⟩, ⟨.polynomial 108,[31, 304, 292],⟨areaIndex (2,3,7),true,(28319/100000)⟩⟩,
    ⟨.polynomial 47,[263, 11, 18],⟨areaIndex (2,4,7),false,(248151/500000)⟩⟩, ⟨.polynomial 48,[314, 306, 17],⟨areaIndex (2,4,7),true,(82933/250000)⟩⟩,
    ⟨.polynomial 49,[25, 9, 288],⟨areaIndex (2,4,8),true,(120949/250000)⟩⟩, ⟨.polynomial 97,[14, 263, 11],⟨areaIndex (2,7,8),false,(56551/100000)⟩⟩,
    ⟨.polynomial 88,[309, 35, 19],⟨areaIndex (2,7,8),true,(400479/1000000)⟩⟩, ⟨.polynomial 109,[261, 300, 23],⟨areaIndex (3,4,7),false,(556623/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(556623/1000000)⟩, ⟨areaIndex (2,7,8),true,(400479/1000000)⟩, ⟨areaIndex (2,7,8),false,(56551/100000)⟩,
    ⟨areaIndex (2,4,8),true,(120949/250000)⟩, ⟨areaIndex (2,4,7),true,(82933/250000)⟩, ⟨areaIndex (2,4,7),false,(248151/500000)⟩,
    ⟨areaIndex (2,3,7),true,(28319/100000)⟩, ⟨areaIndex (2,5,6),false,(321779/1000000)⟩, ⟨areaIndex (2,3,5),true,(364447/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(32687/100000)⟩, ⟨areaIndex (0,3,7),true,(73793/250000)⟩, ⟨areaIndex (4,5,9),true,(156941/500000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 89,[304, 15, 292],⟨areaIndex (3,4,8),true,(290299/1000000)⟩⟩, ⟨.polynomial 51,[302, 261, 15],⟨areaIndex (3,7,8),false,(358827/1000000)⟩⟩,
    ⟨.polynomial 51,[303, 18, 16],⟨areaIndex (3,5,8),true,(9539/20000)⟩⟩, ⟨.polynomial 99,[0, 248, 287],⟨areaIndex (3,5,9),true,(423689/1000000)⟩⟩,
    ⟨.polynomial 52,[22, 20, 285],⟨areaIndex (3,1,8),true,(46693/100000)⟩⟩, ⟨.polynomial 100,[29, 27, 294],⟨areaIndex (4,5,6),true,(444647/1000000)⟩⟩,
    ⟨.polynomial 54,[17, 298, 290],⟨areaIndex (4,5,8),true,(249941/500000)⟩⟩, ⟨.polynomial 56,[35, 299, 285],⟨areaIndex (4,7,8),true,(371779/1000000)⟩⟩,
    ⟨.polynomial 57,[297, 22, 29],⟨areaIndex (5,6,8),true,(377649/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[47, 328, 46, 264, 263, 262, 261],⟨areaIndex (2,6,9),true,(112289/1000000)⟩⟩,
    ⟨.polynomial 2,[14, 27, 34],⟨areaIndex (2,4,5),true,(73173/100000)⟩⟩, ⟨.polynomial 2,[280, 15, 28],⟨areaIndex (4,5,7),false,(74097/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(74097/200000)⟩, ⟨areaIndex (2,4,5),true,(73173/100000)⟩, ⟨areaIndex (2,6,9),true,(112289/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(377649/1000000)⟩, ⟨areaIndex (4,7,8),true,(371779/1000000)⟩, ⟨areaIndex (4,5,8),true,(249941/500000)⟩,
    ⟨areaIndex (4,5,6),true,(444647/1000000)⟩, ⟨areaIndex (3,1,8),true,(46693/100000)⟩, ⟨areaIndex (3,5,9),true,(423689/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(9539/20000)⟩, ⟨areaIndex (3,7,8),false,(358827/1000000)⟩, ⟨areaIndex (3,4,8),true,(290299/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 101,[29, 13, 26],⟨areaIndex (2,5,8),true,(731269/1000000)⟩⟩, ⟨.polynomial 90,[324, 3, 33],⟨areaIndex (2,7,9),true,(66143/200000)⟩⟩,
    ⟨.polynomial 102,[46, 325, 20, 333, 19],⟨areaIndex (2,3,6),true,(21333/200000)⟩⟩, ⟨.polynomial 11,[334, 2, 18, 49, 284],⟨areaIndex (2,6,8),true,(42439/250000)⟩⟩,
    ⟨.polynomial 72,[43, 2, 33, 328, 281],⟨areaIndex (2,1,7),true,(214549/1000000)⟩⟩, ⟨.polynomial 73,[351, 12, 26, 317, 293],⟨areaIndex (3,6,8),true,(18303/125000)⟩⟩,
    ⟨.polynomial 13,[24, 17, 339, 37, 16],⟨areaIndex (2,3,4),true,(6153/20000)⟩⟩, ⟨.polynomial 103,[45, 1, 16, 319, 277],⟨areaIndex (3,5,6),true,(49931/500000)⟩⟩,
    ⟨.polynomial 16,[1, 12, 24, 19, 287],⟨areaIndex (3,4,7),true,(81001/250000)⟩⟩, ⟨.polynomial 77,[2, 313, 24, 325, 282],⟨areaIndex (2,4,9),true,(110763/500000)⟩⟩,
    ⟨.polynomial 104,[1, 314, 326, 14, 283],⟨areaIndex (4,7,9),true,(779/4000)⟩⟩, ⟨.polynomial 110,[31, 37, 10, 324, 283],⟨areaIndex (2,5,7),true,(20021/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(20021/100000)⟩, ⟨areaIndex (4,7,9),true,(779/4000)⟩, ⟨areaIndex (2,4,9),true,(110763/500000)⟩,
    ⟨areaIndex (3,4,7),true,(81001/250000)⟩, ⟨areaIndex (3,5,6),true,(49931/500000)⟩, ⟨areaIndex (2,3,4),true,(6153/20000)⟩,
    ⟨areaIndex (3,6,8),true,(18303/125000)⟩, ⟨areaIndex (2,1,7),true,(214549/1000000)⟩, ⟨areaIndex (2,6,8),true,(42439/250000)⟩,
    ⟨areaIndex (2,3,6),true,(21333/200000)⟩, ⟨areaIndex (2,7,9),true,(66143/200000)⟩, ⟨areaIndex (2,5,8),true,(731269/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 22,[13, 38, 0, 17, 290],⟨areaIndex (4,5,7),true,(111633/500000)⟩⟩, ⟨.polynomial 91,[322, 39, 18, 316, 13],⟨areaIndex (5,1,8),true,(79899/500000)⟩⟩,
    ⟨.polynomial 111,[9, 38, 338, 307, 290],⟨areaIndex (1,7,9),true,(1472/15625)⟩⟩, ⟨.polynomial 25,[346, 316, 338, 21, 34],⟨areaIndex (4,6,7),true,(155389/1000000)⟩⟩,
    ⟨.polynomial 26,[339, 19, 12, 317, 35],⟨areaIndex (6,7,8),true,(15821/100000)⟩⟩, ⟨.polynomial 28,[39, 21, 359, 45, 29],⟨areaIndex (0,7,8),true,(11923/50000)⟩⟩,
    ⟨.polynomial 105,[36, 22, 34, 46, 32],⟨areaIndex (3,4,7),true,(331209/1000000)⟩⟩, ⟨.polynomial 106,[37, 45, 32, 332, 29],⟨areaIndex (2,5,7),true,(42337/200000)⟩⟩,
    ⟨.polynomial 92,[41, 24, 2, 31, 306],⟨areaIndex (3,7,8),true,(262931/1000000)⟩⟩, ⟨.polynomial 81,[32, 317, 30, 325, 290],⟨areaIndex (3,8,9),true,(108417/1000000)⟩⟩,
    ⟨.polynomial 95,[27, 315, 26, 8, 290],⟨areaIndex (5,7,8),true,(144399/1000000)⟩⟩, ⟨.polynomial 39,[13, 319, 348, 327, 278],⟨areaIndex (2,8,9),true,(11271/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(11271/62500)⟩, ⟨areaIndex (5,7,8),true,(144399/1000000)⟩, ⟨areaIndex (3,8,9),true,(108417/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(262931/1000000)⟩, ⟨areaIndex (2,5,7),true,(42337/200000)⟩, ⟨areaIndex (3,4,7),true,(331209/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(11923/50000)⟩, ⟨areaIndex (6,7,8),true,(15821/100000)⟩, ⟨areaIndex (4,6,7),true,(155389/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(1472/15625)⟩, ⟨areaIndex (5,1,8),true,(79899/500000)⟩, ⟨areaIndex (4,5,7),true,(111633/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 107,[340, 320, 32, 328, 281],⟨areaIndex (4,5,9),true,(41067/125000)⟩⟩, ⟨.polynomial 45,[308, 22, 17],⟨areaIndex (2,5,6),false,(305773/1000000)⟩⟩,
    ⟨.polynomial 108,[23, 349, 337],⟨areaIndex (2,3,7),true,(58533/200000)⟩⟩, ⟨.polynomial 47,[308, 7, 14],⟨areaIndex (2,4,7),false,(461349/1000000)⟩⟩,
    ⟨.polynomial 48,[359, 351, 12],⟨areaIndex (2,4,7),true,(341389/1000000)⟩⟩, ⟨.polynomial 49,[19, 5, 333],⟨areaIndex (2,4,8),true,(247431/500000)⟩⟩,
    ⟨.polynomial 97,[10, 308, 7],⟨areaIndex (2,7,8),false,(67527/125000)⟩⟩, ⟨.polynomial 88,[354, 27, 14],⟨areaIndex (2,7,8),true,(210483/500000)⟩⟩,
    ⟨.polynomial 89,[348, 10, 336],⟨areaIndex (3,4,8),true,(294417/1000000)⟩⟩, ⟨.polynomial 51,[346, 305, 10],⟨areaIndex (3,7,8),false,(70227/200000)⟩⟩,
    ⟨.polynomial 54,[9, 338, 330],⟨areaIndex (4,5,8),true,(64317/125000)⟩⟩, ⟨.polynomial 56,[24, 339, 325],⟨areaIndex (4,7,8),true,(1523/4000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1523/4000)⟩, ⟨areaIndex (4,5,8),true,(64317/125000)⟩, ⟨areaIndex (3,7,8),false,(70227/200000)⟩,
    ⟨areaIndex (3,4,8),true,(294417/1000000)⟩, ⟨areaIndex (2,7,8),true,(210483/500000)⟩, ⟨areaIndex (2,7,8),false,(67527/125000)⟩,
    ⟨areaIndex (2,4,8),true,(247431/500000)⟩, ⟨areaIndex (2,4,7),true,(341389/1000000)⟩, ⟨areaIndex (2,4,7),false,(461349/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(58533/200000)⟩, ⟨areaIndex (2,5,6),false,(305773/1000000)⟩, ⟨areaIndex (4,5,9),true,(41067/125000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 57,[337, 13, 19],⟨areaIndex (5,6,8),true,(395609/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[10, 8, 5, 304, 303, 302, 301],⟨areaIndex (2,7,9),true,(21309/62500)⟩⟩,
    ⟨.polynomial 2,[9, 18, 25],⟨areaIndex (2,4,5),true,(38817/50000)⟩⟩, ⟨.polynomial 2,[320, 10, 19],⟨areaIndex (4,5,7),false,(171613/500000)⟩⟩,
    ⟨.polynomial 101,[20, 8, 17],⟨areaIndex (2,5,8),true,(15541/20000)⟩⟩, ⟨.polynomial 112,[316, 3, 26],⟨areaIndex (2,1,7),false,(407597/1000000)⟩⟩,
    ⟨.polynomial 10,[3, 365, 373, 22, 14],⟨areaIndex (2,5,6),true,(3112/15625)⟩⟩, ⟨.polynomial 11,[374, 2, 13, 0, 324],⟨areaIndex (2,6,8),true,(19059/100000)⟩⟩,
    ⟨.polynomial 13,[17, 11, 377, 25, 10],⟨areaIndex (2,3,4),true,(166557/500000)⟩⟩, ⟨.polynomial 77,[0, 349, 15, 361, 318],⟨areaIndex (2,4,9),true,(231751/1000000)⟩⟩,
    ⟨.polynomial 113,[326, 6, 17, 355, 7],⟨areaIndex (4,1,7),false,(396949/1000000)⟩⟩, ⟨.polynomial 91,[356, 24, 12, 350, 7],⟨areaIndex (5,1,8),true,(11159/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(11159/62500)⟩, ⟨areaIndex (4,1,7),false,(396949/1000000)⟩, ⟨areaIndex (2,4,9),true,(231751/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(166557/500000)⟩, ⟨areaIndex (2,6,8),true,(19059/100000)⟩, ⟨areaIndex (2,5,6),true,(3112/15625)⟩,
    ⟨areaIndex (2,1,7),false,(407597/1000000)⟩, ⟨areaIndex (2,5,8),true,(15541/20000)⟩, ⟨areaIndex (4,5,7),false,(171613/500000)⟩,
    ⟨areaIndex (2,4,5),true,(38817/50000)⟩, ⟨areaIndex (2,7,9),true,(21309/62500)⟩, ⟨areaIndex (5,6,8),true,(395609/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 26,[371, 11, 4, 349, 22],⟨areaIndex (6,7,8),true,(17829/100000)⟩⟩, ⟨.polynomial 105,[22, 13, 20, 28, 18],⟨areaIndex (3,4,7),true,(23277/62500)⟩⟩,
    ⟨.polynomial 106,[23, 27, 18, 363, 16],⟨areaIndex (2,5,7),true,(231849/1000000)⟩⟩, ⟨.polynomial 114,[22, 2, 374, 15, 20],⟨areaIndex (4,6,7),true,(178217/1000000)⟩⟩,
    ⟨.polynomial 115,[1, 345, 20, 355, 10],⟨areaIndex (5,7,8),true,(2979/20000)⟩⟩, ⟨.polynomial 116,[3, 0, 366, 17, 19],⟨areaIndex (4,5,7),true,(258827/1000000)⟩⟩,
    ⟨.polynomial 117,[0, 347, 18, 357, 7],⟨areaIndex (5,7,8),true,(37461/250000)⟩⟩, ⟨.polynomial 118,[3, 0, 19, 356, 15],⟨areaIndex (6,7,8),true,(45243/250000)⟩⟩,
    ⟨.polynomial 35,[15, 349, 24, 8, 332],⟨areaIndex (5,7,8),true,(39751/250000)⟩⟩, ⟨.polynomial 39,[11, 353, 382, 361, 312],⟨areaIndex (2,8,9),true,(3647/20000)⟩⟩,
    ⟨.polynomial 48,[389, 381, 6],⟨areaIndex (2,4,7),true,(364217/1000000)⟩⟩, ⟨.polynomial 49,[13, 1, 363],⟨areaIndex (2,4,8),true,(507101/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(507101/1000000)⟩, ⟨areaIndex (2,4,7),true,(364217/1000000)⟩, ⟨areaIndex (2,8,9),true,(3647/20000)⟩,
    ⟨areaIndex (5,7,8),true,(39751/250000)⟩, ⟨areaIndex (6,7,8),true,(45243/250000)⟩, ⟨areaIndex (5,7,8),true,(37461/250000)⟩,
    ⟨areaIndex (4,5,7),true,(258827/1000000)⟩, ⟨areaIndex (5,7,8),true,(2979/20000)⟩, ⟨areaIndex (4,6,7),true,(178217/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(231849/1000000)⟩, ⟨areaIndex (3,4,7),true,(23277/62500)⟩, ⟨areaIndex (6,7,8),true,(17829/100000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 97,[9, 338, 3],⟨areaIndex (2,7,8),false,(505447/1000000)⟩⟩, ⟨.polynomial 88,[384, 17, 5],⟨areaIndex (2,7,8),true,(232281/500000)⟩⟩,
    ⟨.polynomial 88,[385, 1, 6],⟨areaIndex (2,6,8),false,(9259/40000)⟩⟩, ⟨.polynomial 57,[364, 6, 7],⟨areaIndex (5,6,8),true,(27061/62500)⟩⟩,
    ⟨.polynomial 2,[5, 13, 10],⟨areaIndex (2,4,5),true,(854893/1000000)⟩⟩, ⟨.polynomial 119,[343, 21, 1],⟨areaIndex (2,5,6),false,(136367/500000)⟩⟩,
    ⟨.polynomial 101,[15, 4, 9],⟨areaIndex (2,5,8),true,(171083/200000)⟩⟩, ⟨.polynomial 10,[2, 390, 398, 16, 1],⟨areaIndex (2,4,7),true,(370569/1000000)⟩⟩,
    ⟨.polynomial 120,[0, 1, 8, 17, 349],⟨areaIndex (2,7,8),true,(242419/500000)⟩⟩, ⟨.polynomial 120,[350, 8, 9, 18, 2],⟨areaIndex (2,4,7),false,(392163/1000000)⟩⟩,
    ⟨.polynomial 121,[401, 1, 10, 393, 7],⟨areaIndex (2,4,7),true,(99633/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(99633/250000)⟩, ⟨areaIndex (2,4,7),false,(392163/1000000)⟩, ⟨areaIndex (2,7,8),true,(242419/500000)⟩,
    ⟨areaIndex (2,4,7),true,(370569/1000000)⟩, ⟨areaIndex (2,5,8),true,(171083/200000)⟩, ⟨areaIndex (2,5,6),false,(136367/500000)⟩,
    ⟨areaIndex (2,4,5),true,(854893/1000000)⟩, ⟨areaIndex (5,6,8),true,(27061/62500)⟩, ⟨areaIndex (2,6,8),false,(9259/40000)⟩,
    ⟨areaIndex (2,7,8),true,(232281/500000)⟩, ⟨areaIndex (2,7,8),false,(505447/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (2,4,7)) (low := (99633/250000)) (high := (392163/1000000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmpppppmpp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
