module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmppp

/-! Scalar-area row `rpppmppp` of the six-contact BIRR proof. -/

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

namespace rpppmppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,6,8),false,(16552369677919/26245129000000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,6,8),false,(66213614666233493/146644594250000000)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (3,4,6),false,(56493656141/78894200000)⟩,
    ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩, ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩, ⟨areaIndex (2,6,9),false,(19982096006443189661/35579307548083750000)⟩,
    ⟨areaIndex (2,6,8),false,(1614143075756399/2526093666250000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩, ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩,
    ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,6),false,(16905616233437/44723149625000)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,6),false,(230475410760667/357785197000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,3,1),false,(322861/640375)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩,
    ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,1,7),true,(279/1000)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(279/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩,
    ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩]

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
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,6,8) false ((66213614666233493/146644594250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,6) true ((56493656141/78894200000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC068 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,6,9) false ((19982096006443189661/35579307548083750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
    cap_seed hs (2,6,8) false ((1614143075756399/2526093666250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (2,1,9) false ((663395231033/787180625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC052 p),
    cap_seed hs (2,1,8) false ((1061616851941/1144990000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (2,5,9) false ((87073/110000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC051 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,5,6) true ((16905616233437/44723149625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC067 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,6) true ((230475410760667/357785197000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC066 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,5,1) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (2,3,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (2,3,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,4,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,6,8) 7)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.fan (4,1,8) 9)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨2,3,1,6,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,4,1,7,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨5,3,4,6,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨1,2,3,6,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨1,2,3,6,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨1,2,4,5,9⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨6,0,2,3,5⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨6,2,3,5,1⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,3,4,5,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨6,3,4,5,9⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨7,2,3,5,1⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨8,2,1,6,7⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨9,2,1,6,7⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.plucker ⟨9,3,5,6,8⟩)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.affine (0,5,1,6))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (0,1,6,8))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (2,3,1,6))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (2,4,6,7))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (2,4,8,9))

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.affine (2,5,1,6))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (2,6,7,8))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (3,5,1,7))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (3,1,7,8))

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.affine (3,1,7,9))

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.affine (3,6,7,8))

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.affine (4,1,8,9))

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.affine (4,7,8,9))

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.quad (3,8,9,6) [7] false)

def clause56 : Clause := [(rel56.index facts true).getD []]

def terms57 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply signed_clause hs terms57 _ (by decide +kernel)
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
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms58 : SignedPoly := [(3,[(1,9,3)]), (5,[(1,9,4)]), (3,[(1,9,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply signed_clause hs terms58 _ (by decide +kernel)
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
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms59 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply signed_clause hs terms59 _ (by decide +kernel)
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
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel60 : Relation := (.fan (2,4,1) 6)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.fan (2,4,8) 9)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.fan (4,5,8) 9)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (4,6,8) 9)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨2,3,1,6,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨1,0,5,7,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨6,2,3,4,1⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨6,3,5,7,8⟩)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.plucker ⟨7,2,1,6,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨9,4,5,6,8⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.affine (2,4,5,1))

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.affine (2,1,6,7))

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.affine (3,4,1,9))

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.affine (3,5,6,7))

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.affine (4,5,8,9))

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.affine (4,6,8,9))

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨2,3,4,1,6⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (3,4,1,8))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.fan (2,1,8) 6)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨6,2,3,1,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.affine (3,4,6,8))

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (3,4,8,9))

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.affine (3,1,8,9))

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.fan (3,1,8) 7)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨1,2,3,5,6⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨8,3,4,5,6⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.affine (3,5,8,9))

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨9,3,4,1,8⟩)

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.plucker ⟨1,2,5,7,8⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨1,2,4,7,8⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.affine (2,1,6,8))

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.affine (3,6,8,9))

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.fan (2,4,1) 7)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.plucker ⟨8,3,1,6,9⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.affine (2,1,7,8))

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.affine (2,1,8,9))

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨3,2,1,8,9⟩)

def clause114 : Clause := [(rel114.index facts true).getD []]

def rel115 : Relation := (.plucker ⟨8,2,4,5,1⟩)

def clause115 : Clause := [(rel115.index facts true).getD []]

def rel116 : Relation := (.plucker ⟨2,4,5,1,8⟩)

def clause116 : Clause := [(rel116.index facts true).getD []]

def rel117 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause117 : Clause := [(rel117.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,6) [7] false (by decide +kernel),
    clause57_holds p hs,
    clause58_holds p hs,
    clause59_holds p hs,
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 true (by decide) (by decide +kernel),
    equation_clause hs rel115 true (by decide) (by decide +kernel),
    equation_clause hs rel116 true (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[30, 80, 53],⟨areaIndex (0,3,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[29, 82, 81],⟨areaIndex (5,1,6),false,(12727/40000)⟩⟩,
    ⟨.polynomial 2,[27, 72, 56],⟨areaIndex (2,3,7),false,(3263/10000)⟩⟩, ⟨.polynomial 3,[27, 72, 56],⟨areaIndex (2,3,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[14, 49, 42],⟨areaIndex (3,4,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 4,[15, 61, 43],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 5,[14, 55, 40],⟨areaIndex (3,7,8),false,(10621/40000)⟩⟩, ⟨.polynomial 6,[12, 45, 42],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 7,[85, 71, 83, 77, 24],⟨areaIndex (2,3,6),true,(25657/250000)⟩⟩, ⟨.polynomial 8,[86, 70, 85, 75, 26],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩,
    ⟨.polynomial 9,[83, 77, 82, 78, 33],⟨areaIndex (2,7,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 10,[89, 68, 87, 71, 37],⟨areaIndex (3,5,8),true,(186137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(186137/1000000)⟩, ⟨areaIndex (2,7,8),true,(143769/1000000)⟩, ⟨areaIndex (2,3,9),true,(19519/200000)⟩,
    ⟨areaIndex (2,3,6),true,(25657/250000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (3,7,8),false,(10621/40000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (3,4,9),false,(146261/1000000)⟩, ⟨areaIndex (2,3,6),false,(3263/10000)⟩,
    ⟨areaIndex (2,3,7),false,(3263/10000)⟩, ⟨areaIndex (5,1,6),false,(12727/40000)⟩, ⟨areaIndex (0,3,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[89, 69, 88, 71, 21],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 12,[0, 54, 87, 70, 34],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩,
    ⟨.polynomial 13,[1, 53, 87, 71, 35],⟨areaIndex (3,4,7),true,(55899/500000)⟩⟩, ⟨.polynomial 14,[1, 53, 71, 56, 25],⟨areaIndex (4,1,9),true,(45391/250000)⟩⟩,
    ⟨.polynomial 15,[74, 54, 72, 56, 26],⟨areaIndex (4,6,9),true,(19523/125000)⟩⟩, ⟨.polynomial 16,[72, 59, 5, 60, 30],⟨areaIndex (5,6,8),true,(55609/500000)⟩⟩,
    ⟨.polynomial 17,[92, 71, 87, 4, 42],⟨areaIndex (4,1,6),true,(193093/1000000)⟩⟩, ⟨.polynomial 18,[88, 70, 86, 72, 43],⟨areaIndex (1,6,8),true,(22079/125000)⟩⟩,
    ⟨.polynomial 19,[89, 70, 86, 73, 44],⟨areaIndex (1,6,9),true,(22079/125000)⟩⟩, ⟨.polynomial 20,[92, 62, 88, 65, 44],⟨areaIndex (5,1,8),true,(143769/1000000)⟩⟩,
    ⟨.polynomial 21,[93, 6, 88, 66, 45],⟨areaIndex (5,1,9),true,(727/6250)⟩⟩, ⟨.polynomial 22,[105, 78, 104, 14, 22],⟨areaIndex (2,5,6),true,(55773/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(55773/500000)⟩, ⟨areaIndex (5,1,9),true,(727/6250)⟩, ⟨areaIndex (5,1,8),true,(143769/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(22079/125000)⟩, ⟨areaIndex (1,6,8),true,(22079/125000)⟩, ⟨areaIndex (4,1,6),true,(193093/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(55609/500000)⟩, ⟨areaIndex (4,6,9),true,(19523/125000)⟩, ⟨areaIndex (4,1,9),true,(45391/250000)⟩,
    ⟨areaIndex (3,4,7),true,(55899/500000)⟩, ⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[106, 6, 105, 88, 44],⟨areaIndex (0,6,8),true,(24001/250000)⟩⟩, ⟨.polynomial 24,[1, 78, 94, 80, 23],⟨areaIndex (2,3,6),true,(114153/1000000)⟩⟩,
    ⟨.polynomial 24,[2, 79, 95, 81, 22],⟨areaIndex (5,1,6),true,(11131/100000)⟩⟩, ⟨.polynomial 25,[82, 67, 75, 70, 38],⟨areaIndex (5,6,8),true,(144941/1000000)⟩⟩,
    ⟨.polynomial 26,[83, 11, 75, 71, 39],⟨areaIndex (5,6,9),true,(1517/15625)⟩⟩, ⟨.polynomial 27,[99, 81, 97, 83, 26],⟨areaIndex (5,1,7),true,(4241/40000)⟩⟩,
    ⟨.polynomial 28,[15, 64, 79, 69, 23],⟨areaIndex (4,6,7),true,(34219/250000)⟩⟩, ⟨.polynomial 29,[107, 72, 98, 88, 40],⟨areaIndex (2,4,8),true,(177241/500000)⟩⟩,
    ⟨.polynomial 29,[108, 73, 99, 89, 53],⟨areaIndex (3,1,8),true,(168841/500000)⟩⟩, ⟨.polynomial 30,[109, 72, 22, 90, 54],⟨areaIndex (3,7,8),true,(101591/1000000)⟩⟩,
    ⟨.polynomial 31,[2, 69, 101, 72, 39],⟨areaIndex (2,8,9),true,(132959/1000000)⟩⟩, ⟨.polynomial 32,[102, 72, 0, 13, 54],⟨areaIndex (1,8,9),true,(11667/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(11667/125000)⟩, ⟨areaIndex (2,8,9),true,(132959/1000000)⟩, ⟨areaIndex (3,7,8),true,(101591/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(168841/500000)⟩, ⟨areaIndex (2,4,8),true,(177241/500000)⟩, ⟨areaIndex (4,6,7),true,(34219/250000)⟩,
    ⟨areaIndex (5,1,7),true,(4241/40000)⟩, ⟨areaIndex (5,6,9),true,(1517/15625)⟩, ⟨areaIndex (5,6,8),true,(144941/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(11131/100000)⟩, ⟨areaIndex (2,3,6),true,(114153/1000000)⟩, ⟨areaIndex (0,6,8),true,(24001/250000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[103, 70, 25, 16, 51],⟨areaIndex (1,7,8),true,(140747/1000000)⟩⟩, ⟨.polynomial 34,[31, 41, 85, 75, 94],⟨areaIndex (6,8,9),false,(118813/500000)⟩⟩,
    ⟨.polynomial 35,[28, 76, 3, 94, 32],⟨areaIndex (2,4,9),true,(146597/1000000)⟩⟩, ⟨.polynomial 36,[0, 3, 105, 77, 31],⟨areaIndex (2,8,9),true,(142909/1000000)⟩⟩,
    ⟨.polynomial 37,[106, 77, 0, 17, 58],⟨areaIndex (1,8,9),true,(12817/125000)⟩⟩, ⟨.polynomial 38,[107, 74, 103, 20, 55],⟨areaIndex (1,7,9),true,(144169/1000000)⟩⟩,
    ⟨.polynomial 39,[98, 73, 88, 80, 36],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 40,[90, 80, 88, 14, 5],⟨areaIndex (3,5,9),true,(14719/100000)⟩⟩,
    ⟨.polynomial 41,[125, 124, 17],⟨areaIndex (0,5,1),true,(29731/100000)⟩⟩, ⟨.polynomial 42,[125, 20, 25],⟨areaIndex (0,1,8),true,(91409/250000)⟩⟩,
    ⟨.polynomial 43,[20, 115, 99],⟨areaIndex (2,3,1),true,(300153/1000000)⟩⟩, ⟨.polynomial 44,[120, 112, 16],⟨areaIndex (2,4,6),true,(80719/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(80719/250000)⟩, ⟨areaIndex (2,3,1),true,(300153/1000000)⟩, ⟨areaIndex (0,1,8),true,(91409/250000)⟩,
    ⟨areaIndex (0,5,1),true,(29731/100000)⟩, ⟨areaIndex (3,5,9),true,(14719/100000)⟩, ⟨areaIndex (4,7,9),true,(29567/250000)⟩,
    ⟨areaIndex (1,7,9),true,(144169/1000000)⟩, ⟨areaIndex (1,8,9),true,(12817/125000)⟩, ⟨areaIndex (2,8,9),true,(142909/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(146597/1000000)⟩, ⟨areaIndex (6,8,9),false,(118813/500000)⟩, ⟨areaIndex (1,7,8),true,(140747/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 45,[9, 8, 86],⟨areaIndex (2,4,8),true,(191253/500000)⟩⟩, ⟨.polynomial 46,[25, 118, 22],⟨areaIndex (2,5,1),true,(19741/62500)⟩⟩,
    ⟨.polynomial 47,[115, 39, 84],⟨areaIndex (2,6,8),true,(329769/1000000)⟩⟩, ⟨.polynomial 48,[105, 103, 21],⟨areaIndex (3,5,1),true,(11681/40000)⟩⟩,
    ⟨.polynomial 49,[104, 61, 18],⟨areaIndex (1,7,8),false,(106207/250000)⟩⟩, ⟨.polynomial 50,[105, 99, 11],⟨areaIndex (3,1,9),true,(330169/1000000)⟩⟩,
    ⟨.polynomial 51,[103, 20, 88],⟨areaIndex (3,6,8),true,(287591/1000000)⟩⟩, ⟨.polynomial 52,[60, 93, 14],⟨areaIndex (4,1,9),false,(107567/200000)⟩⟩,
    ⟨.polynomial 53,[13, 94, 87],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩, ⟨.polynomial 54,[67],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 55,[68],⟨areaIndex (3,4,6),true,(411739/1000000)⟩⟩, ⟨.polynomial 56,[53],⟨areaIndex (3,6,9),true,(302739/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(302739/1000000)⟩, ⟨areaIndex (3,4,6),true,(411739/1000000)⟩, ⟨areaIndex (3,4,1),true,(411739/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,1,9),false,(107567/200000)⟩, ⟨areaIndex (3,6,8),true,(287591/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(330169/1000000)⟩, ⟨areaIndex (1,7,8),false,(106207/250000)⟩, ⟨areaIndex (3,5,1),true,(11681/40000)⟩,
    ⟨areaIndex (2,6,8),true,(329769/1000000)⟩, ⟨areaIndex (2,5,1),true,(19741/62500)⟩, ⟨areaIndex (2,4,8),true,(191253/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[47, 11, 63, 62, 61, 60],⟨areaIndex (2,4,9),true,(150017/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[137, 82, 64, 63, 62, 61],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[74, 71, 65, 64, 63, 62],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[11, 107, 41, 66, 65, 64, 63],⟨areaIndex (5,1,9),true,(1289/8000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[119, 107, 36, 67, 66, 65, 64],⟨areaIndex (5,6,9),true,(157893/1000000)⟩⟩, ⟨.polynomial 57,[21, 102],⟨areaIndex (4,5,9),true,(72057/500000)⟩⟩,
    ⟨.polynomial 58,[12, 25],⟨areaIndex (4,1,9),true,(259623/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[12, 71, 70, 69, 68, 67],⟨areaIndex (6,8,9),false,(208241/1000000)⟩⟩,
    ⟨.polynomial 59,[8, 100],⟨areaIndex (4,6,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 60,[92, 21, 138],⟨areaIndex (4,1,6),false,(7181/12500)⟩⟩,
    ⟨.polynomial 61,[9, 30, 108],⟨areaIndex (2,4,8),true,(192963/500000)⟩⟩, ⟨.polynomial 62,[5, 109, 108],⟨areaIndex (4,5,8),true,(165057/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(165057/500000)⟩, ⟨areaIndex (2,4,8),true,(192963/500000)⟩, ⟨areaIndex (4,1,6),false,(7181/12500)⟩,
    ⟨areaIndex (4,6,9),true,(237443/1000000)⟩, ⟨areaIndex (6,8,9),false,(208241/1000000)⟩, ⟨areaIndex (4,1,9),true,(259623/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(72057/500000)⟩, ⟨areaIndex (5,6,9),true,(157893/1000000)⟩, ⟨areaIndex (5,1,9),true,(1289/8000)⟩,
    ⟨areaIndex (3,1,9),false,(300283/500000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩, ⟨areaIndex (2,4,9),true,(150017/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 6,[5, 110, 31],⟨areaIndex (4,1,8),true,(455159/1000000)⟩⟩, ⟨.polynomial 63,[4, 111, 105],⟨areaIndex (4,6,8),true,(423443/1000000)⟩⟩,
    ⟨.polynomial 64,[27, 23, 150, 143, 91],⟨areaIndex (2,3,6),true,(58041/500000)⟩⟩, ⟨.polynomial 8,[28, 35, 151, 141, 92],⟨areaIndex (2,3,9),true,(57937/500000)⟩⟩,
    ⟨.polynomial 9,[149, 143, 5, 144, 99],⟨areaIndex (2,7,8),true,(43473/250000)⟩⟩, ⟨.polynomial 11,[30, 134, 153, 19, 86],⟨areaIndex (2,3,4),true,(98507/500000)⟩⟩,
    ⟨.polynomial 13,[0, 21, 151, 135, 99],⟨areaIndex (3,4,7),true,(132093/1000000)⟩⟩, ⟨.polynomial 65,[0, 117, 135, 22, 89],⟨areaIndex (4,7,9),true,(122137/1000000)⟩⟩,
    ⟨.polynomial 66,[124, 6, 8, 61, 85],⟨areaIndex (4,5,6),true,(70307/500000)⟩⟩, ⟨.polynomial 67,[36, 8, 35, 125, 110],⟨areaIndex (5,1,8),true,(51721/250000)⟩⟩,
    ⟨.polynomial 68,[37, 45, 161, 0, 109],⟨areaIndex (5,1,7),true,(121649/1000000)⟩⟩, ⟨.polynomial 18,[152, 50, 150, 136, 107],⟨areaIndex (1,6,8),true,(37457/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(37457/200000)⟩, ⟨areaIndex (5,1,7),true,(121649/1000000)⟩, ⟨areaIndex (5,1,8),true,(51721/250000)⟩,
    ⟨areaIndex (4,5,6),true,(70307/500000)⟩, ⟨areaIndex (4,7,9),true,(122137/1000000)⟩, ⟨areaIndex (3,4,7),true,(132093/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(98507/500000)⟩, ⟨areaIndex (2,7,8),true,(43473/250000)⟩, ⟨areaIndex (2,3,9),true,(57937/500000)⟩,
    ⟨areaIndex (2,3,6),true,(58041/500000)⟩, ⟨areaIndex (4,6,8),true,(423443/1000000)⟩, ⟨areaIndex (4,1,8),true,(455159/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 20,[34, 11, 151, 128, 107],⟨areaIndex (5,1,8),true,(42067/200000)⟩⟩, ⟨.polynomial 22,[167, 140, 166, 10, 84],⟨areaIndex (2,5,6),true,(115479/1000000)⟩⟩,
    ⟨.polynomial 69,[168, 5, 167, 38, 106],⟨areaIndex (0,4,6),true,(114031/1000000)⟩⟩, ⟨.polynomial 70,[169, 13, 0, 36, 109],⟨areaIndex (0,6,8),true,(29877/250000)⟩⟩,
    ⟨.polynomial 71,[40, 141, 157, 29, 18],⟨areaIndex (2,3,6),true,(118923/1000000)⟩⟩, ⟨.polynomial 71,[41, 142, 158, 30, 85],⟨areaIndex (4,1,6),true,(67/320)⟩⟩,
    ⟨.polynomial 24,[4, 143, 159, 145, 86],⟨areaIndex (5,1,6),true,(112431/1000000)⟩⟩, ⟨.polynomial 25,[146, 17, 36, 10, 102],⟨areaIndex (5,6,8),true,(221459/1000000)⟩⟩,
    ⟨.polynomial 72,[33, 126, 141, 18, 100],⟨areaIndex (4,6,7),true,(172021/1000000)⟩⟩, ⟨.polynomial 73,[148, 127, 142, 1, 101],⟨areaIndex (5,6,7),true,(103079/1000000)⟩⟩,
    ⟨.polynomial 74,[162, 128, 17, 130, 41],⟨areaIndex (2,6,7),true,(99143/1000000)⟩⟩, ⟨.polynomial 30,[171, 38, 18, 152, 116],⟨areaIndex (3,7,8),true,(11813/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11813/100000)⟩, ⟨areaIndex (2,6,7),true,(99143/1000000)⟩, ⟨areaIndex (5,6,7),true,(103079/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(172021/1000000)⟩, ⟨areaIndex (5,6,8),true,(221459/1000000)⟩, ⟨areaIndex (5,1,6),true,(112431/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(67/320)⟩, ⟨areaIndex (2,3,6),true,(118923/1000000)⟩, ⟨areaIndex (0,6,8),true,(29877/250000)⟩,
    ⟨areaIndex (0,4,6),true,(114031/1000000)⟩, ⟨areaIndex (2,5,6),true,(115479/1000000)⟩, ⟨areaIndex (5,1,8),true,(42067/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 32,[163, 133, 56, 11, 115],⟨areaIndex (1,8,9),true,(21109/200000)⟩⟩, ⟨.polynomial 75,[24, 131, 40, 13, 101],⟨areaIndex (1,7,8),true,(157471/1000000)⟩⟩,
    ⟨.polynomial 35,[22, 136, 58, 154, 92],⟨areaIndex (2,4,9),true,(164547/1000000)⟩⟩, ⟨.polynomial 36,[0, 2, 165, 137, 43],⟨areaIndex (2,8,9),true,(76147/500000)⟩⟩,
    ⟨.polynomial 36,[1, 3, 166, 138, 38],⟨areaIndex (4,1,9),true,(37893/125000)⟩⟩, ⟨.polynomial 37,[167, 138, 1, 37, 119],⟨areaIndex (1,8,9),true,(22507/200000)⟩⟩,
    ⟨.polynomial 76,[158, 134, 42, 140, 96],⟨areaIndex (4,6,9),true,(25163/100000)⟩⟩, ⟨.polynomial 77,[0, 140, 141, 38, 35],⟨areaIndex (4,5,9),true,(45723/250000)⟩⟩,
    ⟨.polynomial 41,[185, 184, 13],⟨areaIndex (0,5,1),true,(298431/1000000)⟩⟩, ⟨.polynomial 42,[185, 17, 21],⟨areaIndex (0,1,8),true,(399793/1000000)⟩⟩,
    ⟨.polynomial 43,[17, 175, 159],⟨areaIndex (2,3,1),true,(304923/1000000)⟩⟩, ⟨.polynomial 78,[130, 57, 114],⟨areaIndex (2,4,5),false,(429831/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(429831/500000)⟩, ⟨areaIndex (2,3,1),true,(304923/1000000)⟩, ⟨areaIndex (0,1,8),true,(399793/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(298431/1000000)⟩, ⟨areaIndex (4,5,9),true,(45723/250000)⟩, ⟨areaIndex (4,6,9),true,(25163/100000)⟩,
    ⟨areaIndex (1,8,9),true,(22507/200000)⟩, ⟨areaIndex (4,1,9),true,(37893/125000)⟩, ⟨areaIndex (2,8,9),true,(76147/500000)⟩,
    ⟨areaIndex (2,4,9),true,(164547/1000000)⟩, ⟨areaIndex (1,7,8),true,(157471/1000000)⟩, ⟨areaIndex (1,8,9),true,(21109/200000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 44,[181, 13, 15],⟨areaIndex (2,4,6),true,(91041/250000)⟩⟩, ⟨.polynomial 45,[10, 9, 147],⟨areaIndex (2,4,8),true,(409841/1000000)⟩⟩,
    ⟨.polynomial 46,[24, 179, 19],⟨areaIndex (2,5,1),true,(32091/100000)⟩⟩, ⟨.polynomial 79,[180, 16, 147],⟨areaIndex (2,1,7),true,(285143/1000000)⟩⟩,
    ⟨.polynomial 47,[17, 35, 146],⟨areaIndex (2,6,8),true,(73207/200000)⟩⟩, ⟨.polynomial 80,[108, 59, 12],⟨areaIndex (3,4,1),true,(121763/250000)⟩⟩,
    ⟨.polynomial 48,[168, 166, 31],⟨areaIndex (3,5,1),true,(307649/1000000)⟩⟩, ⟨.polynomial 81,[169, 164, 21],⟨areaIndex (3,5,6),true,(289079/1000000)⟩⟩,
    ⟨.polynomial 49,[168, 20, 18],⟨areaIndex (3,1,8),true,(368601/1000000)⟩⟩, ⟨.polynomial 49,[169, 126, 21],⟨areaIndex (1,7,8),false,(408289/1000000)⟩⟩,
    ⟨.polynomial 51,[167, 22, 152],⟨areaIndex (3,6,8),true,(30413/100000)⟩⟩, ⟨.polynomial 82,[15, 157, 156],⟨areaIndex (4,5,8),true,(92223/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(92223/250000)⟩, ⟨areaIndex (3,6,8),true,(30413/100000)⟩, ⟨areaIndex (1,7,8),false,(408289/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(368601/1000000)⟩, ⟨areaIndex (3,5,6),true,(289079/1000000)⟩, ⟨areaIndex (3,5,1),true,(307649/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(121763/250000)⟩, ⟨areaIndex (2,6,8),true,(73207/200000)⟩, ⟨areaIndex (2,1,7),true,(285143/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(32091/100000)⟩, ⟨areaIndex (2,4,8),true,(409841/1000000)⟩, ⟨areaIndex (2,4,6),true,(91041/250000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 52,[19, 158, 18],⟨areaIndex (4,1,8),true,(508679/1000000)⟩⟩, ⟨.polynomial 52,[126, 159, 19],⟨areaIndex (4,1,9),false,(131959/250000)⟩⟩,
    ⟨.polynomial 83,[19, 160, 154],⟨areaIndex (4,6,8),true,(43763/100000)⟩⟩, ⟨.polynomial 53,[43, 161, 154],⟨areaIndex (4,7,8),true,(308137/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[46, 14, 127, 126, 125, 124],⟨areaIndex (2,4,9),true,(33101/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[150, 17, 144, 128, 127, 126, 125],⟨areaIndex (2,5,9),false,(781581/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[11, 170, 41, 129, 128, 127, 126],⟨areaIndex (5,1,9),true,(183541/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[11, 46, 35, 130, 129, 128, 127],⟨areaIndex (5,6,9),true,(203153/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[9, 132, 131, 130, 129, 128],⟨areaIndex (6,8,9),false,(20373/100000)⟩⟩, ⟨.polynomial 60,[152, 20, 198],⟨areaIndex (4,1,6),false,(66649/125000)⟩⟩,
    ⟨.polynomial 61,[5, 30, 168],⟨areaIndex (2,4,8),true,(410799/1000000)⟩⟩, ⟨.polynomial 84,[53, 200, 24, 22, 154],⟨areaIndex (2,3,6),true,(2041/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(2041/15625)⟩, ⟨areaIndex (2,4,8),true,(410799/1000000)⟩, ⟨areaIndex (4,1,6),false,(66649/125000)⟩,
    ⟨areaIndex (6,8,9),false,(20373/100000)⟩, ⟨areaIndex (5,6,9),true,(203153/1000000)⟩, ⟨areaIndex (5,1,9),true,(183541/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(781581/1000000)⟩, ⟨areaIndex (2,4,9),true,(33101/200000)⟩, ⟨areaIndex (4,7,8),true,(308137/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(43763/100000)⟩, ⟨areaIndex (4,1,9),false,(131959/250000)⟩, ⟨areaIndex (4,1,8),true,(508679/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 9,[205, 199, 1, 20, 155],⟨areaIndex (2,7,8),true,(183447/1000000)⟩⟩, ⟨.polynomial 11,[26, 190, 209, 19, 142],⟨areaIndex (2,3,4),true,(21047/100000)⟩⟩,
    ⟨.polynomial 13,[0, 10, 207, 191, 155],⟨areaIndex (3,4,7),true,(69821/500000)⟩⟩, ⟨.polynomial 85,[1, 173, 4, 191, 145],⟨areaIndex (2,4,9),true,(173893/1000000)⟩⟩,
    ⟨.polynomial 65,[1, 174, 192, 12, 146],⟨areaIndex (4,7,9),true,(125333/1000000)⟩⟩, ⟨.polynomial 66,[181, 14, 17, 47, 142],⟨areaIndex (4,5,6),true,(80407/500000)⟩⟩,
    ⟨.polynomial 67,[33, 17, 32, 182, 167],⟨areaIndex (5,1,8),true,(230903/1000000)⟩⟩, ⟨.polynomial 68,[34, 41, 218, 0, 166],⟨areaIndex (5,1,7),true,(2127/15625)⟩⟩,
    ⟨.polynomial 18,[209, 23, 207, 193, 164],⟨areaIndex (1,6,8),true,(96449/500000)⟩⟩, ⟨.polynomial 22,[223, 25, 222, 9, 140],⟨areaIndex (2,5,6),true,(4907/40000)⟩⟩,
    ⟨.polynomial 23,[224, 50, 223, 29, 162],⟨areaIndex (0,6,8),true,(144539/1000000)⟩⟩, ⟨.polynomial 71,[34, 196, 212, 84, 13],⟨areaIndex (2,3,6),true,(135333/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(135333/1000000)⟩, ⟨areaIndex (0,6,8),true,(144539/1000000)⟩, ⟨areaIndex (2,5,6),true,(4907/40000)⟩,
    ⟨areaIndex (1,6,8),true,(96449/500000)⟩, ⟨areaIndex (5,1,7),true,(2127/15625)⟩, ⟨areaIndex (5,1,8),true,(230903/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(80407/500000)⟩, ⟨areaIndex (4,7,9),true,(125333/1000000)⟩, ⟨areaIndex (2,4,9),true,(173893/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(69821/500000)⟩, ⟨areaIndex (2,3,4),true,(21047/100000)⟩, ⟨areaIndex (2,7,8),true,(183447/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 71,[35, 197, 213, 85, 140],⟨areaIndex (4,1,6),true,(221143/1000000)⟩⟩, ⟨.polynomial 24,[3, 198, 214, 29, 141],⟨areaIndex (5,1,6),true,(23471/200000)⟩⟩,
    ⟨.polynomial 25,[30, 23, 27, 8, 157],⟨areaIndex (5,6,8),true,(244973/1000000)⟩⟩, ⟨.polynomial 73,[31, 181, 196, 0, 155],⟨areaIndex (5,6,7),true,(54999/500000)⟩⟩,
    ⟨.polynomial 74,[36, 182, 15, 184, 30],⟨areaIndex (2,6,7),true,(21347/200000)⟩⟩, ⟨.polynomial 29,[225, 28, 216, 206, 170],⟨areaIndex (3,1,8),true,(92633/250000)⟩⟩,
    ⟨.polynomial 30,[226, 26, 17, 207, 171],⟨areaIndex (3,7,8),true,(3837/31250)⟩⟩, ⟨.polynomial 86,[28, 188, 189, 4, 157],⟨areaIndex (6,8,9),true,(12057/125000)⟩⟩,
    ⟨.polynomial 75,[31, 186, 28, 11, 156],⟨areaIndex (1,7,8),true,(84627/500000)⟩⟩, ⟨.polynomial 36,[17, 51, 219, 191, 31],⟨areaIndex (2,8,9),true,(3187/20000)⟩⟩,
    ⟨.polynomial 36,[18, 52, 220, 192, 92],⟨areaIndex (4,1,9),true,(155647/500000)⟩⟩, ⟨.polynomial 37,[221, 192, 1, 28, 29],⟨areaIndex (1,8,9),true,(119999/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(119999/1000000)⟩, ⟨areaIndex (4,1,9),true,(155647/500000)⟩, ⟨areaIndex (2,8,9),true,(3187/20000)⟩,
    ⟨areaIndex (1,7,8),true,(84627/500000)⟩, ⟨areaIndex (6,8,9),true,(12057/125000)⟩, ⟨areaIndex (3,7,8),true,(3837/31250)⟩,
    ⟨areaIndex (3,1,8),true,(92633/250000)⟩, ⟨areaIndex (2,6,7),true,(21347/200000)⟩, ⟨areaIndex (5,6,7),true,(54999/500000)⟩,
    ⟨areaIndex (5,6,8),true,(244973/1000000)⟩, ⟨areaIndex (5,1,6),true,(23471/200000)⟩, ⟨areaIndex (4,1,6),true,(221143/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 76,[212, 4, 96, 194, 150],⟨areaIndex (4,6,9),true,(253827/1000000)⟩⟩, ⟨.polynomial 77,[0, 194, 195, 29, 28],⟨areaIndex (4,5,9),true,(41721/200000)⟩⟩,
    ⟨.polynomial 41,[239, 238, 12],⟨areaIndex (0,5,1),true,(60671/200000)⟩⟩, ⟨.polynomial 42,[239, 16, 18],⟨areaIndex (0,1,8),true,(430437/1000000)⟩⟩,
    ⟨.polynomial 43,[16, 229, 213],⟨areaIndex (2,3,1),true,(321333/1000000)⟩⟩, ⟨.polynomial 78,[184, 50, 168],⟨areaIndex (2,4,5),false,(53413/62500)⟩⟩,
    ⟨.polynomial 45,[26, 8, 200],⟨areaIndex (2,4,8),true,(426243/1000000)⟩⟩, ⟨.polynomial 46,[21, 232, 17],⟨areaIndex (2,5,1),true,(33303/100000)⟩⟩,
    ⟨.polynomial 79,[233, 15, 200],⟨areaIndex (2,1,7),true,(58547/200000)⟩⟩, ⟨.polynomial 47,[16, 32, 199],⟨areaIndex (2,6,8),true,(191591/500000)⟩⟩,
    ⟨.polynomial 87,[176, 16, 45],⟨areaIndex (3,4,1),true,(10939/20000)⟩⟩, ⟨.polynomial 48,[221, 219, 27],⟨areaIndex (3,5,1),true,(20133/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(20133/62500)⟩, ⟨areaIndex (3,4,1),true,(10939/20000)⟩, ⟨areaIndex (2,6,8),true,(191591/500000)⟩,
    ⟨areaIndex (2,1,7),true,(58547/200000)⟩, ⟨areaIndex (2,5,1),true,(33303/100000)⟩, ⟨areaIndex (2,4,8),true,(426243/1000000)⟩,
    ⟨areaIndex (2,4,5),false,(53413/62500)⟩, ⟨areaIndex (2,3,1),true,(321333/1000000)⟩, ⟨areaIndex (0,1,8),true,(430437/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(60671/200000)⟩, ⟨areaIndex (4,5,9),true,(41721/200000)⟩, ⟨areaIndex (4,6,9),true,(253827/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 81,[222, 217, 20],⟨areaIndex (3,5,6),true,(147999/500000)⟩⟩, ⟨.polynomial 49,[221, 18, 16],⟨areaIndex (3,1,8),true,(192519/500000)⟩⟩,
    ⟨.polynomial 49,[222, 179, 19],⟨areaIndex (1,7,8),false,(80727/200000)⟩⟩, ⟨.polynomial 51,[220, 20, 205],⟨areaIndex (3,6,8),true,(19299/62500)⟩⟩,
    ⟨.polynomial 82,[14, 210, 209],⟨areaIndex (4,5,8),true,(78921/200000)⟩⟩, ⟨.polynomial 52,[18, 211, 17],⟨areaIndex (4,1,8),true,(524293/1000000)⟩⟩,
    ⟨.polynomial 52,[179, 212, 18],⟨areaIndex (4,1,9),false,(130093/250000)⟩⟩, ⟨.polynomial 83,[18, 213, 23],⟨areaIndex (4,6,8),true,(443283/1000000)⟩⟩,
    ⟨.polynomial 53,[39, 214, 207],⟨areaIndex (4,7,8),true,(311333/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[202, 15, 196, 180, 179, 178, 177],⟨areaIndex (2,5,9),false,(780203/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[10, 222, 39, 181, 180, 179, 178],⟨areaIndex (5,1,9),true,(193099/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[10, 41, 32, 182, 181, 180, 179],⟨areaIndex (5,6,9),true,(110317/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(110317/500000)⟩, ⟨areaIndex (5,1,9),true,(193099/1000000)⟩, ⟨areaIndex (2,5,9),false,(780203/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(311333/1000000)⟩, ⟨areaIndex (4,6,8),true,(443283/1000000)⟩, ⟨areaIndex (4,1,9),false,(130093/250000)⟩,
    ⟨areaIndex (4,1,8),true,(524293/1000000)⟩, ⟨areaIndex (4,5,8),true,(78921/200000)⟩, ⟨areaIndex (3,6,8),true,(19299/62500)⟩,
    ⟨areaIndex (1,7,8),false,(80727/200000)⟩, ⟨areaIndex (3,1,8),true,(192519/500000)⟩, ⟨areaIndex (3,5,6),true,(147999/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[8, 184, 183, 182, 181, 180],⟨areaIndex (6,8,9),false,(202461/1000000)⟩⟩, ⟨.polynomial 88,[198, 250, 15],⟨areaIndex (1,6,8),false,(451003/1000000)⟩⟩,
    ⟨.polynomial 64,[21, 16, 258, 251, 199],⟨areaIndex (2,3,6),true,(142127/1000000)⟩⟩, ⟨.polynomial 9,[256, 250, 20, 18, 206],⟨areaIndex (2,7,8),true,(191161/1000000)⟩⟩,
    ⟨.polynomial 11,[23, 241, 260, 17, 193],⟨areaIndex (2,3,4),true,(45371/200000)⟩⟩, ⟨.polynomial 13,[0, 8, 258, 242, 206],⟨areaIndex (3,4,7),true,(74261/500000)⟩⟩,
    ⟨.polynomial 85,[1, 224, 23, 242, 196],⟨areaIndex (2,4,9),true,(91401/500000)⟩⟩, ⟨.polynomial 65,[1, 225, 243, 10, 197],⟨areaIndex (4,7,9),true,(128713/1000000)⟩⟩,
    ⟨.polynomial 66,[232, 12, 15, 43, 193],⟨areaIndex (4,5,6),true,(175203/1000000)⟩⟩, ⟨.polynomial 67,[30, 15, 29, 233, 218],⟨areaIndex (5,1,8),true,(7601/31250)⟩⟩,
    ⟨.polynomial 68,[31, 37, 269, 0, 217],⟨areaIndex (5,1,7),true,(29129/200000)⟩⟩, ⟨.polynomial 17,[265, 244, 260, 24, 215],⟨areaIndex (4,1,6),true,(112637/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(112637/500000)⟩, ⟨areaIndex (5,1,7),true,(29129/200000)⟩, ⟨areaIndex (5,1,8),true,(7601/31250)⟩,
    ⟨areaIndex (4,5,6),true,(175203/1000000)⟩, ⟨areaIndex (4,7,9),true,(128713/1000000)⟩, ⟨areaIndex (2,4,9),true,(91401/500000)⟩,
    ⟨areaIndex (3,4,7),true,(74261/500000)⟩, ⟨areaIndex (2,3,4),true,(45371/200000)⟩, ⟨areaIndex (2,7,8),true,(191161/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(142127/1000000)⟩, ⟨areaIndex (1,6,8),false,(451003/1000000)⟩, ⟨areaIndex (6,8,9),false,(202461/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 22,[274, 23, 273, 9, 191],⟨areaIndex (2,5,6),true,(6403/50000)⟩⟩, ⟨.polynomial 23,[275, 46, 274, 27, 213],⟨areaIndex (0,6,8),true,(154543/1000000)⟩⟩,
    ⟨.polynomial 24,[1, 247, 263, 25, 190],⟨areaIndex (5,1,6),true,(60431/500000)⟩⟩, ⟨.polynomial 89,[264, 23, 29, 248, 13],⟨areaIndex (2,3,6),true,(4459/31250)⟩⟩,
    ⟨.polynomial 89,[265, 24, 30, 249, 192],⟨areaIndex (1,6,8),true,(197219/1000000)⟩⟩, ⟨.polynomial 25,[28, 21, 25, 8, 208],⟨areaIndex (5,6,8),true,(258789/1000000)⟩⟩,
    ⟨.polynomial 72,[139, 232, 247, 22, 206],⟨areaIndex (4,6,7),true,(176107/1000000)⟩⟩, ⟨.polynomial 73,[30, 233, 248, 1, 207],⟨areaIndex (5,6,7),true,(28567/250000)⟩⟩,
    ⟨.polynomial 74,[35, 234, 16, 236, 29],⟨areaIndex (2,6,7),true,(27873/250000)⟩⟩, ⟨.polynomial 30,[277, 24, 17, 258, 222],⟨areaIndex (3,7,8),true,(126551/1000000)⟩⟩,
    ⟨.polynomial 90,[259, 46, 32, 240, 207],⟨areaIndex (3,8,9),true,(94479/1000000)⟩⟩, ⟨.polynomial 86,[27, 240, 241, 5, 209],⟨areaIndex (6,8,9),true,(99207/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(99207/1000000)⟩, ⟨areaIndex (3,8,9),true,(94479/1000000)⟩, ⟨areaIndex (3,7,8),true,(126551/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(27873/250000)⟩, ⟨areaIndex (5,6,7),true,(28567/250000)⟩, ⟨areaIndex (4,6,7),true,(176107/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(258789/1000000)⟩, ⟨areaIndex (1,6,8),true,(197219/1000000)⟩, ⟨areaIndex (2,3,6),true,(4459/31250)⟩,
    ⟨areaIndex (5,1,6),true,(60431/500000)⟩, ⟨areaIndex (0,6,8),true,(154543/1000000)⟩, ⟨areaIndex (2,5,6),true,(6403/50000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 75,[30, 238, 27, 7, 208],⟨areaIndex (1,7,8),true,(174667/1000000)⟩⟩, ⟨.polynomial 36,[18, 49, 271, 243, 30],⟨areaIndex (2,8,9),true,(33237/200000)⟩⟩,
    ⟨.polynomial 36,[19, 50, 272, 244, 144],⟨areaIndex (4,1,9),true,(160027/500000)⟩⟩, ⟨.polynomial 37,[273, 244, 1, 28, 29],⟨areaIndex (1,8,9),true,(24771/200000)⟩⟩,
    ⟨.polynomial 76,[264, 4, 148, 246, 202],⟨areaIndex (4,6,9),true,(255577/1000000)⟩⟩, ⟨.polynomial 77,[0, 246, 247, 29, 28],⟨areaIndex (4,5,9),true,(109373/500000)⟩⟩,
    ⟨.polynomial 41,[291, 290, 15],⟨areaIndex (0,5,1),true,(153431/500000)⟩⟩, ⟨.polynomial 42,[291, 17, 14],⟨areaIndex (0,1,8),true,(222381/500000)⟩⟩,
    ⟨.polynomial 43,[16, 281, 265],⟨areaIndex (2,3,1),true,(20543/62500)⟩⟩, ⟨.polynomial 78,[236, 49, 220],⟨areaIndex (2,4,5),false,(105311/125000)⟩⟩,
    ⟨.polynomial 44,[287, 13, 15],⟨areaIndex (2,4,6),true,(380599/1000000)⟩⟩, ⟨.polynomial 45,[28, 9, 253],⟨areaIndex (2,4,8),true,(441987/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(441987/1000000)⟩, ⟨areaIndex (2,4,6),true,(380599/1000000)⟩, ⟨areaIndex (2,4,5),false,(105311/125000)⟩,
    ⟨areaIndex (2,3,1),true,(20543/62500)⟩, ⟨areaIndex (0,1,8),true,(222381/500000)⟩, ⟨areaIndex (0,5,1),true,(153431/500000)⟩,
    ⟨areaIndex (4,5,9),true,(109373/500000)⟩, ⟨areaIndex (4,6,9),true,(255577/1000000)⟩, ⟨areaIndex (1,8,9),true,(24771/200000)⟩,
    ⟨areaIndex (4,1,9),true,(160027/500000)⟩, ⟨areaIndex (2,8,9),true,(33237/200000)⟩, ⟨areaIndex (1,7,8),true,(174667/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 46,[23, 285, 21],⟨areaIndex (2,5,1),true,(170961/500000)⟩⟩, ⟨.polynomial 79,[286, 16, 253],⟨areaIndex (2,1,7),true,(74373/250000)⟩⟩,
    ⟨.polynomial 47,[17, 34, 252],⟨areaIndex (2,6,8),true,(395653/1000000)⟩⟩, ⟨.polynomial 87,[229, 49, 45],⟨areaIndex (3,4,1),true,(57707/100000)⟩⟩,
    ⟨.polynomial 91,[230, 48, 44],⟨areaIndex (3,4,6),true,(209903/500000)⟩⟩, ⟨.polynomial 92,[277, 18, 259],⟨areaIndex (3,4,8),true,(280479/1000000)⟩⟩,
    ⟨.polynomial 48,[276, 274, 31],⟨areaIndex (3,5,1),true,(66329/200000)⟩⟩, ⟨.polynomial 81,[277, 272, 23],⟨areaIndex (3,5,6),true,(75067/250000)⟩⟩,
    ⟨.polynomial 49,[276, 22, 19],⟨areaIndex (3,1,8),true,(197109/500000)⟩⟩, ⟨.polynomial 49,[277, 234, 23],⟨areaIndex (1,7,8),false,(99967/250000)⟩⟩,
    ⟨.polynomial 51,[275, 24, 260],⟨areaIndex (3,6,8),true,(312551/1000000)⟩⟩, ⟨.polynomial 82,[17, 265, 264],⟨areaIndex (4,5,8),true,(202373/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(202373/500000)⟩, ⟨areaIndex (3,6,8),true,(312551/1000000)⟩, ⟨areaIndex (1,7,8),false,(99967/250000)⟩,
    ⟨areaIndex (3,1,8),true,(197109/500000)⟩, ⟨areaIndex (3,5,6),true,(75067/250000)⟩, ⟨areaIndex (3,5,1),true,(66329/200000)⟩,
    ⟨areaIndex (3,4,8),true,(280479/1000000)⟩, ⟨areaIndex (3,4,6),true,(209903/500000)⟩, ⟨areaIndex (3,4,1),true,(57707/100000)⟩,
    ⟨areaIndex (2,6,8),true,(395653/1000000)⟩, ⟨areaIndex (2,1,7),true,(74373/250000)⟩, ⟨areaIndex (2,5,1),true,(170961/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 52,[21, 266, 20],⟨areaIndex (4,1,8),true,(536909/1000000)⟩⟩, ⟨.polynomial 52,[234, 267, 21],⟨areaIndex (4,1,9),false,(129129/250000)⟩⟩,
    ⟨.polynomial 83,[21, 268, 26],⟨areaIndex (4,6,8),true,(55973/125000)⟩⟩, ⟨.polynomial 53,[43, 269, 262],⟨areaIndex (4,7,8),true,(314713/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[257, 18, 251, 235, 234, 233, 232],⟨areaIndex (2,5,9),false,(776897/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[10, 277, 43, 236, 235, 234, 233],⟨areaIndex (5,1,9),true,(199057/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[10, 45, 36, 237, 236, 235, 234],⟨areaIndex (5,6,9),true,(232107/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[8, 239, 238, 237, 236, 235],⟨areaIndex (6,8,9),false,(100717/500000)⟩⟩,
    ⟨.polynomial 60,[21, 305, 44],⟨areaIndex (2,4,1),true,(698873/1000000)⟩⟩, ⟨.polynomial 88,[254, 306, 18],⟨areaIndex (1,6,8),false,(109633/250000)⟩⟩,
    ⟨.polynomial 64,[25, 19, 314, 307, 255],⟨areaIndex (2,3,6),true,(149587/1000000)⟩⟩, ⟨.polynomial 9,[312, 306, 23, 21, 262],⟨areaIndex (2,7,8),true,(98969/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98969/500000)⟩, ⟨areaIndex (2,3,6),true,(149587/1000000)⟩, ⟨areaIndex (1,6,8),false,(109633/250000)⟩,
    ⟨areaIndex (2,4,1),true,(698873/1000000)⟩, ⟨areaIndex (6,8,9),false,(100717/500000)⟩, ⟨areaIndex (5,6,9),true,(232107/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(199057/1000000)⟩, ⟨areaIndex (2,5,9),false,(776897/1000000)⟩, ⟨areaIndex (4,7,8),true,(314713/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(55973/125000)⟩, ⟨areaIndex (4,1,9),false,(129129/250000)⟩, ⟨areaIndex (4,1,8),true,(536909/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 11,[27, 18, 316, 20, 249],⟨areaIndex (2,3,4),true,(9419/40000)⟩⟩, ⟨.polynomial 13,[0, 9, 314, 19, 262],⟨areaIndex (3,4,7),true,(30817/200000)⟩⟩,
    ⟨.polynomial 85,[1, 280, 26, 298, 252],⟨areaIndex (2,4,9),true,(94811/500000)⟩⟩, ⟨.polynomial 65,[1, 281, 299, 11, 253],⟨areaIndex (4,7,9),true,(131217/1000000)⟩⟩,
    ⟨.polynomial 66,[288, 13, 16, 52, 249],⟨areaIndex (4,5,6),true,(22639/125000)⟩⟩, ⟨.polynomial 67,[34, 16, 33, 289, 274],⟨areaIndex (5,1,8),true,(62959/250000)⟩⟩,
    ⟨.polynomial 68,[35, 41, 325, 0, 273],⟨areaIndex (5,1,7),true,(151333/1000000)⟩⟩, ⟨.polynomial 17,[10, 300, 316, 27, 271],⟨areaIndex (4,1,6),true,(231627/1000000)⟩⟩,
    ⟨.polynomial 22,[330, 24, 329, 9, 247],⟨areaIndex (2,5,6),true,(131489/1000000)⟩⟩, ⟨.polynomial 23,[331, 51, 330, 30, 269],⟨areaIndex (0,6,8),true,(16101/100000)⟩⟩,
    ⟨.polynomial 24,[1, 303, 319, 26, 246],⟨areaIndex (5,1,6),true,(7691/62500)⟩⟩, ⟨.polynomial 89,[320, 24, 32, 304, 13],⟨areaIndex (2,3,6),true,(150189/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(150189/1000000)⟩, ⟨areaIndex (5,1,6),true,(7691/62500)⟩, ⟨areaIndex (0,6,8),true,(16101/100000)⟩,
    ⟨areaIndex (2,5,6),true,(131489/1000000)⟩, ⟨areaIndex (4,1,6),true,(231627/1000000)⟩, ⟨areaIndex (5,1,7),true,(151333/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(62959/250000)⟩, ⟨areaIndex (4,5,6),true,(22639/125000)⟩, ⟨areaIndex (4,7,9),true,(131217/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(94811/500000)⟩, ⟨areaIndex (3,4,7),true,(30817/200000)⟩, ⟨areaIndex (2,3,4),true,(9419/40000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 89,[321, 25, 33, 305, 248],⟨areaIndex (1,6,8),true,(201847/1000000)⟩⟩, ⟨.polynomial 25,[29, 22, 26, 8, 264],⟨areaIndex (5,6,8),true,(13341/50000)⟩⟩,
    ⟨.polynomial 72,[33, 288, 303, 23, 262],⟨areaIndex (4,6,7),true,(22337/125000)⟩⟩, ⟨.polynomial 73,[31, 289, 304, 1, 263],⟨areaIndex (5,6,7),true,(58401/500000)⟩⟩,
    ⟨.polynomial 74,[38, 290, 16, 292, 30],⟨areaIndex (2,6,7),true,(4609/40000)⟩⟩, ⟨.polynomial 30,[333, 25, 17, 35, 278],⟨areaIndex (3,7,8),true,(16299/125000)⟩⟩,
    ⟨.polynomial 90,[36, 50, 33, 296, 263],⟨areaIndex (3,8,9),true,(1217/12500)⟩⟩, ⟨.polynomial 75,[30, 293, 27, 6, 263],⟨areaIndex (1,7,8),true,(89947/500000)⟩⟩,
    ⟨.polynomial 93,[29, 52, 298, 7, 265],⟨areaIndex (6,8,9),true,(5061/50000)⟩⟩, ⟨.polynomial 36,[18, 53, 327, 299, 31],⟨areaIndex (2,8,9),true,(6817/40000)⟩⟩,
    ⟨.polynomial 36,[19, 54, 328, 300, 200],⟨areaIndex (4,1,9),true,(325789/1000000)⟩⟩, ⟨.polynomial 37,[329, 300, 1, 29, 30],⟨areaIndex (1,8,9),true,(126743/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(126743/1000000)⟩, ⟨areaIndex (4,1,9),true,(325789/1000000)⟩, ⟨areaIndex (2,8,9),true,(6817/40000)⟩,
    ⟨areaIndex (6,8,9),true,(5061/50000)⟩, ⟨areaIndex (1,7,8),true,(89947/500000)⟩, ⟨areaIndex (3,8,9),true,(1217/12500)⟩,
    ⟨areaIndex (3,7,8),true,(16299/125000)⟩, ⟨areaIndex (2,6,7),true,(4609/40000)⟩, ⟨areaIndex (5,6,7),true,(58401/500000)⟩,
    ⟨areaIndex (4,6,7),true,(22337/125000)⟩, ⟨areaIndex (5,6,8),true,(13341/50000)⟩, ⟨areaIndex (1,6,8),true,(201847/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 76,[320, 3, 204, 302, 258],⟨areaIndex (4,6,9),true,(256857/1000000)⟩⟩, ⟨.polynomial 77,[0, 302, 303, 30, 29],⟨areaIndex (4,5,9),true,(225749/1000000)⟩⟩,
    ⟨.polynomial 41,[347, 346, 15],⟨areaIndex (0,5,1),true,(4829/15625)⟩⟩, ⟨.polynomial 42,[347, 17, 14],⟨areaIndex (0,1,8),true,(455857/1000000)⟩⟩,
    ⟨.polynomial 43,[16, 337, 321],⟨areaIndex (2,3,1),true,(336189/1000000)⟩⟩, ⟨.polynomial 78,[292, 52, 276],⟨areaIndex (2,4,5),false,(208399/250000)⟩⟩,
    ⟨.polynomial 44,[343, 13, 15],⟨areaIndex (2,4,6),true,(386921/1000000)⟩⟩, ⟨.polynomial 45,[28, 9, 309],⟨areaIndex (2,4,8),true,(453047/1000000)⟩⟩,
    ⟨.polynomial 46,[23, 341, 21],⟨areaIndex (2,5,1),true,(69509/200000)⟩⟩, ⟨.polynomial 79,[342, 16, 309],⟨areaIndex (2,1,7),true,(12049/40000)⟩⟩,
    ⟨.polynomial 47,[17, 34, 308],⟨areaIndex (2,6,8),true,(406163/1000000)⟩⟩, ⟨.polynomial 87,[285, 50, 46],⟨areaIndex (3,4,1),true,(299433/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(299433/500000)⟩, ⟨areaIndex (2,6,8),true,(406163/1000000)⟩, ⟨areaIndex (2,1,7),true,(12049/40000)⟩,
    ⟨areaIndex (2,5,1),true,(69509/200000)⟩, ⟨areaIndex (2,4,8),true,(453047/1000000)⟩, ⟨areaIndex (2,4,6),true,(386921/1000000)⟩,
    ⟨areaIndex (2,4,5),false,(208399/250000)⟩, ⟨areaIndex (2,3,1),true,(336189/1000000)⟩, ⟨areaIndex (0,1,8),true,(455857/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(4829/15625)⟩, ⟨areaIndex (4,5,9),true,(225749/1000000)⟩, ⟨areaIndex (4,6,9),true,(256857/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 91,[286, 49, 45],⟨areaIndex (3,4,6),true,(214037/500000)⟩⟩, ⟨.polynomial 92,[333, 18, 315],⟨areaIndex (3,4,8),true,(1771/6250)⟩⟩,
    ⟨.polynomial 48,[332, 330, 31],⟨areaIndex (3,5,1),true,(337333/1000000)⟩⟩, ⟨.polynomial 81,[333, 328, 23],⟨areaIndex (3,5,6),true,(151401/500000)⟩⟩,
    ⟨.polynomial 49,[332, 22, 20],⟨areaIndex (3,1,8),true,(201643/500000)⟩⟩, ⟨.polynomial 49,[333, 290, 23],⟨areaIndex (1,7,8),false,(396027/1000000)⟩⟩,
    ⟨.polynomial 51,[331, 24, 316],⟨areaIndex (3,6,8),true,(39549/125000)⟩⟩, ⟨.polynomial 82,[17, 321, 320],⟨areaIndex (4,5,8),true,(411749/1000000)⟩⟩,
    ⟨.polynomial 52,[21, 322, 20],⟨areaIndex (4,1,8),true,(136383/250000)⟩⟩, ⟨.polynomial 52,[290, 323, 21],⟨areaIndex (4,1,9),false,(128407/250000)⟩⟩,
    ⟨.polynomial 83,[21, 324, 25],⟨areaIndex (4,6,8),true,(451077/1000000)⟩⟩, ⟨.polynomial 53,[43, 325, 318],⟨areaIndex (4,7,8),true,(317217/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(317217/1000000)⟩, ⟨areaIndex (4,6,8),true,(451077/1000000)⟩, ⟨areaIndex (4,1,9),false,(128407/250000)⟩,
    ⟨areaIndex (4,1,8),true,(136383/250000)⟩, ⟨areaIndex (4,5,8),true,(411749/1000000)⟩, ⟨areaIndex (3,6,8),true,(39549/125000)⟩,
    ⟨areaIndex (1,7,8),false,(396027/1000000)⟩, ⟨areaIndex (3,1,8),true,(201643/500000)⟩, ⟨areaIndex (3,5,6),true,(151401/500000)⟩,
    ⟨areaIndex (3,5,1),true,(337333/1000000)⟩, ⟨areaIndex (3,4,8),true,(1771/6250)⟩, ⟨areaIndex (3,4,6),true,(214037/500000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[313, 18, 307, 291, 290, 289, 288],⟨areaIndex (2,5,9),false,(96809/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[10, 333, 43, 292, 291, 290, 289],⟨areaIndex (5,1,9),true,(40591/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[10, 45, 36, 293, 292, 291, 290],⟨areaIndex (5,6,9),true,(9507/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[8, 295, 294, 293, 292, 291],⟨areaIndex (6,8,9),false,(100193/500000)⟩⟩,
    ⟨.polynomial 60,[21, 361, 44],⟨areaIndex (2,4,1),true,(177887/250000)⟩⟩, ⟨.polynomial 88,[362, 18, 40],⟨areaIndex (2,1,8),true,(70101/100000)⟩⟩,
    ⟨.polynomial 88,[311, 363, 19],⟨areaIndex (1,6,8),false,(214011/500000)⟩⟩, ⟨.polynomial 64,[26, 20, 371, 364, 312],⟨areaIndex (2,3,6),true,(156599/1000000)⟩⟩,
    ⟨.polynomial 9,[369, 2, 24, 22, 319],⟨areaIndex (2,7,8),true,(101813/500000)⟩⟩, ⟨.polynomial 11,[28, 19, 373, 21, 306],⟨areaIndex (2,3,4),true,(243707/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 10, 371, 20, 319],⟨areaIndex (3,4,7),true,(7971/50000)⟩⟩, ⟨.polynomial 85,[1, 337, 27, 355, 309],⟨areaIndex (2,4,9),true,(97511/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(97511/500000)⟩, ⟨areaIndex (3,4,7),true,(7971/50000)⟩, ⟨areaIndex (2,3,4),true,(243707/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(101813/500000)⟩, ⟨areaIndex (2,3,6),true,(156599/1000000)⟩, ⟨areaIndex (1,6,8),false,(214011/500000)⟩,
    ⟨areaIndex (2,1,8),true,(70101/100000)⟩, ⟨areaIndex (2,4,1),true,(177887/250000)⟩, ⟨areaIndex (6,8,9),false,(100193/500000)⟩,
    ⟨areaIndex (5,6,9),true,(9507/40000)⟩, ⟨areaIndex (5,1,9),true,(40591/200000)⟩, ⟨areaIndex (2,5,9),false,(96809/125000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 65,[1, 338, 356, 12, 310],⟨areaIndex (4,7,9),true,(133411/1000000)⟩⟩, ⟨.polynomial 66,[345, 14, 17, 53, 306],⟨areaIndex (4,5,6),true,(11703/62500)⟩⟩,
    ⟨.polynomial 67,[35, 17, 34, 346, 331],⟨areaIndex (5,1,8),true,(4028/15625)⟩⟩, ⟨.polynomial 68,[36, 43, 382, 0, 330],⟨areaIndex (5,1,7),true,(31161/200000)⟩⟩,
    ⟨.polynomial 17,[11, 357, 373, 28, 328],⟨areaIndex (4,1,6),true,(47577/200000)⟩⟩, ⟨.polynomial 22,[387, 25, 386, 9, 304],⟨areaIndex (2,5,6),true,(134279/1000000)⟩⟩,
    ⟨.polynomial 23,[388, 52, 387, 31, 326],⟨areaIndex (0,6,8),true,(41393/250000)⟩⟩, ⟨.polynomial 24,[1, 360, 376, 27, 303],⟨areaIndex (5,1,6),true,(62287/500000)⟩⟩,
    ⟨.polynomial 89,[377, 25, 33, 361, 13],⟨areaIndex (2,3,6),true,(31399/200000)⟩⟩, ⟨.polynomial 89,[378, 26, 34, 362, 305],⟨areaIndex (1,6,8),true,(102969/500000)⟩⟩,
    ⟨.polynomial 25,[30, 23, 27, 8, 321],⟨areaIndex (5,6,8),true,(6837/25000)⟩⟩, ⟨.polynomial 72,[34, 345, 360, 24, 319],⟨areaIndex (4,6,7),true,(181077/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(181077/1000000)⟩, ⟨areaIndex (5,6,8),true,(6837/25000)⟩, ⟨areaIndex (1,6,8),true,(102969/500000)⟩,
    ⟨areaIndex (2,3,6),true,(31399/200000)⟩, ⟨areaIndex (5,1,6),true,(62287/500000)⟩, ⟨areaIndex (0,6,8),true,(41393/250000)⟩,
    ⟨areaIndex (2,5,6),true,(134279/1000000)⟩, ⟨areaIndex (4,1,6),true,(47577/200000)⟩, ⟨areaIndex (5,1,7),true,(31161/200000)⟩,
    ⟨areaIndex (5,1,8),true,(4028/15625)⟩, ⟨areaIndex (4,5,6),true,(11703/62500)⟩, ⟨areaIndex (4,7,9),true,(133411/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 73,[32, 346, 361, 1, 320],⟨areaIndex (5,6,7),true,(14837/125000)⟩⟩, ⟨.polynomial 74,[39, 347, 16, 349, 31],⟨areaIndex (2,6,7),true,(23711/200000)⟩⟩,
    ⟨.polynomial 30,[390, 26, 17, 36, 335],⟨areaIndex (3,7,8),true,(67053/500000)⟩⟩, ⟨.polynomial 90,[37, 51, 34, 353, 320],⟨areaIndex (3,8,9),true,(6257/62500)⟩⟩,
    ⟨.polynomial 94,[32, 6, 29, 13, 321],⟨areaIndex (5,6,8),true,(34273/125000)⟩⟩, ⟨.polynomial 75,[32, 351, 29, 7, 321],⟨areaIndex (1,7,8),true,(23003/125000)⟩⟩,
    ⟨.polynomial 93,[31, 54, 356, 8, 323],⟨areaIndex (6,8,9),true,(104071/1000000)⟩⟩, ⟨.polynomial 36,[19, 55, 385, 357, 33],⟨areaIndex (2,8,9),true,(86891/500000)⟩⟩,
    ⟨.polynomial 36,[20, 56, 386, 358, 258],⟨areaIndex (4,1,9),true,(330349/1000000)⟩⟩, ⟨.polynomial 37,[387, 358, 1, 31, 32],⟨areaIndex (1,8,9),true,(128877/1000000)⟩⟩,
    ⟨.polynomial 76,[378, 3, 262, 360, 316],⟨areaIndex (4,6,9),true,(258669/1000000)⟩⟩, ⟨.polynomial 77,[0, 360, 361, 32, 31],⟨areaIndex (4,5,9),true,(46071/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(46071/200000)⟩, ⟨areaIndex (4,6,9),true,(258669/1000000)⟩, ⟨areaIndex (1,8,9),true,(128877/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(330349/1000000)⟩, ⟨areaIndex (2,8,9),true,(86891/500000)⟩, ⟨areaIndex (6,8,9),true,(104071/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(23003/125000)⟩, ⟨areaIndex (5,6,8),true,(34273/125000)⟩, ⟨areaIndex (3,8,9),true,(6257/62500)⟩,
    ⟨areaIndex (3,7,8),true,(67053/500000)⟩, ⟨areaIndex (2,6,7),true,(23711/200000)⟩, ⟨areaIndex (5,6,7),true,(14837/125000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 41,[405, 404, 16],⟨areaIndex (0,5,1),true,(155287/500000)⟩⟩, ⟨.polynomial 42,[405, 18, 15],⟨areaIndex (0,1,8),true,(46451/100000)⟩⟩,
    ⟨.polynomial 43,[17, 395, 379],⟨areaIndex (2,3,1),true,(68599/200000)⟩⟩, ⟨.polynomial 78,[350, 54, 334],⟨areaIndex (2,4,5),false,(827973/1000000)⟩⟩,
    ⟨.polynomial 44,[401, 14, 16],⟨areaIndex (2,4,6),true,(49079/125000)⟩⟩, ⟨.polynomial 45,[29, 9, 367],⟨areaIndex (2,4,8),true,(115451/250000)⟩⟩,
    ⟨.polynomial 46,[24, 399, 22],⟨areaIndex (2,5,1),true,(351853/1000000)⟩⟩, ⟨.polynomial 79,[400, 17, 367],⟨areaIndex (2,1,7),true,(60911/200000)⟩⟩,
    ⟨.polynomial 47,[18, 35, 366],⟨areaIndex (2,6,8),true,(415181/1000000)⟩⟩, ⟨.polynomial 87,[343, 52, 48],⟨areaIndex (3,4,1),true,(616557/1000000)⟩⟩,
    ⟨.polynomial 91,[344, 51, 47],⟨areaIndex (3,4,6),true,(54401/125000)⟩⟩, ⟨.polynomial 92,[391, 19, 373],⟨areaIndex (3,4,8),true,(8941/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(8941/31250)⟩, ⟨areaIndex (3,4,6),true,(54401/125000)⟩, ⟨areaIndex (3,4,1),true,(616557/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(415181/1000000)⟩, ⟨areaIndex (2,1,7),true,(60911/200000)⟩, ⟨areaIndex (2,5,1),true,(351853/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(115451/250000)⟩, ⟨areaIndex (2,4,6),true,(49079/125000)⟩, ⟨areaIndex (2,4,5),false,(827973/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(68599/200000)⟩, ⟨areaIndex (0,1,8),true,(46451/100000)⟩, ⟨areaIndex (0,5,1),true,(155287/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 48,[390, 388, 32],⟨areaIndex (3,5,1),true,(68361/200000)⟩⟩, ⟨.polynomial 81,[391, 386, 24],⟨areaIndex (3,5,6),true,(38087/125000)⟩⟩,
    ⟨.polynomial 49,[390, 23, 20],⟨areaIndex (3,1,8),true,(41113/100000)⟩⟩, ⟨.polynomial 95,[276, 333, 17],⟨areaIndex (3,1,8),false,(12359/20000)⟩⟩,
    ⟨.polynomial 51,[389, 25, 374],⟨areaIndex (3,6,8),true,(160053/500000)⟩⟩, ⟨.polynomial 82,[17, 379, 378],⟨areaIndex (4,5,8),true,(83271/200000)⟩⟩,
    ⟨.polynomial 52,[21, 380, 20],⟨areaIndex (4,1,8),true,(276113/500000)⟩⟩, ⟨.polynomial 52,[348, 381, 21],⟨areaIndex (4,1,9),false,(255747/500000)⟩⟩,
    ⟨.polynomial 83,[21, 382, 25],⟨areaIndex (4,6,8),true,(22787/50000)⟩⟩, ⟨.polynomial 53,[44, 383, 376],⟨areaIndex (4,7,8),true,(319411/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[371, 18, 365, 349, 348, 347, 346],⟨areaIndex (2,5,9),false,(772939/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[359, 7, 350, 349, 348, 347],⟨areaIndex (3,1,9),false,(300083/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(300083/500000)⟩, ⟨areaIndex (2,5,9),false,(772939/1000000)⟩, ⟨areaIndex (4,7,8),true,(319411/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(22787/50000)⟩, ⟨areaIndex (4,1,9),false,(255747/500000)⟩, ⟨areaIndex (4,1,8),true,(276113/500000)⟩,
    ⟨areaIndex (4,5,8),true,(83271/200000)⟩, ⟨areaIndex (3,6,8),true,(160053/500000)⟩, ⟨areaIndex (3,1,8),false,(12359/20000)⟩,
    ⟨areaIndex (3,1,8),true,(41113/100000)⟩, ⟨areaIndex (3,5,6),true,(38087/125000)⟩, ⟨areaIndex (3,5,1),true,(68361/200000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[11, 392, 45, 351, 350, 349, 348],⟨areaIndex (5,1,9),true,(205799/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[11, 47, 32, 352, 351, 350, 349],⟨areaIndex (5,6,9),true,(242989/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,8, true⟩,[9, 354, 353, 352, 351, 350],⟨areaIndex (6,8,9),false,(199373/1000000)⟩⟩, ⟨.polynomial 60,[22, 420, 46],⟨areaIndex (2,4,1),true,(723517/1000000)⟩⟩,
    ⟨.polynomial 88,[421, 19, 42],⟨areaIndex (2,1,8),true,(714119/1000000)⟩⟩, ⟨.polynomial 88,[370, 422, 20],⟨areaIndex (1,6,8),false,(104751/250000)⟩⟩,
    ⟨.polynomial 96,[14, 406, 39],⟨areaIndex (1,7,8),false,(97711/250000)⟩⟩, ⟨.polynomial 64,[28, 22, 431, 424, 372],⟨areaIndex (2,3,6),true,(40729/250000)⟩⟩,
    ⟨.polynomial 9,[429, 3, 26, 24, 379],⟨areaIndex (2,7,8),true,(104537/500000)⟩⟩, ⟨.polynomial 11,[30, 21, 433, 23, 17],⟨areaIndex (2,3,4),true,(251597/1000000)⟩⟩,
    ⟨.polynomial 13,[0, 12, 431, 22, 379],⟨areaIndex (3,4,7),true,(164511/1000000)⟩⟩, ⟨.polynomial 85,[1, 397, 29, 415, 369],⟨areaIndex (2,4,9),true,(199681/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(199681/1000000)⟩, ⟨areaIndex (3,4,7),true,(164511/1000000)⟩, ⟨areaIndex (2,3,4),true,(251597/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(104537/500000)⟩, ⟨areaIndex (2,3,6),true,(40729/250000)⟩, ⟨areaIndex (1,7,8),false,(97711/250000)⟩,
    ⟨areaIndex (1,6,8),false,(104751/250000)⟩, ⟨areaIndex (2,1,8),true,(714119/1000000)⟩, ⟨areaIndex (2,4,1),true,(723517/1000000)⟩,
    ⟨areaIndex (6,8,9),false,(199373/1000000)⟩, ⟨areaIndex (5,6,9),true,(242989/1000000)⟩, ⟨areaIndex (5,1,9),true,(205799/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 65,[1, 398, 416, 14, 370],⟨areaIndex (4,7,9),true,(2709/20000)⟩⟩, ⟨.polynomial 66,[405, 16, 19, 56, 366],⟨areaIndex (4,5,6),true,(192847/1000000)⟩⟩,
    ⟨.polynomial 67,[37, 19, 36, 406, 391],⟨areaIndex (5,1,8),true,(262327/1000000)⟩⟩, ⟨.polynomial 68,[38, 45, 442, 0, 390],⟨areaIndex (5,1,7),true,(159251/1000000)⟩⟩,
    ⟨.polynomial 17,[12, 417, 433, 30, 388],⟨areaIndex (4,1,6),true,(243269/1000000)⟩⟩, ⟨.polynomial 97,[34, 418, 434, 28, 389],⟨areaIndex (5,1,6),true,(62961/500000)⟩⟩,
    ⟨.polynomial 20,[35, 23, 13, 410, 389],⟨areaIndex (5,1,8),true,(131627/500000)⟩⟩, ⟨.polynomial 22,[449, 29, 448, 11, 366],⟨areaIndex (2,5,6),true,(136679/1000000)⟩⟩,
    ⟨.polynomial 23,[450, 51, 449, 35, 388],⟨areaIndex (0,6,8),true,(169603/1000000)⟩⟩, ⟨.polynomial 89,[438, 28, 36, 422, 15],⟨areaIndex (2,3,6),true,(102/625)⟩⟩,
    ⟨.polynomial 89,[439, 29, 37, 423, 366],⟨areaIndex (1,6,8),true,(104783/500000)⟩⟩, ⟨.polynomial 25,[33, 26, 30, 9, 382],⟨areaIndex (5,6,8),true,(280131/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(280131/1000000)⟩, ⟨areaIndex (1,6,8),true,(104783/500000)⟩, ⟨areaIndex (2,3,6),true,(102/625)⟩,
    ⟨areaIndex (0,6,8),true,(169603/1000000)⟩, ⟨areaIndex (2,5,6),true,(136679/1000000)⟩, ⟨areaIndex (5,1,8),true,(131627/500000)⟩,
    ⟨areaIndex (5,1,6),true,(62961/500000)⟩, ⟨areaIndex (4,1,6),true,(243269/1000000)⟩, ⟨areaIndex (5,1,7),true,(159251/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(262327/1000000)⟩, ⟨areaIndex (4,5,6),true,(192847/1000000)⟩, ⟨areaIndex (4,7,9),true,(2709/20000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 72,[37, 406, 421, 27, 380],⟨areaIndex (4,6,7),true,(183507/1000000)⟩⟩, ⟨.polynomial 73,[35, 407, 422, 1, 381],⟨areaIndex (5,6,7),true,(15057/125000)⟩⟩,
    ⟨.polynomial 74,[42, 408, 17, 410, 19],⟨areaIndex (2,6,7),true,(15277/125000)⟩⟩, ⟨.polynomial 30,[451, 29, 18, 39, 396],⟨areaIndex (3,7,8),true,(137679/1000000)⟩⟩,
    ⟨.polynomial 98,[40, 4, 35, 34, 380],⟨areaIndex (3,5,8),true,(67681/200000)⟩⟩, ⟨.polynomial 90,[41, 55, 38, 415, 382],⟨areaIndex (3,8,9),true,(20483/200000)⟩⟩,
    ⟨.polynomial 75,[35, 412, 32, 7, 382],⟨areaIndex (1,7,8),true,(37513/200000)⟩⟩, ⟨.polynomial 93,[34, 57, 417, 8, 384],⟨areaIndex (6,8,9),true,(106663/1000000)⟩⟩,
    ⟨.polynomial 36,[20, 58, 446, 418, 36],⟨areaIndex (2,8,9),true,(35299/200000)⟩⟩, ⟨.polynomial 36,[21, 59, 447, 419, 319],⟨areaIndex (4,1,9),true,(334111/1000000)⟩⟩,
    ⟨.polynomial 37,[448, 419, 1, 33, 35],⟨areaIndex (1,8,9),true,(65247/500000)⟩⟩, ⟨.polynomial 76,[439, 3, 323, 421, 377],⟨areaIndex (4,6,9),true,(130159/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(130159/500000)⟩, ⟨areaIndex (1,8,9),true,(65247/500000)⟩, ⟨areaIndex (4,1,9),true,(334111/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(35299/200000)⟩, ⟨areaIndex (6,8,9),true,(106663/1000000)⟩, ⟨areaIndex (1,7,8),true,(37513/200000)⟩,
    ⟨areaIndex (3,8,9),true,(20483/200000)⟩, ⟨areaIndex (3,5,8),true,(67681/200000)⟩, ⟨areaIndex (3,7,8),true,(137679/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(15277/125000)⟩, ⟨areaIndex (5,6,7),true,(15057/125000)⟩, ⟨areaIndex (4,6,7),true,(183507/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 77,[0, 421, 422, 34, 33],⟨areaIndex (4,5,9),true,(234773/1000000)⟩⟩, ⟨.polynomial 41,[466, 465, 19],⟨areaIndex (0,5,1),true,(155961/500000)⟩⟩,
    ⟨.polynomial 42,[466, 17, 15],⟨areaIndex (0,1,8),true,(472169/1000000)⟩⟩, ⟨.polynomial 43,[17, 456, 440],⟨areaIndex (2,3,1),true,(873/2500)⟩⟩,
    ⟨.polynomial 78,[411, 57, 395],⟨areaIndex (2,4,5),false,(164733/200000)⟩⟩, ⟨.polynomial 44,[462, 14, 16],⟨areaIndex (2,4,6),true,(398723/1000000)⟩⟩,
    ⟨.polynomial 45,[30, 9, 428],⟨areaIndex (2,4,8),true,(58647/125000)⟩⟩, ⟨.polynomial 46,[23, 460, 25],⟨areaIndex (2,5,1),true,(355601/1000000)⟩⟩,
    ⟨.polynomial 79,[461, 17, 428],⟨areaIndex (2,1,7),true,(38527/125000)⟩⟩, ⟨.polynomial 47,[18, 36, 427],⟨areaIndex (2,6,8),true,(42429/100000)⟩⟩,
    ⟨.polynomial 87,[404, 55, 51],⟨areaIndex (3,4,1),true,(126219/200000)⟩⟩, ⟨.polynomial 91,[405, 54, 50],⟨areaIndex (3,4,6),true,(88717/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(88717/200000)⟩, ⟨areaIndex (3,4,1),true,(126219/200000)⟩, ⟨areaIndex (2,6,8),true,(42429/100000)⟩,
    ⟨areaIndex (2,1,7),true,(38527/125000)⟩, ⟨areaIndex (2,5,1),true,(355601/1000000)⟩, ⟨areaIndex (2,4,8),true,(58647/125000)⟩,
    ⟨areaIndex (2,4,6),true,(398723/1000000)⟩, ⟨areaIndex (2,4,5),false,(164733/200000)⟩, ⟨areaIndex (2,3,1),true,(873/2500)⟩,
    ⟨areaIndex (0,1,8),true,(472169/1000000)⟩, ⟨areaIndex (0,5,1),true,(155961/500000)⟩, ⟨areaIndex (4,5,9),true,(234773/1000000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 92,[452, 18, 434],⟨areaIndex (3,4,8),true,(57683/200000)⟩⟩, ⟨.polynomial 48,[451, 449, 33],⟨areaIndex (3,5,1),true,(345251/1000000)⟩⟩,
    ⟨.polynomial 81,[452, 447, 24],⟨areaIndex (3,5,6),true,(38307/125000)⟩⟩, ⟨.polynomial 99,[22, 393, 436],⟨areaIndex (3,5,9),true,(35643/125000)⟩⟩,
    ⟨.polynomial 49,[452, 24, 21],⟨areaIndex (3,1,8),true,(104561/250000)⟩⟩, ⟨.polynomial 95,[53, 395, 18],⟨areaIndex (3,1,8),false,(615933/1000000)⟩⟩,
    ⟨.polynomial 95,[1, 396, 19],⟨areaIndex (3,1,9),true,(402477/1000000)⟩⟩, ⟨.polynomial 51,[452, 27, 437],⟨areaIndex (3,6,8),true,(323679/1000000)⟩⟩,
    ⟨.polynomial 82,[19, 442, 441],⟨areaIndex (4,5,8),true,(420773/1000000)⟩⟩, ⟨.polynomial 52,[23, 443, 22],⟨areaIndex (4,1,8),true,(111521/200000)⟩⟩,
    ⟨.polynomial 52,[411, 444, 23],⟨areaIndex (4,1,9),false,(509877/1000000)⟩⟩, ⟨.polynomial 83,[23, 445, 27],⟨areaIndex (4,6,8),true,(459981/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(459981/1000000)⟩, ⟨areaIndex (4,1,9),false,(509877/1000000)⟩, ⟨areaIndex (4,1,8),true,(111521/200000)⟩,
    ⟨areaIndex (4,5,8),true,(420773/1000000)⟩, ⟨areaIndex (3,6,8),true,(323679/1000000)⟩, ⟨areaIndex (3,1,9),true,(402477/1000000)⟩,
    ⟨areaIndex (3,1,8),false,(615933/1000000)⟩, ⟨areaIndex (3,1,8),true,(104561/250000)⟩, ⟨areaIndex (3,5,9),true,(35643/125000)⟩,
    ⟨areaIndex (3,5,6),true,(38307/125000)⟩, ⟨areaIndex (3,5,1),true,(345251/1000000)⟩, ⟨areaIndex (3,4,8),true,(57683/200000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 53,[47, 446, 439],⟨areaIndex (4,7,8),true,(6429/20000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[434, 20, 428, 412, 411, 410, 409],⟨areaIndex (2,5,9),false,(192941/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[422, 8, 413, 412, 411, 410],⟨areaIndex (3,1,9),false,(9369/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[13, 455, 44, 414, 413, 412, 411],⟨areaIndex (5,1,9),true,(52057/250000)⟩⟩,
    ⟨.polynomial 60,[22, 481, 47],⟨areaIndex (2,4,1),true,(45937/62500)⟩⟩, ⟨.polynomial 88,[482, 19, 42],⟨areaIndex (2,1,8),true,(90857/125000)⟩⟩,
    ⟨.polynomial 88,[431, 483, 20],⟨areaIndex (1,6,8),false,(81979/200000)⟩⟩, ⟨.polynomial 96,[13, 467, 39],⟨areaIndex (1,7,8),false,(192627/500000)⟩⟩,
    ⟨.polynomial 64,[28, 22, 492, 485, 433],⟨areaIndex (2,3,6),true,(84563/500000)⟩⟩, ⟨.polynomial 9,[490, 3, 26, 24, 440],⟨areaIndex (2,7,8),true,(214271/1000000)⟩⟩,
    ⟨.polynomial 11,[30, 21, 494, 23, 16],⟨areaIndex (2,3,4),true,(64701/250000)⟩⟩, ⟨.polynomial 13,[0, 10, 492, 22, 440],⟨areaIndex (3,4,7),true,(21149/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21149/125000)⟩, ⟨areaIndex (2,3,4),true,(64701/250000)⟩, ⟨areaIndex (2,7,8),true,(214271/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(84563/500000)⟩, ⟨areaIndex (1,7,8),false,(192627/500000)⟩, ⟨areaIndex (1,6,8),false,(81979/200000)⟩,
    ⟨areaIndex (2,1,8),true,(90857/125000)⟩, ⟨areaIndex (2,4,1),true,(45937/62500)⟩, ⟨areaIndex (5,1,9),true,(52057/250000)⟩,
    ⟨areaIndex (3,1,9),false,(9369/15625)⟩, ⟨areaIndex (2,5,9),false,(192941/250000)⟩, ⟨areaIndex (4,7,8),true,(6429/20000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 85,[1, 458, 29, 476, 430],⟨areaIndex (2,4,9),true,(101881/500000)⟩⟩, ⟨.polynomial 65,[1, 459, 477, 12, 431],⟨areaIndex (4,7,9),true,(137331/1000000)⟩⟩,
    ⟨.polynomial 66,[466, 14, 17, 57, 427],⟨areaIndex (4,5,6),true,(197907/1000000)⟩⟩, ⟨.polynomial 67,[37, 17, 36, 467, 452],⟨areaIndex (5,1,8),true,(266157/1000000)⟩⟩,
    ⟨.polynomial 68,[38, 45, 503, 0, 451],⟨areaIndex (5,1,7),true,(16221/100000)⟩⟩, ⟨.polynomial 17,[12, 478, 494, 30, 449],⟨areaIndex (4,1,6),true,(247991/1000000)⟩⟩,
    ⟨.polynomial 97,[34, 479, 495, 28, 450],⟨areaIndex (5,1,6),true,(31807/250000)⟩⟩, ⟨.polynomial 20,[35, 21, 13, 471, 450],⟨areaIndex (5,1,8),true,(268471/1000000)⟩⟩,
    ⟨.polynomial 22,[510, 29, 509, 11, 427],⟨areaIndex (2,5,6),true,(2172/15625)⟩⟩, ⟨.polynomial 89,[498, 25, 35, 482, 14],⟨areaIndex (2,3,6),true,(21213/125000)⟩⟩,
    ⟨.polynomial 89,[499, 26, 36, 483, 426],⟨areaIndex (1,6,8),true,(213181/1000000)⟩⟩, ⟨.polynomial 25,[32, 23, 27, 8, 442],⟨areaIndex (5,6,8),true,(71579/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(71579/250000)⟩, ⟨areaIndex (1,6,8),true,(213181/1000000)⟩, ⟨areaIndex (2,3,6),true,(21213/125000)⟩,
    ⟨areaIndex (2,5,6),true,(2172/15625)⟩, ⟨areaIndex (5,1,8),true,(268471/1000000)⟩, ⟨areaIndex (5,1,6),true,(31807/250000)⟩,
    ⟨areaIndex (4,1,6),true,(247991/1000000)⟩, ⟨areaIndex (5,1,7),true,(16221/100000)⟩, ⟨areaIndex (5,1,8),true,(266157/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(197907/1000000)⟩, ⟨areaIndex (4,7,9),true,(137331/1000000)⟩, ⟨areaIndex (2,4,9),true,(101881/500000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 72,[36, 466, 481, 24, 440],⟨areaIndex (4,6,7),true,(93053/500000)⟩⟩, ⟨.polynomial 73,[34, 467, 482, 1, 441],⟨areaIndex (5,6,7),true,(30523/250000)⟩⟩,
    ⟨.polynomial 74,[41, 468, 16, 470, 18],⟨areaIndex (2,6,7),true,(126127/1000000)⟩⟩, ⟨.polynomial 30,[511, 26, 17, 38, 456],⟨areaIndex (3,7,8),true,(17627/125000)⟩⟩,
    ⟨.polynomial 98,[39, 4, 32, 31, 440],⟨areaIndex (3,5,8),true,(173441/500000)⟩⟩, ⟨.polynomial 90,[40, 54, 36, 475, 442],⟨areaIndex (3,8,9),true,(52179/500000)⟩⟩,
    ⟨.polynomial 75,[32, 472, 29, 7, 442],⟨areaIndex (1,7,8),true,(190879/1000000)⟩⟩, ⟨.polynomial 93,[31, 56, 477, 8, 444],⟨areaIndex (6,8,9),true,(108881/1000000)⟩⟩,
    ⟨.polynomial 36,[19, 57, 506, 478, 33],⟨areaIndex (2,8,9),true,(44683/250000)⟩⟩, ⟨.polynomial 37,[507, 478, 0, 29, 31],⟨areaIndex (1,8,9),true,(32963/250000)⟩⟩,
    ⟨.polynomial 100,[498, 479, 42, 480, 436],⟨areaIndex (4,5,9),true,(120221/500000)⟩⟩, ⟨.polynomial 101,[499, 1, 40, 481, 437],⟨areaIndex (4,1,9),true,(42469/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(42469/125000)⟩, ⟨areaIndex (4,5,9),true,(120221/500000)⟩, ⟨areaIndex (1,8,9),true,(32963/250000)⟩,
    ⟨areaIndex (2,8,9),true,(44683/250000)⟩, ⟨areaIndex (6,8,9),true,(108881/1000000)⟩, ⟨areaIndex (1,7,8),true,(190879/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(52179/500000)⟩, ⟨areaIndex (3,5,8),true,(173441/500000)⟩, ⟨areaIndex (3,7,8),true,(17627/125000)⟩,
    ⟨areaIndex (2,6,7),true,(126127/1000000)⟩, ⟨areaIndex (5,6,7),true,(30523/250000)⟩, ⟨areaIndex (4,6,7),true,(93053/500000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 76,[500, 4, 384, 482, 438],⟨areaIndex (4,6,9),true,(8179/31250)⟩⟩, ⟨.polynomial 43,[15, 514, 498],⟨areaIndex (2,3,1),true,(44463/125000)⟩⟩,
    ⟨.polynomial 78,[469, 54, 453],⟨areaIndex (2,4,5),false,(819917/1000000)⟩⟩, ⟨.polynomial 44,[520, 12, 14],⟨areaIndex (2,4,6),true,(405233/1000000)⟩⟩,
    ⟨.polynomial 45,[27, 7, 486],⟨areaIndex (2,4,8),true,(237747/500000)⟩⟩, ⟨.polynomial 46,[20, 518, 22],⟨areaIndex (2,5,1),true,(89809/250000)⟩⟩,
    ⟨.polynomial 79,[519, 15, 486],⟨areaIndex (2,1,7),true,(312127/1000000)⟩⟩, ⟨.polynomial 47,[16, 33, 485],⟨areaIndex (2,6,8),true,(216699/500000)⟩⟩,
    ⟨.polynomial 87,[462, 51, 46],⟨areaIndex (3,4,1),true,(160897/250000)⟩⟩, ⟨.polynomial 91,[463, 49, 45],⟨areaIndex (3,4,6),true,(451399/1000000)⟩⟩,
    ⟨.polynomial 92,[510, 16, 492],⟨areaIndex (3,4,8),true,(145179/500000)⟩⟩, ⟨.polynomial 48,[509, 507, 30],⟨areaIndex (3,5,1),true,(34821/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(34821/100000)⟩, ⟨areaIndex (3,4,8),true,(145179/500000)⟩, ⟨areaIndex (3,4,6),true,(451399/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(160897/250000)⟩, ⟨areaIndex (2,6,8),true,(216699/500000)⟩, ⟨areaIndex (2,1,7),true,(312127/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(89809/250000)⟩, ⟨areaIndex (2,4,8),true,(237747/500000)⟩, ⟨areaIndex (2,4,6),true,(405233/1000000)⟩,
    ⟨areaIndex (2,4,5),false,(819917/1000000)⟩, ⟨areaIndex (2,3,1),true,(44463/125000)⟩, ⟨areaIndex (4,6,9),true,(8179/31250)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 81,[510, 505, 22],⟨areaIndex (3,5,6),true,(77023/250000)⟩⟩, ⟨.polynomial 99,[20, 451, 494],⟨areaIndex (3,5,9),true,(293621/1000000)⟩⟩,
    ⟨.polynomial 49,[510, 22, 19],⟨areaIndex (3,1,8),true,(84979/200000)⟩⟩, ⟨.polynomial 95,[48, 453, 17],⟨areaIndex (3,1,8),false,(24561/40000)⟩⟩,
    ⟨.polynomial 95,[1, 454, 18],⟨areaIndex (3,1,9),true,(205243/500000)⟩⟩, ⟨.polynomial 51,[510, 25, 495],⟨areaIndex (3,6,8),true,(40877/125000)⟩⟩,
    ⟨.polynomial 82,[19, 500, 499],⟨areaIndex (4,5,8),true,(213221/500000)⟩⟩, ⟨.polynomial 52,[19, 501, 21],⟨areaIndex (4,1,8),true,(141151/250000)⟩⟩,
    ⟨.polynomial 52,[469, 502, 22],⟨areaIndex (4,1,9),false,(508519/1000000)⟩⟩, ⟨.polynomial 83,[20, 503, 25],⟨areaIndex (4,6,8),true,(463609/1000000)⟩⟩,
    ⟨.polynomial 53,[44, 504, 497],⟨areaIndex (4,7,8),true,(323331/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[492, 20, 486, 470, 469, 468, 467],⟨areaIndex (2,5,9),false,(770741/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(770741/1000000)⟩, ⟨areaIndex (4,7,8),true,(323331/1000000)⟩, ⟨areaIndex (4,6,8),true,(463609/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(508519/1000000)⟩, ⟨areaIndex (4,1,8),true,(141151/250000)⟩, ⟨areaIndex (4,5,8),true,(213221/500000)⟩,
    ⟨areaIndex (3,6,8),true,(40877/125000)⟩, ⟨areaIndex (3,1,9),true,(205243/500000)⟩, ⟨areaIndex (3,1,8),false,(24561/40000)⟩,
    ⟨areaIndex (3,1,8),true,(84979/200000)⟩, ⟨areaIndex (3,5,9),true,(293621/1000000)⟩, ⟨areaIndex (3,5,6),true,(77023/250000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[480, 8, 471, 470, 469, 468],⟨areaIndex (3,1,9),false,(119819/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[13, 513, 41, 472, 471, 470, 469],⟨areaIndex (5,1,9),true,(105229/500000)⟩⟩,
    ⟨.polynomial 60,[22, 539, 44],⟨areaIndex (2,4,1),true,(46639/62500)⟩⟩, ⟨.polynomial 88,[540, 19, 40],⟨areaIndex (2,1,8),true,(739579/1000000)⟩⟩,
    ⟨.polynomial 88,[489, 541, 20],⟨areaIndex (1,6,8),false,(400787/1000000)⟩⟩, ⟨.polynomial 96,[13, 525, 37],⟨areaIndex (1,7,8),false,(380009/1000000)⟩⟩,
    ⟨.polynomial 64,[28, 22, 550, 543, 491],⟨areaIndex (2,3,6),true,(43899/250000)⟩⟩, ⟨.polynomial 9,[548, 3, 26, 24, 498],⟨areaIndex (2,7,8),true,(21931/100000)⟩⟩,
    ⟨.polynomial 11,[30, 21, 552, 23, 16],⟨areaIndex (2,3,4),true,(265681/1000000)⟩⟩, ⟨.polynomial 13,[0, 10, 550, 22, 498],⟨areaIndex (3,4,7),true,(173639/1000000)⟩⟩,
    ⟨.polynomial 85,[1, 516, 29, 534, 488],⟨areaIndex (2,4,9),true,(41491/200000)⟩⟩, ⟨.polynomial 65,[1, 517, 535, 12, 489],⟨areaIndex (4,7,9),true,(69551/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(69551/500000)⟩, ⟨areaIndex (2,4,9),true,(41491/200000)⟩, ⟨areaIndex (3,4,7),true,(173639/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(265681/1000000)⟩, ⟨areaIndex (2,7,8),true,(21931/100000)⟩, ⟨areaIndex (2,3,6),true,(43899/250000)⟩,
    ⟨areaIndex (1,7,8),false,(380009/1000000)⟩, ⟨areaIndex (1,6,8),false,(400787/1000000)⟩, ⟨areaIndex (2,1,8),true,(739579/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(46639/62500)⟩, ⟨areaIndex (5,1,9),true,(105229/500000)⟩, ⟨areaIndex (3,1,9),false,(119819/200000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 66,[524, 14, 17, 54, 485],⟨areaIndex (4,5,6),true,(202993/1000000)⟩⟩, ⟨.polynomial 17,[10, 534, 550, 28, 505],⟨areaIndex (4,1,6),true,(126149/500000)⟩⟩,
    ⟨.polynomial 97,[32, 535, 551, 26, 506],⟨areaIndex (5,1,6),true,(5137/40000)⟩⟩, ⟨.polynomial 20,[33, 19, 11, 527, 506],⟨areaIndex (5,1,8),true,(274251/1000000)⟩⟩,
    ⟨.polynomial 102,[34, 45, 33, 0, 501],⟨areaIndex (5,1,7),true,(166279/1000000)⟩⟩, ⟨.polynomial 22,[567, 28, 566, 10, 484],⟨areaIndex (2,5,6),true,(70689/500000)⟩⟩,
    ⟨.polynomial 89,[555, 24, 34, 539, 13],⟨areaIndex (2,3,6),true,(176449/1000000)⟩⟩, ⟨.polynomial 89,[556, 25, 35, 540, 483],⟨areaIndex (1,6,8),true,(27091/125000)⟩⟩,
    ⟨.polynomial 25,[31, 22, 26, 7, 499],⟨areaIndex (5,6,8),true,(292173/1000000)⟩⟩, ⟨.polynomial 72,[35, 523, 538, 23, 497],⟨areaIndex (4,6,7),true,(188463/1000000)⟩⟩,
    ⟨.polynomial 73,[33, 524, 539, 1, 498],⟨areaIndex (5,6,7),true,(24727/200000)⟩⟩, ⟨.polynomial 74,[40, 525, 15, 527, 17],⟨areaIndex (2,6,7),true,(130059/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(130059/1000000)⟩, ⟨areaIndex (5,6,7),true,(24727/200000)⟩, ⟨areaIndex (4,6,7),true,(188463/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(292173/1000000)⟩, ⟨areaIndex (1,6,8),true,(27091/125000)⟩, ⟨areaIndex (2,3,6),true,(176449/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(70689/500000)⟩, ⟨areaIndex (5,1,7),true,(166279/1000000)⟩, ⟨areaIndex (5,1,8),true,(274251/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(5137/40000)⟩, ⟨areaIndex (4,1,6),true,(126149/500000)⟩, ⟨areaIndex (4,5,6),true,(202993/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 30,[568, 25, 16, 37, 513],⟨areaIndex (3,7,8),true,(5767/40000)⟩⟩, ⟨.polynomial 103,[38, 9, 34, 30, 498],⟨areaIndex (3,5,8),true,(355651/1000000)⟩⟩,
    ⟨.polynomial 90,[39, 52, 35, 532, 499],⟨areaIndex (3,8,9),true,(26521/250000)⟩⟩, ⟨.polynomial 94,[32, 7, 29, 11, 500],⟨areaIndex (5,6,8),true,(149697/500000)⟩⟩,
    ⟨.polynomial 75,[32, 530, 29, 8, 500],⟨areaIndex (1,7,8),true,(38873/200000)⟩⟩, ⟨.polynomial 93,[31, 55, 535, 9, 502],⟨areaIndex (6,8,9),true,(22167/200000)⟩⟩,
    ⟨.polynomial 36,[19, 56, 564, 536, 33],⟨areaIndex (2,8,9),true,(180711/1000000)⟩⟩, ⟨.polynomial 37,[565, 536, 0, 29, 31],⟨areaIndex (1,8,9),true,(26617/200000)⟩⟩,
    ⟨.polynomial 100,[556, 537, 42, 538, 494],⟨areaIndex (4,5,9),true,(30729/125000)⟩⟩, ⟨.polynomial 101,[557, 1, 40, 539, 495],⟨areaIndex (4,1,9),true,(345629/1000000)⟩⟩,
    ⟨.polynomial 76,[558, 4, 442, 540, 496],⟨areaIndex (4,6,9),true,(26297/100000)⟩⟩, ⟨.polynomial 43,[16, 572, 556],⟨areaIndex (2,3,1),true,(362449/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(362449/1000000)⟩, ⟨areaIndex (4,6,9),true,(26297/100000)⟩, ⟨areaIndex (4,1,9),true,(345629/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(30729/125000)⟩, ⟨areaIndex (1,8,9),true,(26617/200000)⟩, ⟨areaIndex (2,8,9),true,(180711/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(22167/200000)⟩, ⟨areaIndex (1,7,8),true,(38873/200000)⟩, ⟨areaIndex (5,6,8),true,(149697/500000)⟩,
    ⟨areaIndex (3,8,9),true,(26521/250000)⟩, ⟨areaIndex (3,5,8),true,(355651/1000000)⟩, ⟨areaIndex (3,7,8),true,(5767/40000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 44,[577, 12, 14],⟨areaIndex (2,4,6),true,(205761/500000)⟩⟩, ⟨.polynomial 45,[26, 6, 543],⟨areaIndex (2,4,8),true,(240583/500000)⟩⟩,
    ⟨.polynomial 46,[20, 575, 23],⟨areaIndex (2,5,1),true,(362803/1000000)⟩⟩, ⟨.polynomial 79,[576, 15, 543],⟨areaIndex (2,1,7),true,(316059/1000000)⟩⟩,
    ⟨.polynomial 47,[16, 32, 542],⟨areaIndex (2,6,8),true,(442369/1000000)⟩⟩, ⟨.polynomial 87,[519, 50, 45],⟨areaIndex (3,4,1),true,(328619/500000)⟩⟩,
    ⟨.polynomial 91,[520, 48, 44],⟨areaIndex (3,4,6),true,(114591/250000)⟩⟩, ⟨.polynomial 92,[567, 16, 549],⟨areaIndex (3,4,8),true,(73021/250000)⟩⟩,
    ⟨.polynomial 48,[566, 564, 27],⟨areaIndex (3,5,1),true,(352279/1000000)⟩⟩, ⟨.polynomial 81,[567, 562, 22],⟨areaIndex (3,5,6),true,(61927/200000)⟩⟩,
    ⟨.polynomial 99,[20, 508, 551],⟨areaIndex (3,5,9),true,(30239/100000)⟩⟩, ⟨.polynomial 49,[567, 22, 18],⟨areaIndex (3,1,8),true,(21577/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(21577/50000)⟩, ⟨areaIndex (3,5,9),true,(30239/100000)⟩, ⟨areaIndex (3,5,6),true,(61927/200000)⟩,
    ⟨areaIndex (3,5,1),true,(352279/1000000)⟩, ⟨areaIndex (3,4,8),true,(73021/250000)⟩, ⟨areaIndex (3,4,6),true,(114591/250000)⟩,
    ⟨areaIndex (3,4,1),true,(328619/500000)⟩, ⟨areaIndex (2,6,8),true,(442369/1000000)⟩, ⟨areaIndex (2,1,7),true,(316059/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(362803/1000000)⟩, ⟨areaIndex (2,4,8),true,(240583/500000)⟩, ⟨areaIndex (2,4,6),true,(205761/500000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 95,[47, 510, 16],⟨areaIndex (3,1,8),false,(612271/1000000)⟩⟩, ⟨.polynomial 95,[1, 511, 17],⟨areaIndex (3,1,9),true,(104591/250000)⟩⟩,
    ⟨.polynomial 51,[567, 25, 552],⟨areaIndex (3,6,8),true,(13207/40000)⟩⟩, ⟨.polynomial 82,[18, 557, 556],⟨areaIndex (4,5,8),true,(53979/125000)⟩⟩,
    ⟨.polynomial 52,[18, 558, 20],⟨areaIndex (4,1,8),true,(285857/500000)⟩⟩, ⟨.polynomial 52,[526, 559, 21],⟨areaIndex (4,1,9),false,(253643/500000)⟩⟩,
    ⟨.polynomial 83,[19, 560, 24],⟨areaIndex (4,6,8),true,(93361/200000)⟩⟩, ⟨.polynomial 53,[43, 561, 554],⟨areaIndex (4,7,8),true,(162551/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[536, 7, 527, 526, 525, 524],⟨areaIndex (3,1,9),false,(598617/1000000)⟩⟩, ⟨.polynomial 60,[20, 594, 43],⟨areaIndex (2,4,1),true,(37841/50000)⟩⟩,
    ⟨.polynomial 88,[595, 17, 38],⟨areaIndex (2,1,8),true,(752097/1000000)⟩⟩, ⟨.polynomial 88,[544, 596, 18],⟨areaIndex (1,6,8),false,(48977/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(48977/125000)⟩, ⟨areaIndex (2,1,8),true,(752097/1000000)⟩, ⟨areaIndex (2,4,1),true,(37841/50000)⟩,
    ⟨areaIndex (3,1,9),false,(598617/1000000)⟩, ⟨areaIndex (4,7,8),true,(162551/500000)⟩, ⟨areaIndex (4,6,8),true,(93361/200000)⟩,
    ⟨areaIndex (4,1,9),false,(253643/500000)⟩, ⟨areaIndex (4,1,8),true,(285857/500000)⟩, ⟨areaIndex (4,5,8),true,(53979/125000)⟩,
    ⟨areaIndex (3,6,8),true,(13207/40000)⟩, ⟨areaIndex (3,1,9),true,(104591/250000)⟩, ⟨areaIndex (3,1,8),false,(612271/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 96,[11, 580, 35],⟨areaIndex (1,7,8),false,(46887/125000)⟩⟩, ⟨.polynomial 64,[25, 20, 605, 598, 546],⟨areaIndex (2,3,6),true,(11391/62500)⟩⟩,
    ⟨.polynomial 9,[603, 3, 24, 22, 553],⟨areaIndex (2,7,8),true,(224183/1000000)⟩⟩, ⟨.polynomial 11,[27, 19, 607, 21, 14],⟨areaIndex (2,3,4),true,(8523/31250)⟩⟩,
    ⟨.polynomial 13,[0, 8, 605, 20, 553],⟨areaIndex (3,4,7),true,(22267/125000)⟩⟩, ⟨.polynomial 85,[1, 571, 27, 589, 543],⟨areaIndex (2,4,9),true,(211017/1000000)⟩⟩,
    ⟨.polynomial 65,[1, 572, 590, 10, 544],⟨areaIndex (4,7,9),true,(17607/125000)⟩⟩, ⟨.polynomial 17,[9, 588, 604, 25, 559],⟨areaIndex (4,1,6),true,(256699/1000000)⟩⟩,
    ⟨.polynomial 97,[29, 589, 605, 23, 560],⟨areaIndex (5,1,6),true,(129811/1000000)⟩⟩, ⟨.polynomial 20,[30, 16, 10, 581, 560],⟨areaIndex (5,1,8),true,(56013/200000)⟩⟩,
    ⟨.polynomial 102,[31, 41, 30, 0, 555],⟨areaIndex (5,1,7),true,(85761/500000)⟩⟩, ⟨.polynomial 22,[621, 25, 620, 9, 538],⟨areaIndex (2,5,6),true,(5751/40000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(5751/40000)⟩, ⟨areaIndex (5,1,7),true,(85761/500000)⟩, ⟨areaIndex (5,1,8),true,(56013/200000)⟩,
    ⟨areaIndex (5,1,6),true,(129811/1000000)⟩, ⟨areaIndex (4,1,6),true,(256699/1000000)⟩, ⟨areaIndex (4,7,9),true,(17607/125000)⟩,
    ⟨areaIndex (2,4,9),true,(211017/1000000)⟩, ⟨areaIndex (3,4,7),true,(22267/125000)⟩, ⟨areaIndex (2,3,4),true,(8523/31250)⟩,
    ⟨areaIndex (2,7,8),true,(224183/1000000)⟩, ⟨areaIndex (2,3,6),true,(11391/62500)⟩, ⟨areaIndex (1,7,8),false,(46887/125000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 89,[609, 21, 31, 593, 12],⟨areaIndex (2,3,6),true,(22921/125000)⟩⟩, ⟨.polynomial 89,[610, 22, 32, 594, 537],⟨areaIndex (1,6,8),true,(44037/200000)⟩⟩,
    ⟨.polynomial 72,[31, 576, 591, 19, 550],⟨areaIndex (4,6,7),true,(47639/250000)⟩⟩, ⟨.polynomial 73,[29, 577, 592, 47, 551],⟨areaIndex (5,6,7),true,(125441/1000000)⟩⟩,
    ⟨.polynomial 74,[36, 578, 13, 580, 15],⟨areaIndex (2,6,7),true,(26789/200000)⟩⟩, ⟨.polynomial 30,[621, 21, 14, 33, 566],⟨areaIndex (3,7,8),true,(92/625)⟩⟩,
    ⟨.polynomial 31,[40, 46, 19, 584, 551],⟨areaIndex (2,8,9),true,(45673/250000)⟩⟩, ⟨.polynomial 32,[20, 584, 0, 9, 566],⟨areaIndex (1,8,9),true,(67561/500000)⟩⟩,
    ⟨.polynomial 103,[36, 10, 32, 28, 553],⟨areaIndex (3,5,8),true,(365647/1000000)⟩⟩, ⟨.polynomial 90,[37, 1, 33, 587, 554],⟨areaIndex (3,8,9),true,(5427/50000)⟩⟩,
    ⟨.polynomial 94,[30, 8, 27, 12, 555],⟨areaIndex (5,6,8),true,(153959/500000)⟩⟩, ⟨.polynomial 75,[30, 585, 27, 9, 555],⟨areaIndex (1,7,8),true,(49451/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49451/250000)⟩, ⟨areaIndex (5,6,8),true,(153959/500000)⟩, ⟨areaIndex (3,8,9),true,(5427/50000)⟩,
    ⟨areaIndex (3,5,8),true,(365647/1000000)⟩, ⟨areaIndex (1,8,9),true,(67561/500000)⟩, ⟨areaIndex (2,8,9),true,(45673/250000)⟩,
    ⟨areaIndex (3,7,8),true,(92/625)⟩, ⟨areaIndex (2,6,7),true,(26789/200000)⟩, ⟨areaIndex (5,6,7),true,(125441/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(47639/250000)⟩, ⟨areaIndex (1,6,8),true,(44037/200000)⟩, ⟨areaIndex (2,3,6),true,(22921/125000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 93,[29, 4, 590, 10, 557],⟨areaIndex (6,8,9),true,(113929/1000000)⟩⟩, ⟨.polynomial 36,[19, 5, 619, 591, 31],⟨areaIndex (2,8,9),true,(183437/1000000)⟩⟩,
    ⟨.polynomial 100,[610, 591, 39, 592, 548],⟨areaIndex (4,5,9),true,(15713/62500)⟩⟩, ⟨.polynomial 101,[611, 7, 37, 593, 549],⟨areaIndex (4,1,9),true,(351933/1000000)⟩⟩,
    ⟨.polynomial 76,[612, 3, 496, 594, 550],⟨areaIndex (4,6,9),true,(132469/500000)⟩⟩, ⟨.polynomial 43,[16, 626, 610],⟨areaIndex (2,3,1),true,(46171/125000)⟩⟩,
    ⟨.polynomial 44,[631, 13, 15],⟨areaIndex (2,4,6),true,(417501/1000000)⟩⟩, ⟨.polynomial 45,[25, 5, 597],⟨areaIndex (2,4,8),true,(243727/500000)⟩⟩,
    ⟨.polynomial 46,[20, 629, 23],⟨areaIndex (2,5,1),true,(183293/500000)⟩⟩, ⟨.polynomial 79,[630, 16, 597],⟨areaIndex (2,1,7),true,(63989/200000)⟩⟩,
    ⟨.polynomial 47,[17, 31, 596],⟨areaIndex (2,6,8),true,(56391/125000)⟩⟩, ⟨.polynomial 87,[573, 47, 42],⟨areaIndex (3,4,1),true,(670993/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(670993/1000000)⟩, ⟨areaIndex (2,6,8),true,(56391/125000)⟩, ⟨areaIndex (2,1,7),true,(63989/200000)⟩,
    ⟨areaIndex (2,5,1),true,(183293/500000)⟩, ⟨areaIndex (2,4,8),true,(243727/500000)⟩, ⟨areaIndex (2,4,6),true,(417501/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(46171/125000)⟩, ⟨areaIndex (4,6,9),true,(132469/500000)⟩, ⟨areaIndex (4,1,9),true,(351933/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(15713/62500)⟩, ⟨areaIndex (2,8,9),true,(183437/1000000)⟩, ⟨areaIndex (6,8,9),true,(113929/1000000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 92,[620, 14, 602],⟨areaIndex (3,4,8),true,(14727/50000)⟩⟩, ⟨.polynomial 48,[619, 617, 26],⟨areaIndex (3,5,1),true,(178761/500000)⟩⟩,
    ⟨.polynomial 81,[620, 615, 22],⟨areaIndex (3,5,6),true,(311441/1000000)⟩⟩, ⟨.polynomial 99,[18, 561, 604],⟨areaIndex (3,5,9),true,(156193/500000)⟩⟩,
    ⟨.polynomial 49,[620, 22, 16],⟨areaIndex (3,1,8),true,(109501/250000)⟩⟩, ⟨.polynomial 95,[44, 563, 21],⟨areaIndex (3,1,8),false,(152439/250000)⟩⟩,
    ⟨.polynomial 95,[1, 564, 22],⟨areaIndex (3,1,9),true,(85373/200000)⟩⟩, ⟨.polynomial 51,[620, 25, 605],⟨areaIndex (3,6,8),true,(833/2500)⟩⟩,
    ⟨.polynomial 82,[17, 610, 609],⟨areaIndex (4,5,8),true,(13669/31250)⟩⟩, ⟨.polynomial 52,[17, 611, 25],⟨areaIndex (4,1,8),true,(116011/200000)⟩⟩,
    ⟨.polynomial 52,[579, 612, 26],⟨areaIndex (4,1,9),false,(505249/1000000)⟩⟩, ⟨.polynomial 83,[18, 613, 22],⟨areaIndex (4,6,8),true,(471867/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(471867/1000000)⟩, ⟨areaIndex (4,1,9),false,(505249/1000000)⟩, ⟨areaIndex (4,1,8),true,(116011/200000)⟩,
    ⟨areaIndex (4,5,8),true,(13669/31250)⟩, ⟨areaIndex (3,6,8),true,(833/2500)⟩, ⟨areaIndex (3,1,9),true,(85373/200000)⟩,
    ⟨areaIndex (3,1,8),false,(152439/250000)⟩, ⟨areaIndex (3,1,8),true,(109501/250000)⟩, ⟨areaIndex (3,5,9),true,(156193/500000)⟩,
    ⟨areaIndex (3,5,6),true,(311441/1000000)⟩, ⟨areaIndex (3,5,1),true,(178761/500000)⟩, ⟨areaIndex (3,4,8),true,(14727/50000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 53,[41, 614, 607],⟨areaIndex (4,7,8),true,(40857/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[589, 7, 580, 579, 578, 577],⟨areaIndex (3,1,9),false,(597931/1000000)⟩⟩,
    ⟨.polynomial 60,[19, 647, 42],⟨areaIndex (2,4,1),true,(959/1250)⟩⟩, ⟨.polynomial 88,[648, 16, 37],⟨areaIndex (2,1,8),true,(764313/1000000)⟩⟩,
    ⟨.polynomial 88,[597, 649, 17],⟨areaIndex (1,6,8),false,(383057/1000000)⟩⟩, ⟨.polynomial 96,[11, 633, 35],⟨areaIndex (1,7,8),false,(92389/250000)⟩⟩,
    ⟨.polynomial 64,[24, 19, 658, 651, 599],⟨areaIndex (2,3,6),true,(94523/500000)⟩⟩, ⟨.polynomial 9,[656, 3, 23, 21, 606],⟨areaIndex (2,7,8),true,(917/4000)⟩⟩,
    ⟨.polynomial 11,[26, 19, 660, 20, 14],⟨areaIndex (2,3,4),true,(280761/1000000)⟩⟩, ⟨.polynomial 13,[0, 8, 658, 20, 606],⟨areaIndex (3,4,7),true,(183257/1000000)⟩⟩,
    ⟨.polynomial 85,[1, 624, 26, 642, 596],⟨areaIndex (2,4,9),true,(13439/62500)⟩⟩, ⟨.polynomial 65,[1, 625, 643, 10, 597],⟨areaIndex (4,7,9),true,(142781/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(142781/1000000)⟩, ⟨areaIndex (2,4,9),true,(13439/62500)⟩, ⟨areaIndex (3,4,7),true,(183257/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(280761/1000000)⟩, ⟨areaIndex (2,7,8),true,(917/4000)⟩, ⟨areaIndex (2,3,6),true,(94523/500000)⟩,
    ⟨areaIndex (1,7,8),false,(92389/250000)⟩, ⟨areaIndex (1,6,8),false,(383057/1000000)⟩, ⟨areaIndex (2,1,8),true,(764313/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(959/1250)⟩, ⟨areaIndex (3,1,9),false,(597931/1000000)⟩, ⟨areaIndex (4,7,8),true,(40857/125000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 97,[27, 641, 657, 22, 612],⟨areaIndex (5,1,6),true,(2629/20000)⟩⟩, ⟨.polynomial 20,[28, 15, 9, 633, 612],⟨areaIndex (5,1,8),true,(71621/250000)⟩⟩,
    ⟨.polynomial 104,[11, 38, 28, 16, 607],⟨areaIndex (4,1,7),true,(363833/1000000)⟩⟩, ⟨.polynomial 102,[30, 39, 29, 1, 608],⟨areaIndex (5,1,7),true,(22133/125000)⟩⟩,
    ⟨.polynomial 22,[674, 25, 673, 9, 591],⟨areaIndex (2,5,6),true,(9143/62500)⟩⟩, ⟨.polynomial 89,[662, 21, 30, 646, 12],⟨areaIndex (2,3,6),true,(95211/500000)⟩⟩,
    ⟨.polynomial 89,[663, 22, 31, 647, 590],⟨areaIndex (1,6,8),true,(27943/125000)⟩⟩, ⟨.polynomial 73,[28, 629, 644, 44, 603],⟨areaIndex (5,6,7),true,(7973/62500)⟩⟩,
    ⟨.polynomial 74,[34, 630, 12, 632, 14],⟨areaIndex (2,6,7),true,(69103/500000)⟩⟩, ⟨.polynomial 30,[673, 20, 13, 32, 618],⟨areaIndex (3,7,8),true,(150593/1000000)⟩⟩,
    ⟨.polynomial 31,[38, 50, 18, 636, 603],⟨areaIndex (2,8,9),true,(11671/62500)⟩⟩, ⟨.polynomial 32,[19, 636, 0, 9, 618],⟨areaIndex (1,8,9),true,(138991/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(138991/1000000)⟩, ⟨areaIndex (2,8,9),true,(11671/62500)⟩, ⟨areaIndex (3,7,8),true,(150593/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(69103/500000)⟩, ⟨areaIndex (5,6,7),true,(7973/62500)⟩, ⟨areaIndex (1,6,8),true,(27943/125000)⟩,
    ⟨areaIndex (2,3,6),true,(95211/500000)⟩, ⟨areaIndex (2,5,6),true,(9143/62500)⟩, ⟨areaIndex (5,1,7),true,(22133/125000)⟩,
    ⟨areaIndex (4,1,7),true,(363833/1000000)⟩, ⟨areaIndex (5,1,8),true,(71621/250000)⟩, ⟨areaIndex (5,1,6),true,(2629/20000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 103,[35, 10, 31, 27, 605],⟨areaIndex (3,5,8),true,(3763/10000)⟩⟩, ⟨.polynomial 90,[36, 1, 32, 639, 606],⟨areaIndex (3,8,9),true,(55683/500000)⟩⟩,
    ⟨.polynomial 94,[29, 7, 26, 12, 607],⟨areaIndex (5,6,8),true,(317659/1000000)⟩⟩, ⟨.polynomial 75,[29, 637, 26, 8, 607],⟨areaIndex (1,7,8),true,(201387/1000000)⟩⟩,
    ⟨.polynomial 93,[28, 4, 642, 9, 609],⟨areaIndex (6,8,9),true,(117777/1000000)⟩⟩, ⟨.polynomial 36,[18, 5, 671, 643, 30],⟨areaIndex (2,8,9),true,(93447/500000)⟩⟩,
    ⟨.polynomial 100,[662, 643, 38, 644, 600],⟨areaIndex (4,5,9),true,(64441/250000)⟩⟩, ⟨.polynomial 101,[663, 7, 36, 645, 601],⟨areaIndex (4,1,9),true,(359799/1000000)⟩⟩,
    ⟨.polynomial 43,[14, 677, 661],⟨areaIndex (2,3,1),true,(188211/500000)⟩⟩, ⟨.polynomial 45,[22, 3, 647],⟨areaIndex (2,4,8),true,(247459/500000)⟩⟩,
    ⟨.polynomial 46,[17, 679, 21],⟨areaIndex (2,5,1),true,(185369/500000)⟩⟩, ⟨.polynomial 79,[680, 14, 647],⟨areaIndex (2,1,7),true,(162103/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(162103/500000)⟩, ⟨areaIndex (2,5,1),true,(185369/500000)⟩, ⟨areaIndex (2,4,8),true,(247459/500000)⟩,
    ⟨areaIndex (2,3,1),true,(188211/500000)⟩, ⟨areaIndex (4,1,9),true,(359799/1000000)⟩, ⟨areaIndex (4,5,9),true,(64441/250000)⟩,
    ⟨areaIndex (2,8,9),true,(93447/500000)⟩, ⟨areaIndex (6,8,9),true,(117777/1000000)⟩, ⟨areaIndex (1,7,8),true,(201387/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(317659/1000000)⟩, ⟨areaIndex (3,8,9),true,(55683/500000)⟩, ⟨areaIndex (3,5,8),true,(3763/10000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 105,[681, 629, 17],⟨areaIndex (2,6,8),false,(610641/1000000)⟩⟩, ⟨.polynomial 47,[16, 29, 647],⟨areaIndex (2,6,8),true,(57557/125000)⟩⟩,
    ⟨.polynomial 87,[624, 45, 40],⟨areaIndex (3,4,1),true,(342899/500000)⟩⟩, ⟨.polynomial 92,[671, 13, 653],⟨areaIndex (3,4,8),true,(148683/500000)⟩⟩,
    ⟨.polynomial 48,[670, 668, 24],⟨areaIndex (3,5,1),true,(45383/125000)⟩⟩, ⟨.polynomial 81,[671, 666, 21],⟨areaIndex (3,5,6),true,(9799/31250)⟩⟩,
    ⟨.polynomial 99,[17, 612, 655],⟨areaIndex (3,5,9),true,(323039/1000000)⟩⟩, ⟨.polynomial 49,[671, 21, 15],⟨areaIndex (3,1,8),true,(22249/50000)⟩⟩,
    ⟨.polynomial 95,[42, 614, 20],⟨areaIndex (3,1,8),false,(605201/1000000)⟩⟩, ⟨.polynomial 95,[1, 615, 21],⟨areaIndex (3,1,9),true,(43771/100000)⟩⟩,
    ⟨.polynomial 51,[671, 24, 656],⟨areaIndex (3,6,8),true,(336593/1000000)⟩⟩, ⟨.polynomial 106,[0, 617, 18],⟨areaIndex (3,6,9),true,(308109/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(308109/1000000)⟩, ⟨areaIndex (3,6,8),true,(336593/1000000)⟩, ⟨areaIndex (3,1,9),true,(43771/100000)⟩,
    ⟨areaIndex (3,1,8),false,(605201/1000000)⟩, ⟨areaIndex (3,1,8),true,(22249/50000)⟩, ⟨areaIndex (3,5,9),true,(323039/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(9799/31250)⟩, ⟨areaIndex (3,5,1),true,(45383/125000)⟩, ⟨areaIndex (3,4,8),true,(148683/500000)⟩,
    ⟨areaIndex (3,4,1),true,(342899/500000)⟩, ⟨areaIndex (2,6,8),true,(57557/125000)⟩, ⟨areaIndex (2,6,8),false,(610641/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 82,[17, 662, 661],⟨areaIndex (4,5,8),true,(110941/250000)⟩⟩, ⟨.polynomial 52,[17, 663, 25],⟨areaIndex (4,1,8),true,(59179/100000)⟩⟩,
    ⟨.polynomial 53,[38, 664, 657],⟨areaIndex (4,7,8),true,(328781/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[639, 6, 630, 629, 628, 627],⟨areaIndex (3,1,9),false,(596689/1000000)⟩⟩,
    ⟨.polynomial 107,[701, 16, 37],⟨areaIndex (2,4,1),true,(781039/1000000)⟩⟩, ⟨.polynomial 88,[698, 15, 34],⟨areaIndex (2,1,8),true,(777/1000)⟩⟩,
    ⟨.polynomial 88,[647, 699, 16],⟨areaIndex (1,6,8),false,(373729/1000000)⟩⟩, ⟨.polynomial 96,[10, 683, 33],⟨areaIndex (1,7,8),false,(45201/125000)⟩⟩,
    ⟨.polynomial 64,[23, 18, 708, 701, 649],⟨areaIndex (2,3,6),true,(39253/200000)⟩⟩, ⟨.polynomial 9,[706, 3, 23, 21, 656],⟨areaIndex (2,7,8),true,(117491/500000)⟩⟩,
    ⟨.polynomial 11,[25, 18, 710, 19, 13],⟨areaIndex (2,3,4),true,(14517/50000)⟩⟩, ⟨.polynomial 13,[0, 8, 708, 19, 656],⟨areaIndex (3,4,7),true,(23667/125000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23667/125000)⟩, ⟨areaIndex (2,3,4),true,(14517/50000)⟩, ⟨areaIndex (2,7,8),true,(117491/500000)⟩,
    ⟨areaIndex (2,3,6),true,(39253/200000)⟩, ⟨areaIndex (1,7,8),false,(45201/125000)⟩, ⟨areaIndex (1,6,8),false,(373729/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(777/1000)⟩, ⟨areaIndex (2,4,1),true,(781039/1000000)⟩, ⟨areaIndex (3,1,9),false,(596689/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(328781/1000000)⟩, ⟨areaIndex (4,1,8),true,(59179/100000)⟩, ⟨areaIndex (4,5,8),true,(110941/250000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 85,[1, 674, 26, 692, 646],⟨areaIndex (2,4,9),true,(109897/500000)⟩⟩, ⟨.polynomial 65,[1, 675, 693, 10, 647],⟨areaIndex (4,7,9),true,(145021/1000000)⟩⟩,
    ⟨.polynomial 97,[27, 691, 707, 21, 662],⟨areaIndex (5,1,6),true,(13321/100000)⟩⟩, ⟨.polynomial 20,[28, 13, 9, 683, 662],⟨areaIndex (5,1,8),true,(589/2000)⟩⟩,
    ⟨.polynomial 104,[11, 36, 28, 14, 657],⟨areaIndex (4,1,7),true,(376573/1000000)⟩⟩, ⟨.polynomial 102,[30, 37, 29, 1, 658],⟨areaIndex (5,1,7),true,(91751/500000)⟩⟩,
    ⟨.polynomial 22,[724, 24, 723, 9, 641],⟨areaIndex (2,5,6),true,(7451/50000)⟩⟩, ⟨.polynomial 89,[712, 20, 29, 696, 12],⟨areaIndex (2,3,6),true,(9917/50000)⟩⟩,
    ⟨.polynomial 89,[713, 21, 30, 697, 640],⟨areaIndex (1,6,8),true,(227169/1000000)⟩⟩, ⟨.polynomial 73,[27, 679, 694, 42, 653],⟨areaIndex (5,6,7),true,(130013/1000000)⟩⟩,
    ⟨.polynomial 74,[34, 680, 12, 682, 14],⟨areaIndex (2,6,7),true,(71907/500000)⟩⟩, ⟨.polynomial 30,[723, 20, 13, 31, 668],⟨areaIndex (3,7,8),true,(77243/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(77243/500000)⟩, ⟨areaIndex (2,6,7),true,(71907/500000)⟩, ⟨areaIndex (5,6,7),true,(130013/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(227169/1000000)⟩, ⟨areaIndex (2,3,6),true,(9917/50000)⟩, ⟨areaIndex (2,5,6),true,(7451/50000)⟩,
    ⟨areaIndex (5,1,7),true,(91751/500000)⟩, ⟨areaIndex (4,1,7),true,(376573/1000000)⟩, ⟨areaIndex (5,1,8),true,(589/2000)⟩,
    ⟨areaIndex (5,1,6),true,(13321/100000)⟩, ⟨areaIndex (4,7,9),true,(145021/1000000)⟩, ⟨areaIndex (2,4,9),true,(109897/500000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 31,[38, 48, 18, 686, 653],⟨areaIndex (2,8,9),true,(192331/1000000)⟩⟩, ⟨.polynomial 32,[19, 686, 0, 9, 668],⟨areaIndex (1,8,9),true,(17977/125000)⟩⟩,
    ⟨.polynomial 33,[20, 684, 16, 5, 37],⟨areaIndex (1,7,8),true,(205753/1000000)⟩⟩, ⟨.polynomial 103,[35, 11, 31, 26, 656],⟨areaIndex (3,5,8),true,(388671/1000000)⟩⟩,
    ⟨.polynomial 90,[36, 2, 32, 690, 657],⟨areaIndex (3,8,9),true,(57371/500000)⟩⟩, ⟨.polynomial 108,[30, 3, 0, 8, 32],⟨areaIndex (6,8,9),true,(24611/200000)⟩⟩,
    ⟨.polynomial 100,[710, 691, 35, 692, 648],⟨areaIndex (4,5,9),true,(132269/500000)⟩⟩, ⟨.polynomial 101,[711, 5, 33, 693, 649],⟨areaIndex (4,1,9),true,(369763/1000000)⟩⟩,
    ⟨.polynomial 76,[712, 2, 32, 694, 650],⟨areaIndex (4,6,9),true,(54831/200000)⟩⟩, ⟨.polynomial 43,[13, 726, 710],⟨areaIndex (2,3,1),true,(19217/50000)⟩⟩,
    ⟨.polynomial 45,[21, 9, 696],⟨areaIndex (2,4,8),true,(4041/8000)⟩⟩, ⟨.polynomial 46,[16, 728, 20],⟨areaIndex (2,5,1),true,(37523/100000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,5,1),true,(37523/100000)⟩, ⟨areaIndex (2,4,8),true,(4041/8000)⟩, ⟨areaIndex (2,3,1),true,(19217/50000)⟩,
    ⟨areaIndex (4,6,9),true,(54831/200000)⟩, ⟨areaIndex (4,1,9),true,(369763/1000000)⟩, ⟨areaIndex (4,5,9),true,(132269/500000)⟩,
    ⟨areaIndex (6,8,9),true,(24611/200000)⟩, ⟨areaIndex (3,8,9),true,(57371/500000)⟩, ⟨areaIndex (3,5,8),true,(388671/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(205753/1000000)⟩, ⟨areaIndex (1,8,9),true,(17977/125000)⟩, ⟨areaIndex (2,8,9),true,(192331/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 79,[729, 13, 696],⟨areaIndex (2,1,7),true,(164907/500000)⟩⟩, ⟨.polynomial 105,[730, 678, 16],⟨areaIndex (2,6,8),false,(75877/125000)⟩⟩,
    ⟨.polynomial 47,[15, 28, 696],⟨areaIndex (2,6,8),true,(117949/250000)⟩⟩, ⟨.polynomial 87,[673, 43, 37],⟨areaIndex (3,4,1),true,(704509/1000000)⟩⟩,
    ⟨.polynomial 92,[720, 11, 702],⟨areaIndex (3,4,8),true,(150371/500000)⟩⟩, ⟨.polynomial 48,[719, 717, 23],⟨areaIndex (3,5,1),true,(184751/500000)⟩⟩,
    ⟨.polynomial 81,[720, 715, 20],⟨areaIndex (3,5,6),true,(316013/1000000)⟩⟩, ⟨.polynomial 99,[15, 661, 704],⟨areaIndex (3,5,9),true,(33541/100000)⟩⟩,
    ⟨.polynomial 49,[720, 20, 17],⟨areaIndex (3,1,8),true,(453239/1000000)⟩⟩, ⟨.polynomial 95,[41, 663, 19],⟨areaIndex (3,1,8),false,(299567/500000)⟩⟩,
    ⟨.polynomial 95,[1, 664, 20],⟨areaIndex (3,1,9),true,(225397/500000)⟩⟩, ⟨.polynomial 51,[720, 23, 705],⟨areaIndex (3,6,8),true,(170243/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(170243/500000)⟩, ⟨areaIndex (3,1,9),true,(225397/500000)⟩, ⟨areaIndex (3,1,8),false,(299567/500000)⟩,
    ⟨areaIndex (3,1,8),true,(453239/1000000)⟩, ⟨areaIndex (3,5,9),true,(33541/100000)⟩, ⟨areaIndex (3,5,6),true,(316013/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(184751/500000)⟩, ⟨areaIndex (3,4,8),true,(150371/500000)⟩, ⟨areaIndex (3,4,1),true,(704509/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(117949/250000)⟩, ⟨areaIndex (2,6,8),false,(75877/125000)⟩, ⟨areaIndex (2,1,7),true,(164907/500000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 106,[0, 666, 18],⟨areaIndex (3,6,9),true,(1983/6250)⟩⟩, ⟨.polynomial 82,[18, 711, 710],⟨areaIndex (4,5,8),true,(225269/500000)⟩⟩,
    ⟨.polynomial 52,[18, 712, 24],⟨areaIndex (4,1,8),true,(606579/1000000)⟩⟩, ⟨.polynomial 83,[18, 713, 21],⟨areaIndex (4,6,8),true,(49021/100000)⟩⟩,
    ⟨.polynomial 53,[38, 714, 707],⟨areaIndex (4,7,8),true,(331021/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[689, 7, 680, 679, 678, 677],⟨areaIndex (3,1,9),false,(297517/500000)⟩⟩,
    ⟨.polynomial 107,[751, 17, 37],⟨areaIndex (2,4,1),true,(799387/1000000)⟩⟩, ⟨.polynomial 88,[748, 16, 34],⟨areaIndex (2,1,8),true,(158393/200000)⟩⟩,
    ⟨.polynomial 88,[697, 749, 17],⟨areaIndex (1,6,8),false,(362389/1000000)⟩⟩, ⟨.polynomial 96,[11, 733, 33],⟨areaIndex (1,7,8),false,(10989/31250)⟩⟩,
    ⟨.polynomial 64,[24, 19, 758, 751, 699],⟨areaIndex (2,3,6),true,(102449/500000)⟩⟩, ⟨.polynomial 9,[756, 3, 24, 22, 706],⟨areaIndex (2,7,8),true,(242589/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(242589/1000000)⟩, ⟨areaIndex (2,3,6),true,(102449/500000)⟩, ⟨areaIndex (1,7,8),false,(10989/31250)⟩,
    ⟨areaIndex (1,6,8),false,(362389/1000000)⟩, ⟨areaIndex (2,1,8),true,(158393/200000)⟩, ⟨areaIndex (2,4,1),true,(799387/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(297517/500000)⟩, ⟨areaIndex (4,7,8),true,(331021/1000000)⟩, ⟨areaIndex (4,6,8),true,(49021/100000)⟩,
    ⟨areaIndex (4,1,8),true,(606579/1000000)⟩, ⟨areaIndex (4,5,8),true,(225269/500000)⟩, ⟨areaIndex (3,6,9),true,(1983/6250)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 11,[26, 19, 760, 20, 14],⟨areaIndex (2,3,4),true,(7557/25000)⟩⟩, ⟨.polynomial 13,[0, 8, 758, 20, 706],⟨areaIndex (3,4,7),true,(98449/500000)⟩⟩,
    ⟨.polynomial 85,[1, 724, 27, 742, 696],⟨areaIndex (2,4,9),true,(225993/1000000)⟩⟩, ⟨.polynomial 65,[1, 725, 743, 10, 697],⟨areaIndex (4,7,9),true,(29553/200000)⟩⟩,
    ⟨.polynomial 97,[28, 741, 757, 22, 712],⟨areaIndex (5,1,6),true,(67597/500000)⟩⟩, ⟨.polynomial 20,[29, 14, 9, 733, 712],⟨areaIndex (5,1,8),true,(304193/1000000)⟩⟩,
    ⟨.polynomial 104,[11, 39, 29, 15, 707],⟨areaIndex (4,1,7),true,(196581/500000)⟩⟩, ⟨.polynomial 102,[31, 40, 30, 1, 708],⟨areaIndex (5,1,7),true,(95737/500000)⟩⟩,
    ⟨.polynomial 22,[774, 25, 773, 9, 691],⟨areaIndex (2,5,6),true,(76129/500000)⟩⟩, ⟨.polynomial 89,[762, 21, 30, 746, 12],⟨areaIndex (2,3,6),true,(26057/125000)⟩⟩,
    ⟨.polynomial 89,[763, 22, 31, 747, 690],⟨areaIndex (1,6,8),true,(231511/1000000)⟩⟩, ⟨.polynomial 74,[34, 729, 11, 731, 13],⟨areaIndex (2,6,7),true,(75691/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(75691/500000)⟩, ⟨areaIndex (1,6,8),true,(231511/1000000)⟩, ⟨areaIndex (2,3,6),true,(26057/125000)⟩,
    ⟨areaIndex (2,5,6),true,(76129/500000)⟩, ⟨areaIndex (5,1,7),true,(95737/500000)⟩, ⟨areaIndex (4,1,7),true,(196581/500000)⟩,
    ⟨areaIndex (5,1,8),true,(304193/1000000)⟩, ⟨areaIndex (5,1,6),true,(67597/500000)⟩, ⟨areaIndex (4,7,9),true,(29553/200000)⟩,
    ⟨areaIndex (2,4,9),true,(225993/1000000)⟩, ⟨areaIndex (3,4,7),true,(98449/500000)⟩, ⟨areaIndex (2,3,4),true,(7557/25000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 30,[772, 19, 12, 31, 717],⟨areaIndex (3,7,8),true,(19943/125000)⟩⟩, ⟨.polynomial 31,[38, 47, 17, 735, 702],⟨areaIndex (2,8,9),true,(99743/500000)⟩⟩,
    ⟨.polynomial 32,[18, 735, 0, 8, 717],⟨areaIndex (1,8,9),true,(149877/1000000)⟩⟩, ⟨.polynomial 33,[19, 733, 15, 4, 37],⟨areaIndex (1,7,8),true,(213857/1000000)⟩⟩,
    ⟨.polynomial 90,[35, 1, 31, 738, 705],⟨areaIndex (3,8,9),true,(118937/1000000)⟩⟩, ⟨.polynomial 108,[29, 2, 0, 6, 31],⟨areaIndex (6,8,9),true,(131133/1000000)⟩⟩,
    ⟨.polynomial 94,[28, 7, 26, 12, 707],⟨areaIndex (5,6,8),true,(345559/1000000)⟩⟩, ⟨.polynomial 109,[26, 4, 741, 3, 708],⟨areaIndex (7,8,9),true,(94769/1000000)⟩⟩,
    ⟨.polynomial 100,[760, 741, 36, 742, 698],⟨areaIndex (4,5,9),true,(68101/250000)⟩⟩, ⟨.polynomial 101,[761, 6, 34, 743, 699],⟨areaIndex (4,1,9),true,(23871/62500)⟩⟩,
    ⟨.polynomial 76,[762, 4, 33, 744, 700],⟨areaIndex (4,6,9),true,(285123/1000000)⟩⟩, ⟨.polynomial 42,[787, 734, 12],⟨areaIndex (0,6,8),false,(98791/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,6,8),false,(98791/200000)⟩, ⟨areaIndex (4,6,9),true,(285123/1000000)⟩, ⟨areaIndex (4,1,9),true,(23871/62500)⟩,
    ⟨areaIndex (4,5,9),true,(68101/250000)⟩, ⟨areaIndex (7,8,9),true,(94769/1000000)⟩, ⟨areaIndex (5,6,8),true,(345559/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(131133/1000000)⟩, ⟨areaIndex (3,8,9),true,(118937/1000000)⟩, ⟨areaIndex (1,7,8),true,(213857/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(149877/1000000)⟩, ⟨areaIndex (2,8,9),true,(99743/500000)⟩, ⟨areaIndex (3,7,8),true,(19943/125000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 43,[14, 777, 761],⟨areaIndex (2,3,1),true,(49307/125000)⟩⟩, ⟨.polynomial 45,[22, 11, 747],⟨areaIndex (2,4,8),true,(518479/1000000)⟩⟩,
    ⟨.polynomial 46,[17, 779, 21],⟨areaIndex (2,5,1),true,(95113/250000)⟩⟩, ⟨.polynomial 79,[780, 15, 747],⟨areaIndex (2,1,7),true,(168691/500000)⟩⟩,
    ⟨.polynomial 105,[781, 729, 17],⟨areaIndex (2,6,8),false,(301337/500000)⟩⟩, ⟨.polynomial 47,[17, 29, 747],⟨areaIndex (2,6,8),true,(486971/1000000)⟩⟩,
    ⟨.polynomial 87,[724, 45, 39],⟨areaIndex (3,4,1),true,(727557/1000000)⟩⟩, ⟨.polynomial 92,[771, 14, 753],⟨areaIndex (3,4,8),true,(304937/1000000)⟩⟩,
    ⟨.polynomial 48,[770, 768, 24],⟨areaIndex (3,5,1),true,(188737/500000)⟩⟩, ⟨.polynomial 49,[769, 20, 17],⟨areaIndex (3,1,8),true,(466401/1000000)⟩⟩,
    ⟨.polynomial 95,[40, 712, 19],⟨areaIndex (3,1,8),false,(295709/500000)⟩⟩, ⟨.polynomial 95,[1, 713, 20],⟨areaIndex (3,1,9),true,(470017/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(470017/1000000)⟩, ⟨areaIndex (3,1,8),false,(295709/500000)⟩, ⟨areaIndex (3,1,8),true,(466401/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(188737/500000)⟩, ⟨areaIndex (3,4,8),true,(304937/1000000)⟩, ⟨areaIndex (3,4,1),true,(727557/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(486971/1000000)⟩, ⟨areaIndex (2,6,8),false,(301337/500000)⟩, ⟨areaIndex (2,1,7),true,(168691/500000)⟩,
    ⟨areaIndex (2,5,1),true,(95113/250000)⟩, ⟨areaIndex (2,4,8),true,(518479/1000000)⟩, ⟨areaIndex (2,3,1),true,(49307/125000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 51,[769, 23, 754],⟨areaIndex (3,6,8),true,(43193/125000)⟩⟩, ⟨.polynomial 82,[16, 759, 758],⟨areaIndex (4,5,8),true,(114601/250000)⟩⟩,
    ⟨.polynomial 52,[16, 760, 23],⟨areaIndex (4,1,8),true,(624813/1000000)⟩⟩, ⟨.polynomial 83,[16, 761, 21],⟨areaIndex (4,6,8),true,(63657/125000)⟩⟩,
    ⟨.polynomial 53,[36, 762, 20],⟨areaIndex (4,7,8),true,(167767/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[737, 6, 728, 727, 726, 725],⟨areaIndex (3,1,9),false,(59293/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[9, 770, 36, 729, 728, 727, 726],⟨areaIndex (5,1,9),true,(228181/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[9, 732, 730, 729, 728, 727],⟨areaIndex (1,8,9),false,(206151/1000000)⟩⟩,
    ⟨.polynomial 107,[801, 16, 37],⟨areaIndex (2,4,1),true,(102943/125000)⟩⟩, ⟨.polynomial 88,[798, 15, 34],⟨areaIndex (2,1,8),true,(405741/500000)⟩⟩,
    ⟨.polynomial 88,[747, 799, 16],⟨areaIndex (1,6,8),false,(173607/500000)⟩⟩, ⟨.polynomial 96,[12, 783, 34],⟨areaIndex (1,7,8),false,(169437/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(169437/500000)⟩, ⟨areaIndex (1,6,8),false,(173607/500000)⟩, ⟨areaIndex (2,1,8),true,(405741/500000)⟩,
    ⟨areaIndex (2,4,1),true,(102943/125000)⟩, ⟨areaIndex (1,8,9),false,(206151/1000000)⟩, ⟨areaIndex (5,1,9),true,(228181/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(59293/100000)⟩, ⟨areaIndex (4,7,8),true,(167767/500000)⟩, ⟨areaIndex (4,6,8),true,(63657/125000)⟩,
    ⟨areaIndex (4,1,8),true,(624813/1000000)⟩, ⟨areaIndex (4,5,8),true,(114601/250000)⟩, ⟨areaIndex (3,6,8),true,(43193/125000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 9,[805, 2, 22, 20, 755],⟨areaIndex (2,7,8),true,(252831/1000000)⟩⟩, ⟨.polynomial 11,[24, 17, 809, 18, 14],⟨areaIndex (2,3,4),true,(31779/100000)⟩⟩,
    ⟨.polynomial 85,[0, 772, 24, 790, 744],⟨areaIndex (2,4,9),true,(29259/125000)⟩⟩, ⟨.polynomial 97,[24, 788, 804, 18, 759],⟨areaIndex (5,1,6),true,(137589/1000000)⟩⟩,
    ⟨.polynomial 20,[25, 13, 6, 780, 759],⟨areaIndex (5,1,8),true,(79057/250000)⟩⟩, ⟨.polynomial 104,[8, 37, 25, 14, 754],⟨areaIndex (4,1,7),true,(417307/1000000)⟩⟩,
    ⟨.polynomial 102,[27, 38, 26, 1, 755],⟨areaIndex (5,1,7),true,(10141/50000)⟩⟩, ⟨.polynomial 23,[821, 36, 820, 25, 31],⟨areaIndex (2,5,6),true,(31349/200000)⟩⟩,
    ⟨.polynomial 89,[809, 19, 26, 793, 9],⟨areaIndex (2,3,6),true,(111493/500000)⟩⟩, ⟨.polynomial 89,[810, 20, 27, 794, 737],⟨areaIndex (1,6,8),true,(118639/500000)⟩⟩,
    ⟨.polynomial 74,[30, 776, 9, 778, 10],⟨areaIndex (2,6,7),true,(161977/1000000)⟩⟩, ⟨.polynomial 29,[819, 20, 13, 27, 764],⟨areaIndex (3,1,8),true,(2937/6250)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(2937/6250)⟩, ⟨areaIndex (2,6,7),true,(161977/1000000)⟩, ⟨areaIndex (1,6,8),true,(118639/500000)⟩,
    ⟨areaIndex (2,3,6),true,(111493/500000)⟩, ⟨areaIndex (2,5,6),true,(31349/200000)⟩, ⟨areaIndex (5,1,7),true,(10141/50000)⟩,
    ⟨areaIndex (4,1,7),true,(417307/1000000)⟩, ⟨areaIndex (5,1,8),true,(79057/250000)⟩, ⟨areaIndex (5,1,6),true,(137589/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(29259/125000)⟩, ⟨areaIndex (2,3,4),true,(31779/100000)⟩, ⟨areaIndex (2,7,8),true,(252831/1000000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
  decide +kernel

def areaSteps62 : List Step :=
  [⟨.polynomial 30,[820, 19, 11, 28, 765],⟨areaIndex (3,7,8),true,(83279/500000)⟩⟩, ⟨.polynomial 31,[35, 46, 15, 783, 750],⟨areaIndex (2,8,9),true,(41773/200000)⟩⟩,
    ⟨.polynomial 32,[16, 783, 0, 9, 765],⟨areaIndex (1,8,9),true,(157889/1000000)⟩⟩, ⟨.polynomial 33,[17, 781, 14, 5, 34],⟨areaIndex (1,7,8),true,(224763/1000000)⟩⟩,
    ⟨.polynomial 103,[32, 11, 4, 26, 753],⟨areaIndex (3,5,8),true,(212609/500000)⟩⟩, ⟨.polynomial 110,[33, 786, 0, 787, 743],⟨areaIndex (4,5,8),true,(116067/250000)⟩⟩,
    ⟨.polynomial 90,[34, 3, 6, 788, 755],⟨areaIndex (3,8,9),true,(125241/1000000)⟩⟩, ⟨.polynomial 94,[1, 9, 27, 14, 756],⟨areaIndex (5,6,8),true,(369801/1000000)⟩⟩,
    ⟨.polynomial 101,[808, 5, 32, 790, 746],⟨areaIndex (4,1,9),true,(399253/1000000)⟩⟩, ⟨.polynomial 111,[0, 790, 791, 26, 25],⟨areaIndex (4,5,9),true,(283051/1000000)⟩⟩,
    ⟨.polynomial 42,[834, 781, 12],⟨areaIndex (0,6,8),false,(122047/250000)⟩⟩, ⟨.polynomial 43,[14, 824, 808],⟨areaIndex (2,3,1),true,(204493/500000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(204493/500000)⟩, ⟨areaIndex (0,6,8),false,(122047/250000)⟩, ⟨areaIndex (4,5,9),true,(283051/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(399253/1000000)⟩, ⟨areaIndex (5,6,8),true,(369801/1000000)⟩, ⟨areaIndex (3,8,9),true,(125241/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(116067/250000)⟩, ⟨areaIndex (3,5,8),true,(212609/500000)⟩, ⟨areaIndex (1,7,8),true,(224763/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(157889/1000000)⟩, ⟨areaIndex (2,8,9),true,(41773/200000)⟩, ⟨areaIndex (3,7,8),true,(83279/500000)⟩] ++ state61

theorem areaSteps62_checked : replay facts clauses state61 areaSteps62 = some state62 := by
  decide +kernel

def areaSteps63 : List Step :=
  [⟨.polynomial 45,[21, 10, 794],⟨areaIndex (2,4,8),true,(535937/1000000)⟩⟩, ⟨.polynomial 46,[17, 826, 21],⟨areaIndex (2,5,1),true,(193667/500000)⟩⟩,
    ⟨.polynomial 79,[827, 15, 794],⟨areaIndex (2,1,7),true,(347977/1000000)⟩⟩, ⟨.polynomial 105,[828, 776, 17],⟨areaIndex (2,6,8),false,(596907/1000000)⟩⟩,
    ⟨.polynomial 112,[1, 27, 12],⟨areaIndex (2,1,8),true,(825571/1000000)⟩⟩, ⟨.polynomial 113,[0, 699, 14],⟨areaIndex (2,1,9),true,(356631/500000)⟩⟩,
    ⟨.polynomial 47,[19, 29, 796],⟨areaIndex (2,6,8),true,(15869/31250)⟩⟩, ⟨.polynomial 92,[819, 12, 801],⟨areaIndex (3,4,8),true,(311241/1000000)⟩⟩,
    ⟨.polynomial 48,[818, 816, 25],⟨areaIndex (3,5,1),true,(19441/50000)⟩⟩, ⟨.polynomial 49,[817, 20, 17],⟨areaIndex (3,1,8),true,(484321/1000000)⟩⟩,
    ⟨.polynomial 95,[40, 760, 19],⟨areaIndex (3,1,8),false,(290651/500000)⟩⟩, ⟨.polynomial 95,[1, 761, 20],⟨areaIndex (3,1,9),true,(495949/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(495949/1000000)⟩, ⟨areaIndex (3,1,8),false,(290651/500000)⟩, ⟨areaIndex (3,1,8),true,(484321/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(19441/50000)⟩, ⟨areaIndex (3,4,8),true,(311241/1000000)⟩, ⟨areaIndex (2,6,8),true,(15869/31250)⟩,
    ⟨areaIndex (2,1,9),true,(356631/500000)⟩, ⟨areaIndex (2,1,8),true,(825571/1000000)⟩, ⟨areaIndex (2,6,8),false,(596907/1000000)⟩,
    ⟨areaIndex (2,1,7),true,(347977/1000000)⟩, ⟨areaIndex (2,5,1),true,(193667/500000)⟩, ⟨areaIndex (2,4,8),true,(535937/1000000)⟩] ++ state62

theorem areaSteps63_checked : replay facts clauses state62 areaSteps63 = some state63 := by
  decide +kernel

def areaSteps64 : List Step :=
  [⟨.polynomial 51,[817, 23, 802],⟨areaIndex (3,6,8),true,(176279/500000)⟩⟩, ⟨.polynomial 82,[15, 807, 806],⟨areaIndex (4,5,8),true,(469051/1000000)⟩⟩,
    ⟨.polynomial 52,[17, 808, 23],⟨areaIndex (4,1,8),true,(325071/500000)⟩⟩, ⟨.polynomial 52,[776, 809, 24],⟨areaIndex (4,1,9),false,(241241/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[7, 816, 35, 775, 774, 773, 772],⟨areaIndex (5,1,9),true,(117279/500000)⟩⟩, ⟨.polynomial 107,[846, 14, 35],⟨areaIndex (2,4,1),true,(214571/250000)⟩⟩,
    ⟨.polynomial 88,[843, 11, 32],⟨areaIndex (2,1,8),true,(419043/500000)⟩⟩, ⟨.polynomial 96,[8, 827, 30],⟨areaIndex (1,7,8),false,(20109/62500)⟩⟩,
    ⟨.polynomial 9,[849, 1, 19, 17, 799],⟨areaIndex (2,7,8),true,(26701/100000)⟩⟩, ⟨.polynomial 114,[21, 26, 853, 9, 10],⟨areaIndex (2,3,9),true,(8373/50000)⟩⟩,
    ⟨.polynomial 97,[20, 831, 847, 13, 802],⟨areaIndex (5,1,6),true,(70449/500000)⟩⟩, ⟨.polynomial 20,[21, 8, 4, 823, 802],⟨areaIndex (5,1,8),true,(13319/40000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(13319/40000)⟩, ⟨areaIndex (5,1,6),true,(70449/500000)⟩, ⟨areaIndex (2,3,9),true,(8373/50000)⟩,
    ⟨areaIndex (2,7,8),true,(26701/100000)⟩, ⟨areaIndex (1,7,8),false,(20109/62500)⟩, ⟨areaIndex (2,1,8),true,(419043/500000)⟩,
    ⟨areaIndex (2,4,1),true,(214571/250000)⟩, ⟨areaIndex (5,1,9),true,(117279/500000)⟩, ⟨areaIndex (4,1,9),false,(241241/500000)⟩,
    ⟨areaIndex (4,1,8),true,(325071/500000)⟩, ⟨areaIndex (4,5,8),true,(469051/1000000)⟩, ⟨areaIndex (3,6,8),true,(176279/500000)⟩] ++ state63

theorem areaSteps64_checked : replay facts clauses state63 areaSteps64 = some state64 := by
  decide +kernel

def areaSteps65 : List Step :=
  [⟨.polynomial 104,[6, 32, 21, 9, 797],⟨areaIndex (4,1,7),true,(226031/500000)⟩⟩, ⟨.polynomial 23,[863, 29, 862, 18, 26],⟨areaIndex (2,5,6),true,(10449/62500)⟩⟩,
    ⟨.polynomial 89,[851, 13, 19, 835, 778],⟨areaIndex (1,6,8),true,(7663/31250)⟩⟩, ⟨.polynomial 74,[24, 817, 6, 819, 7],⟨areaIndex (2,6,7),true,(177761/1000000)⟩⟩,
    ⟨.polynomial 29,[860, 13, 9, 20, 17],⟨areaIndex (2,4,8),true,(552741/1000000)⟩⟩, ⟨.polynomial 29,[861, 14, 10, 21, 806],⟨areaIndex (3,1,8),true,(7721/15625)⟩⟩,
    ⟨.polynomial 115,[1, 6, 11, 16, 791],⟨areaIndex (2,5,8),true,(196747/250000)⟩⟩, ⟨.polynomial 31,[2, 40, 12, 825, 792],⟨areaIndex (2,8,9),true,(225279/1000000)⟩⟩,
    ⟨.polynomial 32,[13, 825, 0, 8, 807],⟨areaIndex (1,8,9),true,(3413/20000)⟩⟩, ⟨.polynomial 33,[14, 823, 12, 6, 29],⟨areaIndex (1,7,8),true,(240267/1000000)⟩⟩,
    ⟨.polynomial 90,[26, 1, 4, 828, 795],⟨areaIndex (3,8,9),true,(67543/500000)⟩⟩, ⟨.polynomial 90,[785, 796, 5, 829, 27],⟨areaIndex (1,8,9),false,(9849/50000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(9849/50000)⟩, ⟨areaIndex (3,8,9),true,(67543/500000)⟩, ⟨areaIndex (1,7,8),true,(240267/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(3413/20000)⟩, ⟨areaIndex (2,8,9),true,(225279/1000000)⟩, ⟨areaIndex (2,5,8),true,(196747/250000)⟩,
    ⟨areaIndex (3,1,8),true,(7721/15625)⟩, ⟨areaIndex (2,4,8),true,(552741/1000000)⟩, ⟨areaIndex (2,6,7),true,(177761/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(7663/31250)⟩, ⟨areaIndex (2,5,6),true,(10449/62500)⟩, ⟨areaIndex (4,1,7),true,(226031/500000)⟩] ++ state64

theorem areaSteps65_checked : replay facts clauses state64 areaSteps65 = some state65 := by
  decide +kernel

def areaSteps66 : List Step :=
  [⟨.polynomial 35,[14, 830, 4, 848, 786],⟨areaIndex (2,4,9),true,(124861/500000)⟩⟩, ⟨.polynomial 36,[0, 4, 31, 831, 21],⟨areaIndex (2,8,9),true,(14113/62500)⟩⟩,
    ⟨.polynomial 101,[850, 5, 26, 832, 788],⟨areaIndex (4,1,9),true,(26491/62500)⟩⟩, ⟨.polynomial 101,[789, 23, 851, 6, 833],⟨areaIndex (3,1,9),false,(588149/1000000)⟩⟩,
    ⟨.polynomial 111,[1, 833, 834, 23, 4],⟨areaIndex (4,5,9),true,(38857/125000)⟩⟩, ⟨.polynomial 45,[4, 3, 835],⟨areaIndex (2,4,8),true,(56853/100000)⟩⟩,
    ⟨.polynomial 46,[16, 867, 19],⟨areaIndex (2,5,1),true,(200541/500000)⟩⟩, ⟨.polynomial 79,[868, 15, 835],⟨areaIndex (2,1,7),true,(363761/1000000)⟩⟩,
    ⟨.polynomial 47,[16, 23, 834],⟨areaIndex (2,6,8),true,(537771/1000000)⟩⟩, ⟨.polynomial 92,[857, 10, 839],⟨areaIndex (3,4,8),true,(160543/500000)⟩⟩,
    ⟨.polynomial 95,[6, 796, 13],⟨areaIndex (3,1,8),false,(7047/12500)⟩⟩, ⟨.polynomial 82,[6, 841, 840],⟨areaIndex (4,5,8),true,(62107/125000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(62107/125000)⟩, ⟨areaIndex (3,1,8),false,(7047/12500)⟩, ⟨areaIndex (3,4,8),true,(160543/500000)⟩,
    ⟨areaIndex (2,6,8),true,(537771/1000000)⟩, ⟨areaIndex (2,1,7),true,(363761/1000000)⟩, ⟨areaIndex (2,5,1),true,(200541/500000)⟩,
    ⟨areaIndex (2,4,8),true,(56853/100000)⟩, ⟨areaIndex (4,5,9),true,(38857/125000)⟩, ⟨areaIndex (3,1,9),false,(588149/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(26491/62500)⟩, ⟨areaIndex (2,8,9),true,(14113/62500)⟩, ⟨areaIndex (2,4,9),true,(124861/500000)⟩] ++ state65

theorem areaSteps66_checked : replay facts clauses state65 areaSteps66 = some state66 := by
  decide +kernel

def areaSteps67 : List Step :=
  [⟨.polynomial 52,[9, 842, 15],⟨areaIndex (4,1,8),true,(343753/500000)⟩⟩, ⟨.polynomial 107,[878, 5, 24],⟨areaIndex (2,4,1),true,(908823/1000000)⟩⟩,
    ⟨.polynomial 107,[829, 879, 6],⟨areaIndex (4,1,7),false,(106719/200000)⟩⟩, ⟨.polynomial 88,[876, 6, 24],⟨areaIndex (2,1,8),true,(875987/1000000)⟩⟩,
    ⟨.polynomial 116,[831, 827, 10, 9, 0],⟨areaIndex (2,4,5),false,(753013/1000000)⟩⟩, ⟨.polynomial 117,[10, 5, 22, 853, 0],⟨areaIndex (5,1,8),true,(361839/1000000)⟩⟩,
    ⟨.polynomial 104,[4, 20, 10, 5, 3],⟨areaIndex (2,1,8),true,(877909/1000000)⟩⟩, ⟨.polynomial 29,[887, 6, 0, 9, 8],⟨areaIndex (2,4,8),true,(613421/1000000)⟩⟩,
    ⟨.polynomial 115,[0, 2, 1, 8, 817],⟨areaIndex (2,5,8),true,(224359/250000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(224359/250000)⟩, ⟨areaIndex (2,4,8),true,(613421/1000000)⟩, ⟨areaIndex (2,1,8),true,(877909/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(361839/1000000)⟩, ⟨areaIndex (2,4,5),false,(753013/1000000)⟩, ⟨areaIndex (2,1,8),true,(875987/1000000)⟩,
    ⟨areaIndex (4,1,7),false,(106719/200000)⟩, ⟨areaIndex (2,4,1),true,(908823/1000000)⟩, ⟨areaIndex (4,1,8),true,(343753/500000)⟩] ++ state66

theorem areaSteps67_checked : replay facts clauses state66 areaSteps67 = some state67 := by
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
  have hb62 := replay_sound hs hx hrel hb61 areaSteps62_checked
  have hb63 := replay_sound hs hx hrel hb62 areaSteps63_checked
  have hb64 := replay_sound hs hx hrel hb63 areaSteps64_checked
  have hb65 := replay_sound hs hx hrel hb64 areaSteps65_checked
  have hb66 := replay_sound hs hx hrel hb65 areaSteps66_checked
  have hb67 := replay_sound hs hx hrel hb66 areaSteps67_checked
  exact false_of_endpoints (l := 0) (u := 832)
    (index := areaIndex (2,5,8)) (low := (224359/250000)) (high := (8963/10000)) hb67
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpppmppp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
