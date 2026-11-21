module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmpmp

/-! Scalar-area row `rpppmpmp` of the six-contact BIRR proof. -/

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

namespace rpppmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,6,8),false,(16552369677919/26245129000000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,6,8),false,(66213614666233493/146644594250000000)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (3,4,1),false,(237398407/250000000)⟩, ⟨areaIndex (2,6,9),false,(19982096006443189661/35579307548083750000)⟩, ⟨areaIndex (2,1,9),false,(663395231033/787180625000)⟩,
    ⟨areaIndex (2,1,8),false,(1061616851941/1144990000000)⟩, ⟨areaIndex (2,5,9),false,(87073/110000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,5,6),false,(16905616233437/44723149625000)⟩, ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,6),false,(230475410760667/357785197000000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩,
    ⟨areaIndex (0,1,9),false,(5161583/7044125)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,4,6),false,(4160554973356841/9056551012239500)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,9),true,(279/1000)⟩, ⟨areaIndex (3,1,8),true,(279/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
    ⟨areaIndex (2,1,9),true,(347/500)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,1,7),true,(279/1000)⟩,
    ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,1) true ((237398407/250000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC050 p),
    cap_seed hs (2,6,9) false ((19982096006443189661/35579307548083750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC063 p),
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
    cap_seed hs (0,1,9) false ((5161583/7044125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC056 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (0,4,6) true ((4160554973356841/9056551012239500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC064 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,9) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,8) false [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (2,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (2,1,9) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (3,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (3,6,8) 7)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (4,1,8) 9)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.plucker ⟨2,3,1,8,9⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨2,4,1,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨3,0,2,6,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,0,2,6,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,3,4,5⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨1,2,3,4,6⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,2,3,6,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨1,2,3,6,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,2,4,5,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨6,2,3,1,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,2,3,4,1⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,2,3,4,7⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,2,5,1,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,2,4,1,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,2,5,1,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,2,1,6,7⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.affine (0,4,5,1))

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.affine (0,4,8,9))

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.affine (0,1,6,8))

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (2,3,1,6))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (2,4,6,7))

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.affine (2,4,8,9))

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.affine (2,6,7,8))

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.affine (3,1,7,8))

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.affine (3,1,7,9))

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.affine (4,1,8,9))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (4,7,8,9))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.quad (3,8,4,5) [7, 9] false)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.quad (3,8,9,5) [7] false)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.quad (3,8,9,6) [7] false)

def clause47 : Clause := [(rel47.index facts true).getD []]

def terms48 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply signed_clause hs terms48 _ (by decide +kernel)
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
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms49 : SignedPoly := [(3,[(1,9,3)]), (5,[(1,9,4)]), (3,[(1,9,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply signed_clause hs terms49 _ (by decide +kernel)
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
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms50 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply signed_clause hs terms50 _ (by decide +kernel)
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
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel51 : Relation := (.fan (0,4,8) 9)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (2,4,1) 6)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.fan (2,4,8) 9)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (4,5,8) 9)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.fan (4,6,8) 9)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨3,0,5,1,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨1,0,2,5,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨1,0,4,5,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨6,2,3,4,1⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨7,2,1,6,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨8,4,5,6,7⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.affine (2,4,5,1))

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.affine (2,5,1,6))

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.affine (2,1,6,7))

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.affine (3,4,1,8))

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.affine (3,5,7,8))

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.affine (3,5,8,9))

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.affine (4,6,8,9))

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨6,0,3,4,1⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.affine (0,3,1,6))

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (3,4,8,9))

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.affine (3,6,7,8))

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.affine (4,5,1,8))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.affine (4,5,8,9))

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.fan (2,1,8) 6)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨1,2,3,5,6⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨6,2,3,1,8⟩)

def clause99 : Clause := [(rel99.index facts false).getD []]

def rel100 : Relation := (.plucker ⟨8,2,4,5,1⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.affine (0,4,1,6))

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.affine (0,5,1,6))

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.affine (3,4,5,8))

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.affine (3,4,6,8))

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨0,4,5,1,6⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.affine (2,5,7,8))

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.affine (3,4,5,1))

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨5,3,6,7,8⟩)

def clause114 : Clause := [(rel114.index facts true).getD []]

def rel115 : Relation := (.plucker ⟨6,0,3,1,8⟩)

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨7,4,5,6,8⟩)

def clause116 : Clause := [(rel116.index facts true).getD []]

def rel117 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.affine (2,1,6,8))

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.affine (3,4,6,7))

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.plucker ⟨2,3,4,1,7⟩)

def clause120 : Clause := [(rel120.index facts true).getD []]

def rel121 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause121 : Clause := [(rel121.index facts true).getD []]

def rel122 : Relation := (.plucker ⟨7,2,5,6,8⟩)

def clause122 : Clause := [(rel122.index facts false).getD []]

def rel123 : Relation := (.plucker ⟨8,2,1,6,7⟩)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.affine (3,1,8,9))

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.plucker ⟨5,3,7,8,9⟩)

def clause125 : Clause := [(rel125.index facts false).getD []]

def rel126 : Relation := (.plucker ⟨7,5,6,8,9⟩)

def clause126 : Clause := [(rel126.index facts false).getD []]

def rel127 : Relation := (.plucker ⟨8,2,3,5,7⟩)

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.affine (2,4,5,7))

def clause128 : Clause := [(rel128.index facts true).getD []]

def rel129 : Relation := (.affine (2,6,7,9))

def clause129 : Clause := [(rel129.index facts true).getD []]

def rel130 : Relation := (.fan (2,4,1) 7)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.plucker ⟨2,4,5,1,8⟩)

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.plucker ⟨3,2,5,1,9⟩)

def clause132 : Clause := [(rel132.index facts true).getD []]

def rel133 : Relation := (.plucker ⟨4,2,3,5,7⟩)

def clause133 : Clause := [(rel133.index facts false).getD []]

def rel134 : Relation := (.plucker ⟨5,2,1,7,8⟩)

def clause134 : Clause := [(rel134.index facts true).getD []]

def rel135 : Relation := (.plucker ⟨1,2,4,7,8⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨1,3,6,7,8⟩)

def clause136 : Clause := [(rel136.index facts true).getD []]

def rel137 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause137 : Clause := [(rel137.index facts true).getD []]

def rel138 : Relation := (.plucker ⟨7,3,4,5,1⟩)

def clause138 : Clause := [(rel138.index facts false).getD []]

def rel139 : Relation := (.plucker ⟨7,3,4,1,8⟩)

def clause139 : Clause := [(rel139.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139]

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
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,5) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,9,6) [7] false (by decide +kernel),
    clause48_holds p hs,
    clause49_holds p hs,
    clause50_holds p hs,
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 false (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 true (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 true (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 true (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 true (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    equation_clause hs rel122 false (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 false (by decide) (by decide +kernel),
    equation_clause hs rel126 false (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 true (by decide) (by decide +kernel),
    equation_clause hs rel129 true (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 true (by decide) (by decide +kernel),
    equation_clause hs rel133 false (by decide) (by decide +kernel),
    equation_clause hs rel134 true (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 true (by decide) (by decide +kernel),
    equation_clause hs rel137 true (by decide) (by decide +kernel),
    equation_clause hs rel138 false (by decide) (by decide +kernel),
    equation_clause hs rel139 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[22, 60, 48],⟨areaIndex (2,3,6),false,(3263/10000)⟩⟩, ⟨.polynomial 1,[15, 61, 56],⟨areaIndex (1,6,9),false,(470749/1000000)⟩⟩,
    ⟨.polynomial 2,[13, 52, 39],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩, ⟨.polynomial 3,[11, 47, 35],⟨areaIndex (3,7,8),false,(10621/40000)⟩⟩,
    ⟨.polynomial 4,[9, 41, 37],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩, ⟨.polynomial 5,[71, 58, 70, 62, 20],⟨areaIndex (2,3,9),true,(19519/200000)⟩⟩,
    ⟨.polynomial 6,[69, 64, 68, 65, 27],⟨areaIndex (2,7,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 7,[83, 50, 79, 72, 6],⟨areaIndex (0,3,8),true,(4241/40000)⟩⟩,
    ⟨.polynomial 8,[84, 50, 80, 2, 7],⟨areaIndex (0,3,9),true,(53667/500000)⟩⟩, ⟨.polynomial 9,[82, 60, 1, 61, 18],⟨areaIndex (0,3,4),true,(10839/62500)⟩⟩,
    ⟨.polynomial 10,[76, 61, 75, 62, 19],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 11,[0, 50, 75, 62, 30],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(369673/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (0,3,4),true,(10839/62500)⟩,
    ⟨areaIndex (0,3,9),true,(53667/500000)⟩, ⟨areaIndex (0,3,8),true,(4241/40000)⟩, ⟨areaIndex (2,7,8),true,(143769/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(19519/200000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (3,7,8),false,(10621/40000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (1,6,9),false,(470749/1000000)⟩, ⟨areaIndex (2,3,6),false,(3263/10000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[1, 50, 75, 63, 31],⟨areaIndex (3,4,7),true,(55899/500000)⟩⟩, ⟨.polynomial 13,[1, 50, 63, 52, 24],⟨areaIndex (4,1,9),true,(45391/250000)⟩⟩,
    ⟨.polynomial 14,[87, 54, 85, 2, 42],⟨areaIndex (3,5,1),true,(39429/250000)⟩⟩, ⟨.polynomial 15,[79, 63, 75, 3, 37],⟨areaIndex (4,1,6),true,(193093/1000000)⟩⟩,
    ⟨.polynomial 16,[76, 62, 74, 64, 38],⟨areaIndex (1,6,8),true,(22079/125000)⟩⟩, ⟨.polynomial 17,[77, 62, 74, 65, 39],⟨areaIndex (1,6,9),true,(22079/125000)⟩⟩,
    ⟨.polynomial 18,[79, 57, 76, 58, 39],⟨areaIndex (5,1,8),true,(143769/1000000)⟩⟩, ⟨.polynomial 19,[80, 5, 76, 59, 40],⟨areaIndex (5,1,9),true,(727/6250)⟩⟩,
    ⟨.polynomial 20,[80, 62, 75, 68, 18],⟨areaIndex (2,3,6),true,(110237/1000000)⟩⟩, ⟨.polynomial 21,[8, 53, 65, 59, 17],⟨areaIndex (4,6,7),true,(34219/250000)⟩⟩,
    ⟨.polynomial 22,[87, 61, 80, 73, 31],⟨areaIndex (2,4,8),true,(177241/500000)⟩⟩, ⟨.polynomial 22,[88, 62, 81, 74, 42],⟨areaIndex (3,1,8),true,(168841/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(168841/500000)⟩, ⟨areaIndex (2,4,8),true,(177241/500000)⟩, ⟨areaIndex (4,6,7),true,(34219/250000)⟩,
    ⟨areaIndex (2,3,6),true,(110237/1000000)⟩, ⟨areaIndex (5,1,9),true,(727/6250)⟩, ⟨areaIndex (5,1,8),true,(143769/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(22079/125000)⟩, ⟨areaIndex (1,6,8),true,(22079/125000)⟩, ⟨areaIndex (4,1,6),true,(193093/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(39429/250000)⟩, ⟨areaIndex (4,1,9),true,(45391/250000)⟩, ⟨areaIndex (3,4,7),true,(55899/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[89, 62, 17, 75, 43],⟨areaIndex (3,7,8),true,(101591/1000000)⟩⟩, ⟨.polynomial 24,[2, 58, 83, 62, 30],⟨areaIndex (2,8,9),true,(132959/1000000)⟩⟩,
    ⟨.polynomial 25,[84, 61, 0, 7, 43],⟨areaIndex (1,8,9),true,(11667/125000)⟩⟩, ⟨.polynomial 26,[18, 64, 94, 77, 24],⟨areaIndex (0,4,9),true,(63691/500000)⟩⟩,
    ⟨.polynomial 27,[22, 65, 2, 78, 25],⟨areaIndex (2,4,9),true,(146597/1000000)⟩⟩, ⟨.polynomial 28,[0, 2, 86, 66, 24],⟨areaIndex (2,8,9),true,(142909/1000000)⟩⟩,
    ⟨.polynomial 29,[87, 65, 0, 10, 46],⟨areaIndex (1,8,9),true,(12817/125000)⟩⟩, ⟨.polynomial 30,[88, 62, 85, 13, 44],⟨areaIndex (1,7,9),true,(144169/1000000)⟩⟩,
    ⟨.polynomial 31,[82, 61, 73, 69, 29],⟨areaIndex (4,7,9),true,(29567/250000)⟩⟩, ⟨.polynomial 32,[61, 104, 40],⟨areaIndex (0,4,5),false,(181157/250000)⟩⟩,
    ⟨.polynomial 33,[6, 101, 71],⟨areaIndex (0,4,8),true,(156691/500000)⟩⟩, ⟨.polynomial 34,[104, 103, 18],⟨areaIndex (0,1,8),true,(45329/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(45329/125000)⟩, ⟨areaIndex (0,4,8),true,(156691/500000)⟩, ⟨areaIndex (0,4,5),false,(181157/250000)⟩,
    ⟨areaIndex (4,7,9),true,(29567/250000)⟩, ⟨areaIndex (1,7,9),true,(144169/1000000)⟩, ⟨areaIndex (1,8,9),true,(12817/125000)⟩,
    ⟨areaIndex (2,8,9),true,(142909/1000000)⟩, ⟨areaIndex (2,4,9),true,(146597/1000000)⟩, ⟨areaIndex (0,4,9),true,(63691/500000)⟩,
    ⟨areaIndex (1,8,9),true,(11667/125000)⟩, ⟨areaIndex (2,8,9),true,(132959/1000000)⟩, ⟨areaIndex (3,7,8),true,(101591/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[15, 96, 84],⟨areaIndex (2,3,1),true,(296237/1000000)⟩⟩, ⟨.polynomial 36,[100, 93, 15],⟨areaIndex (2,4,6),true,(80719/250000)⟩⟩,
    ⟨.polynomial 37,[9, 8, 75],⟨areaIndex (2,4,8),true,(191253/500000)⟩⟩, ⟨.polynomial 38,[95, 32, 71],⟨areaIndex (2,6,8),true,(329769/1000000)⟩⟩,
    ⟨.polynomial 39,[87, 49, 15],⟨areaIndex (1,7,8),false,(106207/250000)⟩⟩, ⟨.polynomial 40,[88, 82, 9],⟨areaIndex (3,1,9),true,(330169/1000000)⟩⟩,
    ⟨.polynomial 41,[47, 79, 11],⟨areaIndex (4,1,9),false,(107567/200000)⟩⟩, ⟨.polynomial 42,[10, 80, 72],⟨areaIndex (4,7,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 43,[55],⟨areaIndex (3,4,5),true,(411739/1000000)⟩⟩, ⟨.polynomial 44,[56],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 45,[57],⟨areaIndex (3,4,6),true,(411739/1000000)⟩⟩, ⟨.polynomial 46,[44],⟨areaIndex (3,5,9),true,(302739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(302739/1000000)⟩, ⟨areaIndex (3,4,6),true,(411739/1000000)⟩, ⟨areaIndex (3,4,1),true,(411739/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(411739/1000000)⟩, ⟨areaIndex (4,7,8),true,(76067/250000)⟩, ⟨areaIndex (4,1,9),false,(107567/200000)⟩,
    ⟨areaIndex (3,1,9),true,(330169/1000000)⟩, ⟨areaIndex (1,7,8),false,(106207/250000)⟩, ⟨areaIndex (2,6,8),true,(329769/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(191253/500000)⟩, ⟨areaIndex (2,4,6),true,(80719/250000)⟩, ⟨areaIndex (2,3,1),true,(296237/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 47,[45],⟨areaIndex (3,6,9),true,(302739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[39, 14, 52, 51, 50, 49],⟨areaIndex (0,4,9),true,(26553/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[39, 11, 53, 52, 51, 50],⟨areaIndex (2,4,9),true,(150017/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,8, true⟩,[116, 70, 54, 53, 52, 51],⟨areaIndex (2,8,9),false,(135099/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[64, 61, 55, 54, 53, 52],⟨areaIndex (3,1,9),false,(300283/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[38, 93, 34, 56, 55, 54, 53],⟨areaIndex (5,1,9),true,(24899/200000)⟩⟩,
    ⟨.polynomial 48,[6, 89],⟨areaIndex (4,5,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 49,[13, 24],⟨areaIndex (4,1,9),true,(259623/1000000)⟩⟩,
    ⟨.polynomial 50,[7, 86],⟨areaIndex (4,6,9),true,(237443/1000000)⟩⟩, ⟨.polynomial 51,[7, 124, 94],⟨areaIndex (0,4,8),true,(63753/200000)⟩⟩,
    ⟨.polynomial 52,[79, 20, 118],⟨areaIndex (4,1,6),false,(7181/12500)⟩⟩, ⟨.polynomial 53,[8, 29, 96],⟨areaIndex (2,4,8),true,(192963/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(192963/500000)⟩, ⟨areaIndex (4,1,6),false,(7181/12500)⟩, ⟨areaIndex (0,4,8),true,(63753/200000)⟩,
    ⟨areaIndex (4,6,9),true,(237443/1000000)⟩, ⟨areaIndex (4,1,9),true,(259623/1000000)⟩, ⟨areaIndex (4,5,9),true,(237443/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(24899/200000)⟩, ⟨areaIndex (3,1,9),false,(300283/500000)⟩, ⟨areaIndex (2,8,9),false,(135099/500000)⟩,
    ⟨areaIndex (2,4,9),true,(150017/1000000)⟩, ⟨areaIndex (0,4,9),true,(26553/200000)⟩, ⟨areaIndex (3,6,9),true,(302739/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 54,[5, 97, 95],⟨areaIndex (4,5,8),true,(423443/1000000)⟩⟩, ⟨.polynomial 4,[5, 98, 30],⟨areaIndex (4,1,8),true,(455159/1000000)⟩⟩,
    ⟨.polynomial 55,[5, 99, 92],⟨areaIndex (4,6,8),true,(423443/1000000)⟩⟩, ⟨.polynomial 5,[26, 33, 128, 120, 78],⟨areaIndex (2,3,9),true,(11527/100000)⟩⟩,
    ⟨.polynomial 6,[127, 122, 4, 123, 85],⟨areaIndex (2,7,8),true,(43473/250000)⟩⟩, ⟨.polynomial 56,[141, 41, 138, 130, 87],⟨areaIndex (0,3,8),true,(27987/250000)⟩⟩,
    ⟨.polynomial 57,[142, 24, 139, 2, 88],⟨areaIndex (0,3,9),true,(122713/1000000)⟩⟩, ⟨.polynomial 9,[140, 118, 1, 21, 76],⟨areaIndex (0,3,4),true,(200081/1000000)⟩⟩,
    ⟨.polynomial 58,[141, 20, 1, 53, 15],⟨areaIndex (0,3,5),true,(86433/500000)⟩⟩, ⟨.polynomial 10,[32, 120, 134, 23, 78],⟨areaIndex (2,3,4),true,(781/4000)⟩⟩,
    ⟨.polynomial 59,[2, 107, 12, 120, 81],⟨areaIndex (0,4,9),true,(5809/40000)⟩⟩, ⟨.polynomial 12,[1, 27, 134, 122, 90],⟨areaIndex (3,4,7),true,(32817/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32817/250000)⟩, ⟨areaIndex (0,4,9),true,(5809/40000)⟩, ⟨areaIndex (2,3,4),true,(781/4000)⟩,
    ⟨areaIndex (0,3,5),true,(86433/500000)⟩, ⟨areaIndex (0,3,4),true,(200081/1000000)⟩, ⟨areaIndex (0,3,9),true,(122713/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(27987/250000)⟩, ⟨areaIndex (2,7,8),true,(43473/250000)⟩, ⟨areaIndex (2,3,9),true,(11527/100000)⟩,
    ⟨areaIndex (4,6,8),true,(423443/1000000)⟩, ⟨areaIndex (4,1,8),true,(455159/1000000)⟩, ⟨areaIndex (4,5,8),true,(423443/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 60,[0, 109, 122, 28, 83],⟨areaIndex (4,7,9),true,(60953/500000)⟩⟩, ⟨.polynomial 61,[113, 10, 12, 57, 78],⟨areaIndex (4,5,6),true,(41297/250000)⟩⟩,
    ⟨.polynomial 62,[5, 114, 145, 29, 40],⟨areaIndex (3,5,1),true,(36143/200000)⟩⟩, ⟨.polynomial 63,[150, 21, 146, 132, 99],⟨areaIndex (2,5,1),true,(140023/500000)⟩⟩,
    ⟨.polynomial 64,[147, 14, 40, 116, 104],⟨areaIndex (5,1,8),true,(4909/25000)⟩⟩, ⟨.polynomial 16,[137, 53, 135, 125, 99],⟨areaIndex (1,6,8),true,(37457/200000)⟩⟩,
    ⟨.polynomial 19,[2, 22, 135, 118, 99],⟨areaIndex (5,1,9),true,(17323/125000)⟩⟩, ⟨.polynomial 65,[153, 5, 149, 41, 97],⟨areaIndex (0,4,6),true,(120077/1000000)⟩⟩,
    ⟨.polynomial 65,[154, 6, 150, 42, 107],⟨areaIndex (2,5,6),true,(98803/1000000)⟩⟩, ⟨.polynomial 66,[155, 18, 1, 41, 101],⟨areaIndex (0,6,8),true,(122603/1000000)⟩⟩,
    ⟨.polynomial 67,[44, 130, 142, 35, 23],⟨areaIndex (2,3,6),true,(118923/1000000)⟩⟩, ⟨.polynomial 67,[45, 131, 143, 36, 82],⟨areaIndex (4,1,6),true,(67/320)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(67/320)⟩, ⟨areaIndex (2,3,6),true,(118923/1000000)⟩, ⟨areaIndex (0,6,8),true,(122603/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(98803/1000000)⟩, ⟨areaIndex (0,4,6),true,(120077/1000000)⟩, ⟨areaIndex (5,1,9),true,(17323/125000)⟩,
    ⟨areaIndex (1,6,8),true,(37457/200000)⟩, ⟨areaIndex (5,1,8),true,(4909/25000)⟩, ⟨areaIndex (2,5,1),true,(140023/500000)⟩,
    ⟨areaIndex (3,5,1),true,(36143/200000)⟩, ⟨areaIndex (4,5,6),true,(41297/250000)⟩, ⟨areaIndex (4,7,9),true,(60953/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 68,[37, 116, 128, 21, 92],⟨areaIndex (4,6,7),true,(172021/1000000)⟩⟩, ⟨.polynomial 69,[144, 117, 20, 119, 44],⟨areaIndex (2,6,7),true,(99143/1000000)⟩⟩,
    ⟨.polynomial 22,[151, 24, 144, 137, 105],⟨areaIndex (3,1,8),true,(362877/1000000)⟩⟩, ⟨.polynomial 23,[152, 43, 22, 138, 106],⟨areaIndex (3,7,8),true,(11813/100000)⟩⟩,
    ⟨.polynomial 25,[146, 123, 58, 11, 105],⟨areaIndex (1,8,9),true,(103317/1000000)⟩⟩, ⟨.polynomial 70,[28, 11, 26, 12, 94],⟨areaIndex (5,6,8),true,(221513/1000000)⟩⟩,
    ⟨.polynomial 71,[29, 122, 46, 0, 94],⟨areaIndex (5,7,8),true,(169307/1000000)⟩⟩, ⟨.polynomial 72,[29, 123, 47, 13, 95],⟨areaIndex (1,7,8),true,(157471/1000000)⟩⟩,
    ⟨.polynomial 27,[28, 129, 62, 142, 89],⟨areaIndex (2,4,9),true,(164163/1000000)⟩⟩, ⟨.polynomial 28,[0, 4, 150, 130, 50],⟨areaIndex (2,8,9),true,(75769/500000)⟩⟩,
    ⟨.polynomial 28,[1, 5, 151, 131, 42],⟨areaIndex (4,1,9),true,(301641/1000000)⟩⟩, ⟨.polynomial 29,[152, 130, 1, 16, 111],⟨areaIndex (1,8,9),true,(54033/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(54033/500000)⟩, ⟨areaIndex (4,1,9),true,(301641/1000000)⟩, ⟨areaIndex (2,8,9),true,(75769/500000)⟩,
    ⟨areaIndex (2,4,9),true,(164163/1000000)⟩, ⟨areaIndex (1,7,8),true,(157471/1000000)⟩, ⟨areaIndex (5,7,8),true,(169307/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(221513/1000000)⟩, ⟨areaIndex (1,8,9),true,(103317/1000000)⟩, ⟨areaIndex (3,7,8),true,(11813/100000)⟩,
    ⟨areaIndex (3,1,8),true,(362877/1000000)⟩, ⟨areaIndex (2,6,7),true,(99143/1000000)⟩, ⟨areaIndex (4,6,7),true,(172021/1000000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 73,[146, 126, 47, 133, 93],⟨areaIndex (4,6,9),true,(25163/100000)⟩⟩, ⟨.polynomial 33,[26, 164, 134],⟨areaIndex (0,4,8),true,(13249/40000)⟩⟩,
    ⟨.polynomial 34,[167, 16, 20],⟨areaIndex (0,1,8),true,(50361/125000)⟩⟩, ⟨.polynomial 35,[16, 159, 147],⟨areaIndex (2,3,1),true,(304923/1000000)⟩⟩,
    ⟨.polynomial 74,[121, 24, 107],⟨areaIndex (2,4,5),false,(55967/62500)⟩⟩, ⟨.polynomial 36,[164, 15, 16],⟨areaIndex (2,4,6),true,(91041/250000)⟩⟩,
    ⟨.polynomial 37,[9, 8, 139],⟨areaIndex (2,4,8),true,(408701/1000000)⟩⟩, ⟨.polynomial 75,[22, 163, 139],⟨areaIndex (2,5,1),true,(284803/1000000)⟩⟩,
    ⟨.polynomial 76,[164, 18, 138],⟨areaIndex (2,1,7),true,(285143/1000000)⟩⟩, ⟨.polynomial 38,[19, 40, 137],⟨areaIndex (2,6,8),true,(73207/200000)⟩⟩,
    ⟨.polynomial 77,[117, 19, 44],⟨areaIndex (3,4,1),true,(19431/40000)⟩⟩, ⟨.polynomial 78,[156, 19, 16],⟨areaIndex (3,5,8),true,(380437/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(380437/1000000)⟩, ⟨areaIndex (3,4,1),true,(19431/40000)⟩, ⟨areaIndex (2,6,8),true,(73207/200000)⟩,
    ⟨areaIndex (2,1,7),true,(285143/1000000)⟩, ⟨areaIndex (2,5,1),true,(284803/1000000)⟩, ⟨areaIndex (2,4,8),true,(408701/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(91041/250000)⟩, ⟨areaIndex (2,4,5),false,(55967/62500)⟩, ⟨areaIndex (2,3,1),true,(304923/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(50361/125000)⟩, ⟨areaIndex (0,4,8),true,(13249/40000)⟩, ⟨areaIndex (4,6,9),true,(25163/100000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 79,[0, 105, 143],⟨areaIndex (3,5,9),true,(40897/125000)⟩⟩, ⟨.polynomial 39,[156, 21, 17],⟨areaIndex (3,1,8),true,(368601/1000000)⟩⟩,
    ⟨.polynomial 39,[157, 119, 22],⟨areaIndex (1,7,8),false,(408289/1000000)⟩⟩, ⟨.polynomial 41,[16, 148, 15],⟨areaIndex (4,1,8),true,(502707/1000000)⟩⟩,
    ⟨.polynomial 41,[117, 149, 16],⟨areaIndex (4,1,9),false,(106461/200000)⟩⟩, ⟨.polynomial 80,[16, 150, 143],⟨areaIndex (4,6,8),true,(43763/100000)⟩⟩,
    ⟨.polynomial 42,[41, 151, 143],⟨areaIndex (4,7,8),true,(153953/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[45, 12, 118, 117, 116, 115],⟨areaIndex (2,4,9),true,(164713/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[139, 15, 133, 119, 118, 117, 116],⟨areaIndex (2,5,9),false,(791347/1000000)⟩⟩, ⟨.polynomial 48,[8, 152],⟨areaIndex (4,5,9),true,(50421/200000)⟩⟩,
    ⟨.polynomial 52,[139, 16, 178],⟨areaIndex (4,1,6),false,(66649/125000)⟩⟩, ⟨.polynomial 53,[3, 25, 156],⟨areaIndex (2,4,8),true,(409251/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(409251/1000000)⟩, ⟨areaIndex (4,1,6),false,(66649/125000)⟩, ⟨areaIndex (4,5,9),true,(50421/200000)⟩,
    ⟨areaIndex (2,5,9),false,(791347/1000000)⟩, ⟨areaIndex (2,4,9),true,(164713/1000000)⟩, ⟨areaIndex (4,7,8),true,(153953/500000)⟩,
    ⟨areaIndex (4,6,8),true,(43763/100000)⟩, ⟨areaIndex (4,1,9),false,(106461/200000)⟩, ⟨areaIndex (4,1,8),true,(502707/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(408289/1000000)⟩, ⟨areaIndex (3,1,8),true,(368601/1000000)⟩, ⟨areaIndex (3,5,9),true,(40897/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 54,[2, 157, 155],⟨areaIndex (4,5,8),true,(87621/200000)⟩⟩, ⟨.polynomial 6,[184, 179, 1, 16, 142],⟨areaIndex (2,7,8),true,(183001/1000000)⟩⟩,
    ⟨.polynomial 56,[198, 12, 195, 187, 144],⟨areaIndex (0,3,8),true,(117561/1000000)⟩⟩, ⟨.polynomial 9,[196, 174, 0, 16, 132],⟨areaIndex (0,3,4),true,(27233/125000)⟩⟩,
    ⟨.polynomial 10,[24, 175, 189, 17, 133],⟨areaIndex (2,3,4),true,(105139/500000)⟩⟩, ⟨.polynomial 81,[50, 37, 174, 15, 135],⟨areaIndex (3,1,7),true,(94519/1000000)⟩⟩,
    ⟨.polynomial 59,[2, 163, 28, 176, 137],⟨areaIndex (0,4,9),true,(15369/100000)⟩⟩, ⟨.polynomial 12,[2, 12, 190, 178, 146],⟨areaIndex (3,4,7),true,(139477/1000000)⟩⟩,
    ⟨.polynomial 82,[3, 165, 8, 178, 139],⟨areaIndex (2,4,9),true,(86703/500000)⟩⟩, ⟨.polynomial 60,[1, 166, 179, 14, 140],⟨areaIndex (4,7,9),true,(62611/500000)⟩⟩,
    ⟨.polynomial 61,[170, 16, 9, 46, 135],⟨areaIndex (4,5,6),true,(90287/500000)⟩⟩, ⟨.polynomial 14,[204, 171, 202, 24, 159],⟨areaIndex (3,5,1),true,(197293/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(197293/1000000)⟩, ⟨areaIndex (4,5,6),true,(90287/500000)⟩, ⟨areaIndex (4,7,9),true,(62611/500000)⟩,
    ⟨areaIndex (2,4,9),true,(86703/500000)⟩, ⟨areaIndex (3,4,7),true,(139477/1000000)⟩, ⟨areaIndex (0,4,9),true,(15369/100000)⟩,
    ⟨areaIndex (3,1,7),true,(94519/1000000)⟩, ⟨areaIndex (2,3,4),true,(105139/500000)⟩, ⟨areaIndex (0,3,4),true,(27233/125000)⟩,
    ⟨areaIndex (0,3,8),true,(117561/1000000)⟩, ⟨areaIndex (2,7,8),true,(183001/1000000)⟩, ⟨areaIndex (4,5,8),true,(87621/200000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 64,[203, 20, 33, 172, 160],⟨areaIndex (5,1,8),true,(108571/500000)⟩⟩, ⟨.polynomial 16,[193, 23, 191, 181, 155],⟨areaIndex (1,6,8),true,(96449/500000)⟩⟩,
    ⟨.polynomial 19,[30, 39, 191, 174, 155],⟨areaIndex (5,1,9),true,(30383/200000)⟩⟩, ⟨.polynomial 65,[209, 4, 205, 33, 153],⟨areaIndex (0,4,6),true,(6701/50000)⟩⟩,
    ⟨.polynomial 65,[210, 5, 206, 34, 163],⟨areaIndex (2,5,6),true,(27569/250000)⟩⟩, ⟨.polynomial 83,[211, 47, 207, 31, 155],⟨areaIndex (0,6,8),true,(144553/1000000)⟩⟩,
    ⟨.polynomial 84,[2, 186, 207, 91, 19],⟨areaIndex (0,3,6),true,(95191/1000000)⟩⟩, ⟨.polynomial 67,[37, 187, 199, 92, 20],⟨areaIndex (2,3,6),true,(135333/1000000)⟩⟩,
    ⟨.polynomial 67,[38, 188, 200, 93, 139],⟨areaIndex (4,1,6),true,(221143/1000000)⟩⟩, ⟨.polynomial 68,[94, 173, 185, 27, 149],⟨areaIndex (4,6,7),true,(174943/1000000)⟩⟩,
    ⟨.polynomial 69,[37, 174, 20, 176, 31],⟨areaIndex (2,6,7),true,(106633/1000000)⟩⟩, ⟨.polynomial 85,[45, 10, 44, 22, 148],⟨areaIndex (0,5,8),true,(338751/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(338751/1000000)⟩, ⟨areaIndex (2,6,7),true,(106633/1000000)⟩, ⟨areaIndex (4,6,7),true,(174943/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(221143/1000000)⟩, ⟨areaIndex (2,3,6),true,(135333/1000000)⟩, ⟨areaIndex (0,3,6),true,(95191/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(144553/1000000)⟩, ⟨areaIndex (2,5,6),true,(27569/250000)⟩, ⟨areaIndex (0,4,6),true,(6701/50000)⟩,
    ⟨areaIndex (5,1,9),true,(30383/200000)⟩, ⟨areaIndex (1,6,8),true,(96449/500000)⟩, ⟨areaIndex (5,1,8),true,(108571/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 86,[46, 48, 45, 181, 149],⟨areaIndex (0,8,9),true,(49949/500000)⟩⟩, ⟨.polynomial 22,[210, 33, 203, 196, 164],⟨areaIndex (3,1,8),true,(184839/500000)⟩⟩,
    ⟨.polynomial 23,[211, 31, 24, 197, 165],⟨areaIndex (3,7,8),true,(122559/1000000)⟩⟩, ⟨.polynomial 25,[205, 182, 53, 14, 164],⟨areaIndex (1,8,9),true,(108721/1000000)⟩⟩,
    ⟨.polynomial 87,[199, 183, 40, 185, 154],⟨areaIndex (3,8,9),true,(93183/1000000)⟩⟩, ⟨.polynomial 70,[28, 15, 35, 16, 154],⟨areaIndex (5,6,8),true,(244811/1000000)⟩⟩,
    ⟨.polynomial 88,[29, 58, 35, 17, 155],⟨areaIndex (5,7,8),true,(92619/500000)⟩⟩, ⟨.polynomial 89,[37, 186, 188, 1, 157],⟨areaIndex (6,8,9),true,(96433/1000000)⟩⟩,
    ⟨.polynomial 72,[40, 184, 37, 18, 156],⟨areaIndex (1,7,8),true,(168303/1000000)⟩⟩, ⟨.polynomial 28,[24, 5, 210, 190, 40],⟨areaIndex (2,8,9),true,(156667/1000000)⟩⟩,
    ⟨.polynomial 28,[25, 6, 211, 191, 102],⟨areaIndex (4,1,9),true,(308643/1000000)⟩⟩, ⟨.polynomial 29,[212, 190, 1, 20, 38],⟨areaIndex (1,8,9),true,(22327/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(22327/200000)⟩, ⟨areaIndex (4,1,9),true,(308643/1000000)⟩, ⟨areaIndex (2,8,9),true,(156667/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(168303/1000000)⟩, ⟨areaIndex (6,8,9),true,(96433/1000000)⟩, ⟨areaIndex (5,7,8),true,(92619/500000)⟩,
    ⟨areaIndex (5,6,8),true,(244811/1000000)⟩, ⟨areaIndex (3,8,9),true,(93183/1000000)⟩, ⟨areaIndex (1,8,9),true,(108721/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(122559/1000000)⟩, ⟨areaIndex (3,1,8),true,(184839/500000)⟩, ⟨areaIndex (0,8,9),true,(49949/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 90,[206, 191, 47, 193, 153],⟨areaIndex (4,5,9),true,(8349/31250)⟩⟩, ⟨.polynomial 73,[207, 5, 108, 194, 154],⟨areaIndex (4,6,9),true,(253813/1000000)⟩⟩,
    ⟨.polynomial 91,[19, 227, 206],⟨areaIndex (0,3,1),true,(281191/1000000)⟩⟩, ⟨.polynomial 33,[32, 14, 196],⟨areaIndex (0,4,8),true,(86647/250000)⟩⟩,
    ⟨.polynomial 34,[229, 22, 26],⟨areaIndex (0,1,8),true,(430451/1000000)⟩⟩, ⟨.polynomial 35,[21, 221, 209],⟨areaIndex (2,3,1),true,(321333/1000000)⟩⟩,
    ⟨.polynomial 74,[183, 58, 169],⟨areaIndex (2,4,5),false,(178143/200000)⟩⟩, ⟨.polynomial 36,[226, 20, 21],⟨areaIndex (2,4,6),true,(23411/62500)⟩⟩,
    ⟨.polynomial 37,[35, 10, 201],⟨areaIndex (2,4,8),true,(423073/1000000)⟩⟩, ⟨.polynomial 75,[28, 225, 201],⟨areaIndex (2,5,1),true,(74069/250000)⟩⟩,
    ⟨.polynomial 76,[226, 23, 200],⟨areaIndex (2,1,7),true,(292633/1000000)⟩⟩, ⟨.polynomial 38,[24, 45, 199],⟨areaIndex (2,6,8),true,(191317/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(191317/500000)⟩, ⟨areaIndex (2,1,7),true,(292633/1000000)⟩, ⟨areaIndex (2,5,1),true,(74069/250000)⟩,
    ⟨areaIndex (2,4,8),true,(423073/1000000)⟩, ⟨areaIndex (2,4,6),true,(23411/62500)⟩, ⟨areaIndex (2,4,5),false,(178143/200000)⟩,
    ⟨areaIndex (2,3,1),true,(321333/1000000)⟩, ⟨areaIndex (0,1,8),true,(430451/1000000)⟩, ⟨areaIndex (0,4,8),true,(86647/250000)⟩,
    ⟨areaIndex (0,3,1),true,(281191/1000000)⟩, ⟨areaIndex (4,6,9),true,(253813/1000000)⟩, ⟨areaIndex (4,5,9),true,(8349/31250)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 77,[179, 22, 56],⟨areaIndex (3,4,1),true,(135031/250000)⟩⟩, ⟨.polynomial 92,[219, 20, 206],⟨areaIndex (3,4,8),true,(279183/1000000)⟩⟩,
    ⟨.polynomial 78,[219, 23, 19],⟨areaIndex (3,5,8),true,(400797/1000000)⟩⟩, ⟨.polynomial 79,[0, 168, 206],⟨areaIndex (3,5,9),true,(21721/62500)⟩⟩,
    ⟨.polynomial 39,[46, 25, 19],⟨areaIndex (3,1,8),true,(385381/1000000)⟩⟩, ⟨.polynomial 39,[47, 182, 26],⟨areaIndex (1,7,8),false,(402341/1000000)⟩⟩,
    ⟨.polynomial 93,[218, 27, 206],⟨areaIndex (3,6,8),true,(308559/1000000)⟩⟩, ⟨.polynomial 94,[182, 54, 180],⟨areaIndex (5,1,8),false,(120107/250000)⟩⟩,
    ⟨.polynomial 95,[19, 213, 211],⟨areaIndex (4,5,8),true,(28323/62500)⟩⟩, ⟨.polynomial 41,[22, 214, 21],⟨areaIndex (4,1,8),true,(256639/500000)⟩⟩,
    ⟨.polynomial 41,[183, 215, 22],⟨areaIndex (4,1,9),false,(16523/31250)⟩⟩, ⟨.polynomial 80,[21, 216, 27],⟨areaIndex (4,6,8),true,(221623/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(221623/500000)⟩, ⟨areaIndex (4,1,9),false,(16523/31250)⟩, ⟨areaIndex (4,1,8),true,(256639/500000)⟩,
    ⟨areaIndex (4,5,8),true,(28323/62500)⟩, ⟨areaIndex (5,1,8),false,(120107/250000)⟩, ⟨areaIndex (3,6,8),true,(308559/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(402341/1000000)⟩, ⟨areaIndex (3,1,8),true,(385381/1000000)⟩, ⟨areaIndex (3,5,9),true,(21721/62500)⟩,
    ⟨areaIndex (3,5,8),true,(400797/1000000)⟩, ⟨areaIndex (3,4,8),true,(279183/1000000)⟩, ⟨areaIndex (3,4,1),true,(135031/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 42,[50, 217, 209],⟨areaIndex (4,7,8),true,(155611/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[57, 21, 184, 183, 182, 181],⟨areaIndex (0,4,9),true,(153941/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[205, 19, 199, 185, 184, 183, 182],⟨areaIndex (2,5,9),false,(15801/20000)⟩⟩, ⟨.polynomial 51,[1, 38, 220],⟨areaIndex (0,4,8),true,(346839/1000000)⟩⟩,
    ⟨.polynomial 52,[205, 20, 244],⟨areaIndex (4,1,6),false,(26139/50000)⟩⟩, ⟨.polynomial 96,[200, 245, 17],⟨areaIndex (1,6,8),false,(451551/1000000)⟩⟩,
    ⟨.polynomial 6,[249, 244, 21, 19, 207],⟨areaIndex (2,7,8),true,(190181/1000000)⟩⟩, ⟨.polynomial 56,[263, 14, 28, 252, 209],⟨areaIndex (0,3,8),true,(24201/200000)⟩⟩,
    ⟨.polynomial 9,[29, 18, 0, 19, 197],⟨areaIndex (0,3,4),true,(58063/250000)⟩⟩, ⟨.polynomial 10,[27, 19, 254, 20, 198],⟨areaIndex (2,3,4),true,(9037/40000)⟩⟩,
    ⟨.polynomial 81,[58, 43, 239, 17, 200],⟨areaIndex (3,1,7),true,(101983/1000000)⟩⟩, ⟨.polynomial 59,[2, 228, 7, 241, 202],⟨areaIndex (0,4,9),true,(20261/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(20261/125000)⟩, ⟨areaIndex (3,1,7),true,(101983/1000000)⟩, ⟨areaIndex (2,3,4),true,(9037/40000)⟩,
    ⟨areaIndex (0,3,4),true,(58063/250000)⟩, ⟨areaIndex (0,3,8),true,(24201/200000)⟩, ⟨areaIndex (2,7,8),true,(190181/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(451551/1000000)⟩, ⟨areaIndex (4,1,6),false,(26139/50000)⟩, ⟨areaIndex (0,4,8),true,(346839/1000000)⟩,
    ⟨areaIndex (2,5,9),false,(15801/20000)⟩, ⟨areaIndex (0,4,9),true,(153941/1000000)⟩, ⟨areaIndex (4,7,8),true,(155611/500000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 12,[2, 11, 255, 22, 211],⟨areaIndex (3,4,7),true,(4627/31250)⟩⟩, ⟨.polynomial 82,[3, 230, 28, 243, 204],⟨areaIndex (2,4,9),true,(36331/200000)⟩⟩,
    ⟨.polynomial 60,[1, 231, 244, 13, 205],⟨areaIndex (4,7,9),true,(64277/500000)⟩⟩, ⟨.polynomial 61,[235, 15, 18, 54, 200],⟨areaIndex (4,5,6),true,(96429/500000)⟩⟩,
    ⟨.polynomial 97,[267, 19, 52, 236, 20],⟨areaIndex (0,4,5),true,(328743/1000000)⟩⟩, ⟨.polynomial 14,[38, 237, 268, 28, 225],⟨areaIndex (3,5,1),true,(216069/1000000)⟩⟩,
    ⟨.polynomial 64,[269, 20, 37, 238, 226],⟨areaIndex (5,1,8),true,(111939/500000)⟩⟩, ⟨.polynomial 98,[33, 247, 259, 1, 221],⟨areaIndex (5,1,6),true,(5813/62500)⟩⟩,
    ⟨.polynomial 19,[34, 45, 257, 240, 221],⟨areaIndex (5,1,9),true,(2461/15625)⟩⟩, ⟨.polynomial 65,[275, 5, 271, 37, 219],⟨areaIndex (0,4,6),true,(34901/250000)⟩⟩,
    ⟨.polynomial 65,[276, 6, 272, 38, 229],⟨areaIndex (2,5,6),true,(11487/100000)⟩⟩, ⟨.polynomial 83,[277, 53, 273, 35, 221],⟨areaIndex (0,6,8),true,(2412/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(2412/15625)⟩, ⟨areaIndex (2,5,6),true,(11487/100000)⟩, ⟨areaIndex (0,4,6),true,(34901/250000)⟩,
    ⟨areaIndex (5,1,9),true,(2461/15625)⟩, ⟨areaIndex (5,1,6),true,(5813/62500)⟩, ⟨areaIndex (5,1,8),true,(111939/500000)⟩,
    ⟨areaIndex (3,5,1),true,(216069/1000000)⟩, ⟨areaIndex (0,4,5),true,(328743/1000000)⟩, ⟨areaIndex (4,5,6),true,(96429/500000)⟩,
    ⟨areaIndex (4,7,9),true,(64277/500000)⟩, ⟨areaIndex (2,4,9),true,(36331/200000)⟩, ⟨areaIndex (3,4,7),true,(4627/31250)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 84,[2, 252, 273, 157, 19],⟨areaIndex (0,3,6),true,(98081/1000000)⟩⟩, ⟨.polynomial 67,[41, 253, 265, 158, 204],⟨areaIndex (4,1,6),true,(22411/100000)⟩⟩,
    ⟨.polynomial 99,[266, 31, 38, 254, 20],⟨areaIndex (2,3,6),true,(28471/200000)⟩⟩, ⟨.polynomial 99,[267, 32, 39, 255, 206],⟨areaIndex (1,6,8),true,(196999/1000000)⟩⟩,
    ⟨.polynomial 68,[161, 240, 252, 28, 216],⟨areaIndex (4,6,7),true,(1761/10000)⟩⟩, ⟨.polynomial 69,[42, 241, 22, 243, 35],⟨areaIndex (2,6,7),true,(111601/1000000)⟩⟩,
    ⟨.polynomial 85,[26, 11, 49, 33, 215],⟨areaIndex (0,5,8),true,(185933/500000)⟩⟩, ⟨.polynomial 86,[27, 55, 50, 248, 216],⟨areaIndex (0,8,9),true,(53691/500000)⟩⟩,
    ⟨.polynomial 23,[277, 31, 25, 42, 231],⟨areaIndex (3,7,8),true,(15771/125000)⟩⟩, ⟨.polynomial 100,[48, 14, 271, 36, 218],⟨areaIndex (2,5,8),true,(69749/125000)⟩⟩,
    ⟨.polynomial 87,[44, 249, 43, 251, 220],⟨areaIndex (3,8,9),true,(48043/500000)⟩⟩, ⟨.polynomial 70,[38, 7, 35, 16, 220],⟨areaIndex (5,6,8),true,(257041/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(257041/1000000)⟩, ⟨areaIndex (3,8,9),true,(48043/500000)⟩, ⟨areaIndex (2,5,8),true,(69749/125000)⟩,
    ⟨areaIndex (3,7,8),true,(15771/125000)⟩, ⟨areaIndex (0,8,9),true,(53691/500000)⟩, ⟨areaIndex (0,5,8),true,(185933/500000)⟩,
    ⟨areaIndex (2,6,7),true,(111601/1000000)⟩, ⟨areaIndex (4,6,7),true,(1761/10000)⟩, ⟨areaIndex (1,6,8),true,(196999/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(28471/200000)⟩, ⟨areaIndex (4,1,6),true,(22411/100000)⟩, ⟨areaIndex (0,3,6),true,(98081/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 88,[39, 63, 35, 17, 221],⟨areaIndex (5,7,8),true,(99503/500000)⟩⟩, ⟨.polynomial 89,[37, 252, 254, 1, 223],⟨areaIndex (6,8,9),true,(19791/200000)⟩⟩,
    ⟨.polynomial 72,[40, 250, 37, 10, 222],⟨areaIndex (1,7,8),true,(1729/10000)⟩⟩, ⟨.polynomial 28,[25, 63, 276, 256, 40],⟨areaIndex (2,8,9),true,(80211/500000)⟩⟩,
    ⟨.polynomial 28,[26, 64, 277, 257, 168],⟨areaIndex (4,1,9),true,(313921/1000000)⟩⟩, ⟨.polynomial 29,[278, 256, 1, 20, 38],⟨areaIndex (1,8,9),true,(4547/40000)⟩⟩,
    ⟨.polynomial 90,[272, 257, 50, 259, 219],⟨areaIndex (4,5,9),true,(140057/500000)⟩⟩, ⟨.polynomial 73,[273, 5, 174, 260, 220],⟨areaIndex (4,6,9),true,(31927/125000)⟩⟩,
    ⟨.polynomial 91,[19, 293, 272],⟨areaIndex (0,3,1),true,(284081/1000000)⟩⟩, ⟨.polynomial 101,[23, 294, 19],⟨areaIndex (0,4,1),true,(228357/500000)⟩⟩,
    ⟨.polynomial 33,[34, 14, 263],⟨areaIndex (0,4,8),true,(36247/100000)⟩⟩, ⟨.polynomial 102,[297, 296, 27],⟨areaIndex (0,5,1),true,(8719/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(8719/31250)⟩, ⟨areaIndex (0,4,8),true,(36247/100000)⟩, ⟨areaIndex (0,4,1),true,(228357/500000)⟩,
    ⟨areaIndex (0,3,1),true,(284081/1000000)⟩, ⟨areaIndex (4,6,9),true,(31927/125000)⟩, ⟨areaIndex (4,5,9),true,(140057/500000)⟩,
    ⟨areaIndex (1,8,9),true,(4547/40000)⟩, ⟨areaIndex (4,1,9),true,(313921/1000000)⟩, ⟨areaIndex (2,8,9),true,(80211/500000)⟩,
    ⟨areaIndex (1,7,8),true,(1729/10000)⟩, ⟨areaIndex (6,8,9),true,(19791/200000)⟩, ⟨areaIndex (5,7,8),true,(99503/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 34,[297, 24, 20],⟨areaIndex (0,1,8),true,(444367/1000000)⟩⟩, ⟨.polynomial 35,[22, 289, 277],⟨areaIndex (2,3,1),true,(65671/200000)⟩⟩,
    ⟨.polynomial 74,[251, 64, 237],⟨areaIndex (2,4,5),false,(439621/500000)⟩⟩, ⟨.polynomial 36,[294, 21, 22],⟨areaIndex (2,4,6),true,(380701/1000000)⟩⟩,
    ⟨.polynomial 37,[38, 12, 269],⟨areaIndex (2,4,8),true,(435077/1000000)⟩⟩, ⟨.polynomial 75,[30, 293, 33],⟨areaIndex (2,5,1),true,(150439/500000)⟩⟩,
    ⟨.polynomial 76,[294, 24, 268],⟨areaIndex (2,1,7),true,(297601/1000000)⟩⟩, ⟨.polynomial 38,[25, 48, 267],⟨areaIndex (2,6,8),true,(197391/500000)⟩⟩,
    ⟨.polynomial 103,[247, 65, 59],⟨areaIndex (3,4,5),true,(65213/125000)⟩⟩, ⟨.polynomial 77,[248, 64, 59],⟨areaIndex (3,4,1),true,(283199/500000)⟩⟩,
    ⟨.polynomial 104,[249, 63, 58],⟨areaIndex (3,4,6),true,(52443/125000)⟩⟩, ⟨.polynomial 92,[289, 24, 276],⟨areaIndex (3,4,8),true,(141043/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(141043/500000)⟩, ⟨areaIndex (3,4,6),true,(52443/125000)⟩, ⟨areaIndex (3,4,1),true,(283199/500000)⟩,
    ⟨areaIndex (3,4,5),true,(65213/125000)⟩, ⟨areaIndex (2,6,8),true,(197391/500000)⟩, ⟨areaIndex (2,1,7),true,(297601/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(150439/500000)⟩, ⟨areaIndex (2,4,8),true,(435077/1000000)⟩, ⟨areaIndex (2,4,6),true,(380701/1000000)⟩,
    ⟨areaIndex (2,4,5),false,(439621/500000)⟩, ⟨areaIndex (2,3,1),true,(65671/200000)⟩, ⟨areaIndex (0,1,8),true,(444367/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 78,[289, 27, 23],⟨areaIndex (3,5,8),true,(209087/500000)⟩⟩, ⟨.polynomial 79,[0, 238, 276],⟨areaIndex (3,5,9),true,(364913/1000000)⟩⟩,
    ⟨.polynomial 39,[51, 29, 23],⟨areaIndex (3,1,8),true,(401051/1000000)⟩⟩, ⟨.polynomial 39,[52, 252, 30],⟨areaIndex (1,7,8),false,(97817/250000)⟩⟩,
    ⟨.polynomial 93,[288, 31, 276],⟨areaIndex (3,6,8),true,(39021/125000)⟩⟩, ⟨.polynomial 94,[252, 68, 250],⟨areaIndex (5,1,8),false,(93073/200000)⟩⟩,
    ⟨.polynomial 95,[23, 283, 281],⟨areaIndex (4,5,8),true,(233057/500000)⟩⟩, ⟨.polynomial 41,[26, 284, 25],⟨areaIndex (4,1,8),true,(130149/250000)⟩⟩,
    ⟨.polynomial 41,[253, 285, 26],⟨areaIndex (4,1,9),false,(65837/125000)⟩⟩, ⟨.polynomial 80,[25, 286, 31],⟨areaIndex (4,6,8),true,(447371/1000000)⟩⟩,
    ⟨.polynomial 42,[55, 287, 279],⟨areaIndex (4,7,8),true,(157277/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[62, 24, 254, 253, 252, 251],⟨areaIndex (0,4,9),true,(40549/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(40549/250000)⟩, ⟨areaIndex (4,7,8),true,(157277/500000)⟩, ⟨areaIndex (4,6,8),true,(447371/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(65837/125000)⟩, ⟨areaIndex (4,1,8),true,(130149/250000)⟩, ⟨areaIndex (4,5,8),true,(233057/500000)⟩,
    ⟨areaIndex (5,1,8),false,(93073/200000)⟩, ⟨areaIndex (3,6,8),true,(39021/125000)⟩, ⟨areaIndex (1,7,8),false,(97817/250000)⟩,
    ⟨areaIndex (3,1,8),true,(401051/1000000)⟩, ⟨areaIndex (3,5,9),true,(364913/1000000)⟩, ⟨areaIndex (3,5,8),true,(209087/500000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[275, 21, 269, 255, 254, 253, 252],⟨areaIndex (2,5,9),false,(786921/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[55, 293, 54, 256, 255, 254, 253],⟨areaIndex (5,1,9),true,(81129/500000)⟩⟩,
    ⟨.polynomial 51,[2, 42, 291],⟨areaIndex (0,4,8),true,(181289/500000)⟩⟩, ⟨.polynomial 52,[23, 315, 49],⟨areaIndex (2,4,1),true,(697811/1000000)⟩⟩,
    ⟨.polynomial 52,[277, 24, 316],⟨areaIndex (4,1,6),false,(103331/200000)⟩⟩, ⟨.polynomial 96,[272, 317, 21],⟨areaIndex (1,6,8),false,(439403/1000000)⟩⟩,
    ⟨.polynomial 105,[61, 327, 32, 328, 284],⟨areaIndex (0,4,6),true,(28977/200000)⟩⟩, ⟨.polynomial 6,[322, 317, 26, 24, 280],⟨areaIndex (2,7,8),true,(19591/100000)⟩⟩,
    ⟨.polynomial 56,[336, 17, 35, 325, 282],⟨areaIndex (0,3,8),true,(62187/500000)⟩⟩, ⟨.polynomial 9,[36, 21, 0, 23, 270],⟨areaIndex (0,3,4),true,(243099/1000000)⟩⟩,
    ⟨.polynomial 106,[37, 21, 1, 64, 271],⟨areaIndex (0,3,5),true,(23517/100000)⟩⟩, ⟨.polynomial 10,[33, 23, 328, 25, 272],⟨areaIndex (2,3,4),true,(117287/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(117287/500000)⟩, ⟨areaIndex (0,3,5),true,(23517/100000)⟩, ⟨areaIndex (0,3,4),true,(243099/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(62187/500000)⟩, ⟨areaIndex (2,7,8),true,(19591/100000)⟩, ⟨areaIndex (0,4,6),true,(28977/200000)⟩,
    ⟨areaIndex (1,6,8),false,(439403/1000000)⟩, ⟨areaIndex (4,1,6),false,(103331/200000)⟩, ⟨areaIndex (2,4,1),true,(697811/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(181289/500000)⟩, ⟨areaIndex (5,1,9),true,(81129/500000)⟩, ⟨areaIndex (2,5,9),false,(786921/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 107,[34, 23, 329, 66, 273],⟨areaIndex (2,3,5),true,(50823/200000)⟩⟩, ⟨.polynomial 81,[67, 52, 314, 22, 275],⟨areaIndex (3,1,7),true,(54847/500000)⟩⟩,
    ⟨.polynomial 59,[4, 303, 11, 316, 277],⟨areaIndex (0,4,9),true,(169529/1000000)⟩⟩, ⟨.polynomial 12,[3, 16, 330, 27, 286],⟨areaIndex (3,4,7),true,(153821/1000000)⟩⟩,
    ⟨.polynomial 82,[4, 305, 35, 318, 279],⟨areaIndex (2,4,9),true,(37487/200000)⟩⟩, ⟨.polynomial 60,[1, 306, 319, 18, 280],⟨areaIndex (4,7,9),true,(65549/500000)⟩⟩,
    ⟨.polynomial 61,[310, 20, 23, 64, 275],⟨areaIndex (4,5,6),true,(199171/1000000)⟩⟩, ⟨.polynomial 62,[8, 311, 43, 34, 237],⟨areaIndex (3,5,1),true,(231057/1000000)⟩⟩,
    ⟨.polynomial 97,[44, 25, 61, 312, 26],⟨areaIndex (0,4,5),true,(353771/1000000)⟩⟩, ⟨.polynomial 108,[8, 56, 59, 322, 283],⟨areaIndex (2,5,7),true,(174099/1000000)⟩⟩,
    ⟨.polynomial 64,[46, 26, 45, 314, 302],⟨areaIndex (5,1,8),true,(113979/500000)⟩⟩, ⟨.polynomial 15,[19, 323, 335, 37, 297],⟨areaIndex (4,1,6),true,(229497/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(229497/1000000)⟩, ⟨areaIndex (5,1,8),true,(113979/500000)⟩, ⟨areaIndex (2,5,7),true,(174099/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(353771/1000000)⟩, ⟨areaIndex (3,5,1),true,(231057/1000000)⟩, ⟨areaIndex (4,5,6),true,(199171/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(65549/500000)⟩, ⟨areaIndex (2,4,9),true,(37487/200000)⟩, ⟨areaIndex (3,4,7),true,(153821/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(169529/1000000)⟩, ⟨areaIndex (3,1,7),true,(54847/500000)⟩, ⟨areaIndex (2,3,5),true,(50823/200000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 98,[42, 324, 336, 4, 298],⟨areaIndex (5,1,6),true,(24141/250000)⟩⟩, ⟨.polynomial 65,[351, 6, 347, 45, 304],⟨areaIndex (2,5,6),true,(29347/250000)⟩⟩,
    ⟨.polynomial 83,[352, 62, 348, 42, 296],⟨areaIndex (0,6,8),true,(80183/500000)⟩⟩, ⟨.polynomial 84,[20, 327, 348, 40, 22],⟨areaIndex (0,3,6),true,(101599/1000000)⟩⟩,
    ⟨.polynomial 99,[340, 35, 44, 328, 22],⟨areaIndex (2,3,6),true,(74813/500000)⟩⟩, ⟨.polynomial 99,[341, 36, 45, 329, 280],⟨areaIndex (1,6,8),true,(20149/100000)⟩⟩,
    ⟨.polynomial 68,[43, 314, 326, 32, 290],⟨areaIndex (4,6,7),true,(178557/1000000)⟩⟩, ⟨.polynomial 69,[48, 315, 23, 317, 39],⟨areaIndex (2,6,7),true,(58651/500000)⟩⟩,
    ⟨.polynomial 85,[29, 9, 55, 37, 289],⟨areaIndex (0,5,8),true,(395131/1000000)⟩⟩, ⟨.polynomial 86,[30, 63, 56, 322, 290],⟨areaIndex (0,8,9),true,(112551/1000000)⟩⟩,
    ⟨.polynomial 23,[351, 35, 26, 46, 305],⟨areaIndex (3,7,8),true,(129979/1000000)⟩⟩, ⟨.polynomial 87,[47, 322, 46, 324, 293],⟨areaIndex (3,8,9),true,(98951/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(98951/1000000)⟩, ⟨areaIndex (3,7,8),true,(129979/1000000)⟩, ⟨areaIndex (0,8,9),true,(112551/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(395131/1000000)⟩, ⟨areaIndex (2,6,7),true,(58651/500000)⟩, ⟨areaIndex (4,6,7),true,(178557/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(20149/100000)⟩, ⟨areaIndex (2,3,6),true,(74813/500000)⟩, ⟨areaIndex (0,3,6),true,(101599/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(80183/500000)⟩, ⟨areaIndex (2,5,6),true,(29347/250000)⟩, ⟨areaIndex (5,1,6),true,(24141/250000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 70,[41, 6, 38, 13, 293],⟨areaIndex (5,6,8),true,(267121/1000000)⟩⟩, ⟨.polynomial 88,[42, 70, 38, 14, 294],⟨areaIndex (5,7,8),true,(103833/500000)⟩⟩,
    ⟨.polynomial 89,[40, 325, 327, 1, 296],⟨areaIndex (6,8,9),true,(50481/500000)⟩⟩, ⟨.polynomial 72,[43, 323, 40, 9, 295],⟨areaIndex (1,7,8),true,(177259/1000000)⟩⟩,
    ⟨.polynomial 28,[23, 70, 349, 329, 43],⟨areaIndex (2,8,9),true,(81497/500000)⟩⟩, ⟨.polynomial 28,[24, 71, 350, 330, 241],⟨areaIndex (4,1,9),true,(12709/40000)⟩⟩,
    ⟨.polynomial 29,[351, 329, 1, 40, 41],⟨areaIndex (1,8,9),true,(57813/500000)⟩⟩, ⟨.polynomial 90,[345, 330, 53, 332, 292],⟨areaIndex (4,5,9),true,(291163/1000000)⟩⟩,
    ⟨.polynomial 73,[346, 5, 247, 333, 293],⟨areaIndex (4,6,9),true,(256693/1000000)⟩⟩, ⟨.polynomial 91,[17, 366, 345],⟨areaIndex (0,3,1),true,(287599/1000000)⟩⟩,
    ⟨.polynomial 32,[326, 70, 305],⟨areaIndex (0,4,5),false,(36231/50000)⟩⟩, ⟨.polynomial 101,[40, 368, 23],⟨areaIndex (0,4,1),true,(233691/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(233691/500000)⟩, ⟨areaIndex (0,4,5),false,(36231/50000)⟩, ⟨areaIndex (0,3,1),true,(287599/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(256693/1000000)⟩, ⟨areaIndex (4,5,9),true,(291163/1000000)⟩, ⟨areaIndex (1,8,9),true,(57813/500000)⟩,
    ⟨areaIndex (4,1,9),true,(12709/40000)⟩, ⟨areaIndex (2,8,9),true,(81497/500000)⟩, ⟨areaIndex (1,7,8),true,(177259/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(50481/500000)⟩, ⟨areaIndex (5,7,8),true,(103833/500000)⟩, ⟨areaIndex (5,6,8),true,(267121/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 33,[33, 14, 337],⟨areaIndex (0,4,8),true,(9377/25000)⟩⟩, ⟨.polynomial 102,[371, 370, 24],⟨areaIndex (0,5,1),true,(70641/250000)⟩⟩,
    ⟨.polynomial 34,[371, 23, 20],⟨areaIndex (0,1,8),true,(56857/125000)⟩⟩, ⟨.polynomial 35,[22, 363, 351],⟨areaIndex (2,3,1),true,(167813/500000)⟩⟩,
    ⟨.polynomial 74,[325, 70, 311],⟨areaIndex (2,4,5),false,(10933/12500)⟩⟩, ⟨.polynomial 36,[368, 21, 22],⟨areaIndex (2,4,6),true,(388859/1000000)⟩⟩,
    ⟨.polynomial 37,[37, 13, 343],⟨areaIndex (2,4,8),true,(443429/1000000)⟩⟩, ⟨.polynomial 75,[29, 367, 30],⟨areaIndex (2,5,1),true,(38369/125000)⟩⟩,
    ⟨.polynomial 109,[34, 48, 18],⟨areaIndex (2,5,8),true,(23107/40000)⟩⟩, ⟨.polynomial 76,[369, 25, 343],⟨areaIndex (2,1,7),true,(151651/500000)⟩⟩,
    ⟨.polynomial 38,[26, 50, 342],⟨areaIndex (2,6,8),true,(101553/250000)⟩⟩, ⟨.polynomial 103,[322, 70, 64],⟨areaIndex (3,4,5),true,(552027/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(552027/1000000)⟩, ⟨areaIndex (2,6,8),true,(101553/250000)⟩, ⟨areaIndex (2,1,7),true,(151651/500000)⟩,
    ⟨areaIndex (2,5,8),true,(23107/40000)⟩, ⟨areaIndex (2,5,1),true,(38369/125000)⟩, ⟨areaIndex (2,4,8),true,(443429/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(388859/1000000)⟩, ⟨areaIndex (2,4,5),false,(10933/12500)⟩, ⟨areaIndex (2,3,1),true,(167813/500000)⟩,
    ⟨areaIndex (0,1,8),true,(56857/125000)⟩, ⟨areaIndex (0,5,1),true,(70641/250000)⟩, ⟨areaIndex (0,4,8),true,(9377/25000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 77,[323, 69, 64],⟨areaIndex (3,4,1),true,(294693/500000)⟩⟩, ⟨.polynomial 104,[324, 68, 63],⟨areaIndex (3,4,6),true,(213639/500000)⟩⟩,
    ⟨.polynomial 92,[364, 26, 351],⟨areaIndex (3,4,8),true,(284951/1000000)⟩⟩, ⟨.polynomial 78,[364, 28, 25],⟨areaIndex (3,5,8),true,(86129/200000)⟩⟩,
    ⟨.polynomial 79,[0, 313, 351],⟨areaIndex (3,5,9),true,(47173/125000)⟩⟩, ⟨.polynomial 39,[51, 30, 25],⟨areaIndex (3,1,8),true,(104233/250000)⟩⟩,
    ⟨.polynomial 39,[52, 327, 31],⟨areaIndex (1,7,8),false,(189873/500000)⟩⟩, ⟨.polynomial 93,[363, 32, 351],⟨areaIndex (3,6,8),true,(315979/1000000)⟩⟩,
    ⟨.polynomial 94,[327, 73, 325],⟨areaIndex (5,1,8),false,(452419/1000000)⟩⟩, ⟨.polynomial 95,[25, 358, 356],⟨areaIndex (4,5,8),true,(477163/1000000)⟩⟩,
    ⟨.polynomial 41,[28, 359, 27],⟨areaIndex (4,1,8),true,(526351/1000000)⟩⟩, ⟨.polynomial 41,[328, 360, 28],⟨areaIndex (4,1,9),false,(104949/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(104949/200000)⟩, ⟨areaIndex (4,1,8),true,(526351/1000000)⟩, ⟨areaIndex (4,5,8),true,(477163/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(452419/1000000)⟩, ⟨areaIndex (3,6,8),true,(315979/1000000)⟩, ⟨areaIndex (1,7,8),false,(189873/500000)⟩,
    ⟨areaIndex (3,1,8),true,(104233/250000)⟩, ⟨areaIndex (3,5,9),true,(47173/125000)⟩, ⟨areaIndex (3,5,8),true,(86129/200000)⟩,
    ⟨areaIndex (3,4,8),true,(284951/1000000)⟩, ⟨areaIndex (3,4,6),true,(213639/500000)⟩, ⟨areaIndex (3,4,1),true,(294693/500000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 80,[27, 361, 33],⟨areaIndex (4,6,8),true,(90131/200000)⟩⟩, ⟨.polynomial 42,[55, 362, 354],⟨areaIndex (4,7,8),true,(158549/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, false⟩,[349, 21, 343, 329, 328, 327, 326],⟨areaIndex (2,5,9),false,(392833/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,1, false⟩,[55, 367, 52, 330, 329, 328, 327],⟨areaIndex (5,1,9),true,(83729/500000)⟩⟩,
    ⟨.polynomial 52,[22, 388, 52],⟨areaIndex (2,4,1),true,(177839/250000)⟩⟩, ⟨.polynomial 52,[350, 23, 389],⟨areaIndex (4,1,6),false,(508497/1000000)⟩⟩,
    ⟨.polynomial 96,[390, 19, 48],⟨areaIndex (2,1,8),true,(350351/500000)⟩⟩, ⟨.polynomial 96,[346, 391, 20],⟨areaIndex (1,6,8),false,(427973/1000000)⟩⟩,
    ⟨.polynomial 105,[59, 401, 32, 402, 358],⟨areaIndex (0,4,6),true,(151469/1000000)⟩⟩, ⟨.polynomial 6,[396, 2, 26, 23, 354],⟨areaIndex (2,7,8),true,(100801/500000)⟩⟩,
    ⟨.polynomial 56,[410, 16, 36, 399, 356],⟨areaIndex (0,3,8),true,(15987/125000)⟩⟩, ⟨.polynomial 9,[37, 20, 0, 22, 344],⟨areaIndex (0,3,4),true,(253999/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(253999/1000000)⟩, ⟨areaIndex (0,3,8),true,(15987/125000)⟩, ⟨areaIndex (2,7,8),true,(100801/500000)⟩,
    ⟨areaIndex (0,4,6),true,(151469/1000000)⟩, ⟨areaIndex (1,6,8),false,(427973/1000000)⟩, ⟨areaIndex (2,1,8),true,(350351/500000)⟩,
    ⟨areaIndex (4,1,6),false,(508497/1000000)⟩, ⟨areaIndex (2,4,1),true,(177839/250000)⟩, ⟨areaIndex (5,1,9),true,(83729/500000)⟩,
    ⟨areaIndex (2,5,9),false,(392833/500000)⟩, ⟨areaIndex (4,7,8),true,(158549/500000)⟩, ⟨areaIndex (4,6,8),true,(90131/200000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 106,[38, 20, 1, 64, 345],⟨areaIndex (0,3,5),true,(123829/500000)⟩⟩, ⟨.polynomial 10,[33, 22, 402, 24, 346],⟨areaIndex (2,3,4),true,(242889/1000000)⟩⟩,
    ⟨.polynomial 107,[34, 22, 403, 66, 347],⟨areaIndex (2,3,5),true,(4188/15625)⟩⟩, ⟨.polynomial 81,[67, 52, 388, 21, 349],⟨areaIndex (3,1,7),true,(116913/1000000)⟩⟩,
    ⟨.polynomial 59,[4, 377, 39, 390, 351],⟨areaIndex (0,4,9),true,(176079/1000000)⟩⟩, ⟨.polynomial 12,[3, 15, 404, 26, 360],⟨areaIndex (3,4,7),true,(39801/250000)⟩⟩,
    ⟨.polynomial 82,[4, 379, 35, 392, 353],⟨areaIndex (2,4,9),true,(192101/1000000)⟩⟩, ⟨.polynomial 60,[1, 380, 393, 17, 354],⟨areaIndex (4,7,9),true,(133317/1000000)⟩⟩,
    ⟨.polynomial 61,[384, 19, 22, 68, 349],⟨areaIndex (4,5,6),true,(206469/1000000)⟩⟩, ⟨.polynomial 62,[8, 385, 43, 33, 46],⟨areaIndex (3,5,1),true,(123523/500000)⟩⟩,
    ⟨.polynomial 97,[44, 24, 61, 386, 25],⟨areaIndex (0,4,5),true,(379241/1000000)⟩⟩, ⟨.polynomial 97,[45, 25, 62, 387, 48],⟨areaIndex (5,1,8),true,(236781/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(236781/1000000)⟩, ⟨areaIndex (0,4,5),true,(379241/1000000)⟩, ⟨areaIndex (3,5,1),true,(123523/500000)⟩,
    ⟨areaIndex (4,5,6),true,(206469/1000000)⟩, ⟨areaIndex (4,7,9),true,(133317/1000000)⟩, ⟨areaIndex (2,4,9),true,(192101/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(39801/250000)⟩, ⟨areaIndex (0,4,9),true,(176079/1000000)⟩, ⟨areaIndex (3,1,7),true,(116913/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(4188/15625)⟩, ⟨areaIndex (2,3,4),true,(242889/1000000)⟩, ⟨areaIndex (0,3,5),true,(123829/500000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 108,[9, 58, 39, 397, 358],⟨areaIndex (2,5,7),true,(9293/50000)⟩⟩, ⟨.polynomial 15,[20, 397, 409, 36, 371],⟨areaIndex (4,1,6),true,(236129/1000000)⟩⟩,
    ⟨.polynomial 98,[42, 398, 410, 4, 372],⟨areaIndex (5,1,6),true,(100569/1000000)⟩⟩, ⟨.polynomial 65,[425, 6, 421, 45, 378],⟨areaIndex (2,5,6),true,(120517/1000000)⟩⟩,
    ⟨.polynomial 83,[426, 63, 422, 41, 370],⟨areaIndex (0,6,8),true,(82829/500000)⟩⟩, ⟨.polynomial 84,[20, 401, 422, 39, 23],⟨areaIndex (0,3,6),true,(13231/125000)⟩⟩,
    ⟨.polynomial 99,[414, 34, 43, 402, 22],⟨areaIndex (2,3,6),true,(78467/500000)⟩⟩, ⟨.polynomial 99,[415, 35, 44, 403, 354],⟨areaIndex (1,6,8),true,(102917/500000)⟩⟩,
    ⟨.polynomial 68,[42, 388, 400, 31, 364],⟨areaIndex (4,6,7),true,(90413/500000)⟩⟩, ⟨.polynomial 69,[47, 389, 23, 391, 38],⟨areaIndex (2,6,7),true,(123651/1000000)⟩⟩,
    ⟨.polynomial 85,[57, 10, 55, 36, 363],⟨areaIndex (0,5,8),true,(8341/20000)⟩⟩, ⟨.polynomial 86,[58, 64, 56, 396, 364],⟨areaIndex (0,8,9),true,(116817/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(116817/1000000)⟩, ⟨areaIndex (0,5,8),true,(8341/20000)⟩, ⟨areaIndex (2,6,7),true,(123651/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(90413/500000)⟩, ⟨areaIndex (1,6,8),true,(102917/500000)⟩, ⟨areaIndex (2,3,6),true,(78467/500000)⟩,
    ⟨areaIndex (0,3,6),true,(13231/125000)⟩, ⟨areaIndex (0,6,8),true,(82829/500000)⟩, ⟨areaIndex (2,5,6),true,(120517/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(100569/1000000)⟩, ⟨areaIndex (4,1,6),true,(236129/1000000)⟩, ⟨areaIndex (2,5,7),true,(9293/50000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 23,[425, 34, 26, 45, 379],⟨areaIndex (3,7,8),true,(1337/10000)⟩⟩, ⟨.polynomial 25,[30, 396, 68, 13, 378],⟨areaIndex (1,8,9),true,(115763/1000000)⟩⟩,
    ⟨.polynomial 87,[47, 397, 46, 399, 368],⟨areaIndex (3,8,9),true,(50559/500000)⟩⟩, ⟨.polynomial 70,[41, 7, 38, 15, 368],⟨areaIndex (5,6,8),true,(139713/500000)⟩⟩,
    ⟨.polynomial 88,[42, 72, 38, 16, 369],⟨areaIndex (5,7,8),true,(13607/62500)⟩⟩, ⟨.polynomial 89,[40, 400, 402, 1, 371],⟨areaIndex (6,8,9),true,(20633/200000)⟩⟩,
    ⟨.polynomial 72,[43, 398, 40, 10, 370],⟨areaIndex (1,7,8),true,(36221/200000)⟩⟩, ⟨.polynomial 28,[24, 5, 424, 404, 43],⟨areaIndex (2,8,9),true,(1323/8000)⟩⟩,
    ⟨.polynomial 28,[25, 6, 425, 405, 316],⟨areaIndex (4,1,9),true,(80293/250000)⟩⟩, ⟨.polynomial 29,[426, 404, 1, 41, 42],⟨areaIndex (1,8,9),true,(117397/1000000)⟩⟩,
    ⟨.polynomial 90,[420, 405, 53, 407, 367],⟨areaIndex (4,5,9),true,(299093/1000000)⟩⟩, ⟨.polynomial 73,[421, 5, 322, 408, 368],⟨areaIndex (4,6,9),true,(258093/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(258093/1000000)⟩, ⟨areaIndex (4,5,9),true,(299093/1000000)⟩, ⟨areaIndex (1,8,9),true,(117397/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(80293/250000)⟩, ⟨areaIndex (2,8,9),true,(1323/8000)⟩, ⟨areaIndex (1,7,8),true,(36221/200000)⟩,
    ⟨areaIndex (6,8,9),true,(20633/200000)⟩, ⟨areaIndex (5,7,8),true,(13607/62500)⟩, ⟨areaIndex (5,6,8),true,(139713/500000)⟩,
    ⟨areaIndex (3,8,9),true,(50559/500000)⟩, ⟨areaIndex (1,8,9),true,(115763/1000000)⟩, ⟨areaIndex (3,7,8),true,(1337/10000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 91,[18, 441, 420],⟨areaIndex (0,3,1),true,(36481/125000)⟩⟩, ⟨.polynomial 32,[401, 71, 380],⟨areaIndex (0,4,5),false,(90133/125000)⟩⟩,
    ⟨.polynomial 101,[41, 443, 24],⟨areaIndex (0,4,1),true,(240299/500000)⟩⟩, ⟨.polynomial 33,[34, 15, 412],⟨areaIndex (0,4,8),true,(48237/125000)⟩⟩,
    ⟨.polynomial 102,[446, 445, 25],⟨areaIndex (0,5,1),true,(286569/1000000)⟩⟩, ⟨.polynomial 34,[446, 402, 21],⟨areaIndex (0,6,8),false,(32477/62500)⟩⟩,
    ⟨.polynomial 34,[447, 25, 22],⟨areaIndex (0,1,8),true,(116123/250000)⟩⟩, ⟨.polynomial 35,[24, 439, 427],⟨areaIndex (2,3,1),true,(171467/500000)⟩⟩,
    ⟨.polynomial 36,[443, 22, 23],⟨areaIndex (2,4,6),true,(397477/1000000)⟩⟩, ⟨.polynomial 37,[38, 13, 418],⟨areaIndex (2,4,8),true,(112619/250000)⟩⟩,
    ⟨.polynomial 75,[30, 442, 31],⟨areaIndex (2,5,1),true,(157043/500000)⟩⟩, ⟨.polynomial 109,[34, 49, 18],⟨areaIndex (2,5,8),true,(302587/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(302587/500000)⟩, ⟨areaIndex (2,5,1),true,(157043/500000)⟩, ⟨areaIndex (2,4,8),true,(112619/250000)⟩,
    ⟨areaIndex (2,4,6),true,(397477/1000000)⟩, ⟨areaIndex (2,3,1),true,(171467/500000)⟩, ⟨areaIndex (0,1,8),true,(116123/250000)⟩,
    ⟨areaIndex (0,6,8),false,(32477/62500)⟩, ⟨areaIndex (0,5,1),true,(286569/1000000)⟩, ⟨areaIndex (0,4,8),true,(48237/125000)⟩,
    ⟨areaIndex (0,4,1),true,(240299/500000)⟩, ⟨areaIndex (0,4,5),false,(90133/125000)⟩, ⟨areaIndex (0,3,1),true,(36481/125000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 76,[444, 26, 418],⟨areaIndex (2,1,7),true,(309651/1000000)⟩⟩, ⟨.polynomial 38,[27, 51, 417],⟨areaIndex (2,6,8),true,(418253/1000000)⟩⟩,
    ⟨.polynomial 110,[74, 40, 393],⟨areaIndex (3,4,1),true,(61391/100000)⟩⟩, ⟨.polynomial 103,[398, 71, 65],⟨areaIndex (3,4,5),true,(575547/1000000)⟩⟩,
    ⟨.polynomial 104,[399, 68, 63],⟨areaIndex (3,4,6),true,(434373/1000000)⟩⟩, ⟨.polynomial 92,[439, 26, 426],⟨areaIndex (3,4,8),true,(143559/500000)⟩⟩,
    ⟨.polynomial 78,[439, 29, 25],⟨areaIndex (3,5,8),true,(111103/250000)⟩⟩, ⟨.polynomial 79,[0, 388, 426],⟨areaIndex (3,5,9),true,(391151/1000000)⟩⟩,
    ⟨.polynomial 39,[52, 31, 25],⟨areaIndex (3,1,8),true,(215859/500000)⟩⟩, ⟨.polynomial 39,[53, 402, 32],⟨areaIndex (1,7,8),false,(184403/500000)⟩⟩,
    ⟨.polynomial 93,[438, 33, 426],⟨areaIndex (3,6,8),true,(3197/10000)⟩⟩, ⟨.polynomial 94,[402, 73, 400],⟨areaIndex (5,1,8),false,(44137/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,1,8),false,(44137/100000)⟩, ⟨areaIndex (3,6,8),true,(3197/10000)⟩, ⟨areaIndex (1,7,8),false,(184403/500000)⟩,
    ⟨areaIndex (3,1,8),true,(215859/500000)⟩, ⟨areaIndex (3,5,9),true,(391151/1000000)⟩, ⟨areaIndex (3,5,8),true,(111103/250000)⟩,
    ⟨areaIndex (3,4,8),true,(143559/500000)⟩, ⟨areaIndex (3,4,6),true,(434373/1000000)⟩, ⟨areaIndex (3,4,5),true,(575547/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(61391/100000)⟩, ⟨areaIndex (2,6,8),true,(418253/1000000)⟩, ⟨areaIndex (2,1,7),true,(309651/1000000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 95,[25, 433, 431],⟨areaIndex (4,5,8),true,(485093/1000000)⟩⟩, ⟨.polynomial 41,[28, 434, 27],⟨areaIndex (4,1,8),true,(531569/1000000)⟩⟩,
    ⟨.polynomial 41,[403, 435, 28],⟨areaIndex (4,1,9),false,(261487/500000)⟩⟩, ⟨.polynomial 80,[27, 436, 33],⟨areaIndex (4,6,8),true,(227129/500000)⟩⟩,
    ⟨.polynomial 42,[56, 437, 429],⟨areaIndex (4,7,8),true,(319317/1000000)⟩⟩, ⟨.polynomial 52,[20, 461, 51],⟨areaIndex (2,4,1),true,(363303/500000)⟩⟩,
    ⟨.polynomial 52,[423, 21, 462],⟨areaIndex (4,1,6),false,(499879/1000000)⟩⟩, ⟨.polynomial 96,[463, 17, 47],⟨areaIndex (2,1,8),true,(717087/1000000)⟩⟩,
    ⟨.polynomial 96,[419, 464, 18],⟨areaIndex (1,6,8),false,(103983/250000)⟩⟩, ⟨.polynomial 105,[58, 474, 30, 475, 431],⟨areaIndex (0,4,6),true,(31721/200000)⟩⟩,
    ⟨.polynomial 6,[469, 2, 24, 21, 427],⟨areaIndex (2,7,8),true,(208187/1000000)⟩⟩, ⟨.polynomial 56,[483, 14, 34, 472, 429],⟨areaIndex (0,3,8),true,(16419/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(16419/125000)⟩, ⟨areaIndex (2,7,8),true,(208187/1000000)⟩, ⟨areaIndex (0,4,6),true,(31721/200000)⟩,
    ⟨areaIndex (1,6,8),false,(103983/250000)⟩, ⟨areaIndex (2,1,8),true,(717087/1000000)⟩, ⟨areaIndex (4,1,6),false,(499879/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(363303/500000)⟩, ⟨areaIndex (4,7,8),true,(319317/1000000)⟩, ⟨areaIndex (4,6,8),true,(227129/500000)⟩,
    ⟨areaIndex (4,1,9),false,(261487/500000)⟩, ⟨areaIndex (4,1,8),true,(531569/1000000)⟩, ⟨areaIndex (4,5,8),true,(485093/1000000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 106,[35, 17, 0, 62, 417],⟨areaIndex (0,3,5),true,(261779/1000000)⟩⟩, ⟨.polynomial 10,[29, 19, 474, 22, 418],⟨areaIndex (2,3,4),true,(62783/250000)⟩⟩,
    ⟨.polynomial 107,[30, 19, 475, 64, 419],⟨areaIndex (2,3,5),true,(56627/200000)⟩⟩, ⟨.polynomial 111,[65, 16, 20, 459, 420],⟨areaIndex (3,5,6),true,(24279/125000)⟩⟩,
    ⟨.polynomial 81,[66, 51, 461, 19, 422],⟨areaIndex (3,1,7),true,(62171/500000)⟩⟩, ⟨.polynomial 112,[1, 52, 462, 18, 423],⟨areaIndex (3,6,7),true,(94643/1000000)⟩⟩,
    ⟨.polynomial 12,[4, 13, 477, 24, 433],⟨areaIndex (3,4,7),true,(16439/100000)⟩⟩, ⟨.polynomial 82,[5, 452, 33, 465, 426],⟨areaIndex (2,4,9),true,(9819/50000)⟩⟩,
    ⟨.polynomial 60,[1, 453, 466, 15, 427],⟨areaIndex (4,7,9),true,(13539/100000)⟩⟩, ⟨.polynomial 62,[8, 457, 40, 29, 43],⟨areaIndex (3,5,1),true,(21/80)⟩⟩,
    ⟨.polynomial 97,[41, 21, 59, 458, 22],⟨areaIndex (0,4,5),true,(25177/62500)⟩⟩, ⟨.polynomial 97,[42, 22, 60, 459, 45],⟨areaIndex (5,1,8),true,(246577/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(246577/1000000)⟩, ⟨areaIndex (0,4,5),true,(25177/62500)⟩, ⟨areaIndex (3,5,1),true,(21/80)⟩,
    ⟨areaIndex (4,7,9),true,(13539/100000)⟩, ⟨areaIndex (2,4,9),true,(9819/50000)⟩, ⟨areaIndex (3,4,7),true,(16439/100000)⟩,
    ⟨areaIndex (3,6,7),true,(94643/1000000)⟩, ⟨areaIndex (3,1,7),true,(62171/500000)⟩, ⟨areaIndex (3,5,6),true,(24279/125000)⟩,
    ⟨areaIndex (2,3,5),true,(56627/200000)⟩, ⟨areaIndex (2,3,4),true,(62783/250000)⟩, ⟨areaIndex (0,3,5),true,(261779/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 108,[9, 55, 36, 469, 430],⟨areaIndex (2,5,7),true,(200367/1000000)⟩⟩, ⟨.polynomial 15,[19, 469, 481, 34, 443],⟨areaIndex (4,1,6),true,(243349/1000000)⟩⟩,
    ⟨.polynomial 98,[39, 470, 482, 4, 444],⟨areaIndex (5,1,6),true,(10467/100000)⟩⟩, ⟨.polynomial 83,[497, 59, 493, 37, 45],⟨areaIndex (2,5,6),true,(24973/200000)⟩⟩,
    ⟨.polynomial 84,[18, 472, 493, 35, 21],⟨areaIndex (0,3,6),true,(1379/12500)⟩⟩, ⟨.polynomial 99,[485, 30, 39, 473, 20],⟨areaIndex (2,3,6),true,(82501/500000)⟩⟩,
    ⟨.polynomial 99,[486, 31, 40, 474, 425],⟨areaIndex (1,6,8),true,(105163/500000)⟩⟩, ⟨.polynomial 68,[38, 459, 13, 27, 435],⟨areaIndex (4,6,7),true,(184683/1000000)⟩⟩,
    ⟨.polynomial 69,[43, 460, 21, 462, 34],⟨areaIndex (2,6,7),true,(6529/50000)⟩⟩, ⟨.polynomial 85,[53, 9, 50, 32, 434],⟨areaIndex (0,5,8),true,(109247/250000)⟩⟩,
    ⟨.polynomial 23,[495, 29, 23, 40, 449],⟨areaIndex (3,7,8),true,(137597/1000000)⟩⟩, ⟨.polynomial 25,[27, 466, 63, 11, 448],⟨areaIndex (1,8,9),true,(1199/10000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(1199/10000)⟩, ⟨areaIndex (3,7,8),true,(137597/1000000)⟩, ⟨areaIndex (0,5,8),true,(109247/250000)⟩,
    ⟨areaIndex (2,6,7),true,(6529/50000)⟩, ⟨areaIndex (4,6,7),true,(184683/1000000)⟩, ⟨areaIndex (1,6,8),true,(105163/500000)⟩,
    ⟨areaIndex (2,3,6),true,(82501/500000)⟩, ⟨areaIndex (0,3,6),true,(1379/12500)⟩, ⟨areaIndex (2,5,6),true,(24973/200000)⟩,
    ⟨areaIndex (5,1,6),true,(10467/100000)⟩, ⟨areaIndex (4,1,6),true,(243349/1000000)⟩, ⟨areaIndex (2,5,7),true,(200367/1000000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 87,[42, 467, 41, 469, 438],⟨areaIndex (3,8,9),true,(10337/100000)⟩⟩, ⟨.polynomial 70,[36, 6, 33, 13, 438],⟨areaIndex (5,6,8),true,(145927/500000)⟩⟩,
    ⟨.polynomial 88,[37, 67, 33, 14, 439],⟨areaIndex (5,7,8),true,(45431/200000)⟩⟩, ⟨.polynomial 89,[35, 470, 472, 1, 441],⟨areaIndex (6,8,9),true,(105431/1000000)⟩⟩,
    ⟨.polynomial 72,[38, 468, 35, 9, 440],⟨areaIndex (1,7,8),true,(184873/1000000)⟩⟩, ⟨.polynomial 28,[21, 5, 494, 474, 38],⟨areaIndex (2,8,9),true,(42109/250000)⟩⟩,
    ⟨.polynomial 90,[488, 473, 46, 475, 435],⟨areaIndex (4,5,9),true,(307847/1000000)⟩⟩, ⟨.polynomial 73,[489, 3, 390, 476, 436],⟨areaIndex (4,6,9),true,(129767/500000)⟩⟩,
    ⟨.polynomial 91,[15, 509, 488],⟨areaIndex (0,3,1),true,(926/3125)⟩⟩, ⟨.polynomial 32,[469, 64, 448],⟨areaIndex (0,4,5),false,(717059/1000000)⟩⟩,
    ⟨.polynomial 32,[23, 65, 449],⟨areaIndex (0,4,1),true,(252119/500000)⟩⟩, ⟨.polynomial 102,[513, 512, 20],⟨areaIndex (0,5,1),true,(29067/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,1),true,(29067/100000)⟩, ⟨areaIndex (0,4,1),true,(252119/500000)⟩, ⟨areaIndex (0,4,5),false,(717059/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(926/3125)⟩, ⟨areaIndex (4,6,9),true,(129767/500000)⟩, ⟨areaIndex (4,5,9),true,(307847/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(42109/250000)⟩, ⟨areaIndex (1,7,8),true,(184873/1000000)⟩, ⟨areaIndex (6,8,9),true,(105431/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(45431/200000)⟩, ⟨areaIndex (5,6,8),true,(145927/500000)⟩, ⟨areaIndex (3,8,9),true,(10337/100000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 34,[513, 469, 17],⟨areaIndex (0,6,8),false,(25757/50000)⟩⟩, ⟨.polynomial 35,[19, 505, 493],⟨areaIndex (2,3,1),true,(175501/500000)⟩⟩,
    ⟨.polynomial 36,[509, 17, 18],⟨areaIndex (2,4,6),true,(408263/1000000)⟩⟩, ⟨.polynomial 37,[31, 9, 484],⟨areaIndex (2,4,8),true,(57227/125000)⟩⟩,
    ⟨.polynomial 75,[24, 508, 25],⟨areaIndex (2,5,1),true,(64507/200000)⟩⟩, ⟨.polynomial 109,[28, 42, 14],⟨areaIndex (2,5,8),true,(635709/1000000)⟩⟩,
    ⟨.polynomial 76,[510, 21, 484],⟨areaIndex (2,1,7),true,(15829/50000)⟩⟩, ⟨.polynomial 38,[22, 44, 483],⟨areaIndex (2,6,8),true,(431767/1000000)⟩⟩,
    ⟨.polynomial 110,[64, 34, 459],⟨areaIndex (3,4,1),true,(163221/250000)⟩⟩, ⟨.polynomial 103,[464, 62, 56],⟨areaIndex (3,4,5),true,(149311/250000)⟩⟩,
    ⟨.polynomial 92,[504, 21, 491],⟨areaIndex (3,4,8),true,(28937/100000)⟩⟩, ⟨.polynomial 78,[504, 24, 20],⟨areaIndex (3,5,8),true,(57219/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(57219/125000)⟩, ⟨areaIndex (3,4,8),true,(28937/100000)⟩, ⟨areaIndex (3,4,5),true,(149311/250000)⟩,
    ⟨areaIndex (3,4,1),true,(163221/250000)⟩, ⟨areaIndex (2,6,8),true,(431767/1000000)⟩, ⟨areaIndex (2,1,7),true,(15829/50000)⟩,
    ⟨areaIndex (2,5,8),true,(635709/1000000)⟩, ⟨areaIndex (2,5,1),true,(64507/200000)⟩, ⟨areaIndex (2,4,8),true,(57227/125000)⟩,
    ⟨areaIndex (2,4,6),true,(408263/1000000)⟩, ⟨areaIndex (2,3,1),true,(175501/500000)⟩, ⟨areaIndex (0,6,8),false,(25757/50000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 78,[505, 466, 25],⟨areaIndex (5,7,8),false,(357937/1000000)⟩⟩, ⟨.polynomial 79,[1, 454, 492],⟨areaIndex (3,5,9),true,(404491/1000000)⟩⟩,
    ⟨.polynomial 39,[45, 27, 21],⟨areaIndex (3,1,8),true,(111703/250000)⟩⟩, ⟨.polynomial 39,[46, 468, 28],⟨areaIndex (1,7,8),false,(8937/25000)⟩⟩,
    ⟨.polynomial 93,[46, 29, 492],⟨areaIndex (3,6,8),true,(8131/25000)⟩⟩, ⟨.polynomial 94,[468, 64, 41],⟨areaIndex (4,1,8),true,(546507/1000000)⟩⟩,
    ⟨.polynomial 94,[469, 65, 467],⟨areaIndex (5,1,8),false,(2709/6250)⟩⟩, ⟨.polynomial 95,[24, 500, 498],⟨areaIndex (4,5,8),true,(493847/1000000)⟩⟩,
    ⟨.polynomial 41,[469, 501, 32],⟨areaIndex (4,1,9),false,(520471/1000000)⟩⟩, ⟨.polynomial 80,[25, 502, 29],⟨areaIndex (4,6,8),true,(91593/200000)⟩⟩,
    ⟨.polynomial 42,[49, 503, 495],⟨areaIndex (4,7,8),true,(32139/100000)⟩⟩, ⟨.polynomial 52,[20, 527, 45],⟨areaIndex (2,4,1),true,(186153/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,1),true,(186153/250000)⟩, ⟨areaIndex (4,7,8),true,(32139/100000)⟩, ⟨areaIndex (4,6,8),true,(91593/200000)⟩,
    ⟨areaIndex (4,1,9),false,(520471/1000000)⟩, ⟨areaIndex (4,5,8),true,(493847/1000000)⟩, ⟨areaIndex (5,1,8),false,(2709/6250)⟩,
    ⟨areaIndex (4,1,8),true,(546507/1000000)⟩, ⟨areaIndex (3,6,8),true,(8131/25000)⟩, ⟨areaIndex (1,7,8),false,(8937/25000)⟩,
    ⟨areaIndex (3,1,8),true,(111703/250000)⟩, ⟨areaIndex (3,5,9),true,(404491/1000000)⟩, ⟨areaIndex (5,7,8),false,(357937/1000000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 96,[528, 16, 41],⟨areaIndex (2,1,8),true,(735093/1000000)⟩⟩, ⟨.polynomial 96,[484, 529, 17],⟨areaIndex (1,6,8),false,(201209/500000)⟩⟩,
    ⟨.polynomial 105,[51, 539, 27, 540, 496],⟨areaIndex (0,4,6),true,(167317/1000000)⟩⟩, ⟨.polynomial 6,[534, 2, 23, 20, 492],⟨areaIndex (2,7,8),true,(13461/62500)⟩⟩,
    ⟨.polynomial 56,[548, 13, 31, 537, 494],⟨areaIndex (0,3,8),true,(134903/1000000)⟩⟩, ⟨.polynomial 106,[32, 17, 0, 55, 482],⟨areaIndex (0,3,5),true,(276151/1000000)⟩⟩,
    ⟨.polynomial 10,[28, 19, 539, 21, 483],⟨areaIndex (2,3,4),true,(131/500)⟩⟩, ⟨.polynomial 107,[29, 19, 540, 57, 484],⟨areaIndex (2,3,5),true,(298803/1000000)⟩⟩,
    ⟨.polynomial 111,[58, 15, 20, 524, 485],⟨areaIndex (3,5,6),true,(206559/1000000)⟩⟩, ⟨.polynomial 81,[59, 46, 526, 18, 487],⟨areaIndex (3,1,7),true,(16497/125000)⟩⟩,
    ⟨.polynomial 112,[1, 47, 527, 17, 488],⟨areaIndex (3,6,7),true,(99687/1000000)⟩⟩, ⟨.polynomial 12,[4, 12, 542, 24, 498],⟨areaIndex (3,4,7),true,(34177/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34177/200000)⟩, ⟨areaIndex (3,6,7),true,(99687/1000000)⟩, ⟨areaIndex (3,1,7),true,(16497/125000)⟩,
    ⟨areaIndex (3,5,6),true,(206559/1000000)⟩, ⟨areaIndex (2,3,5),true,(298803/1000000)⟩, ⟨areaIndex (2,3,4),true,(131/500)⟩,
    ⟨areaIndex (0,3,5),true,(276151/1000000)⟩, ⟨areaIndex (0,3,8),true,(134903/1000000)⟩, ⟨areaIndex (2,7,8),true,(13461/62500)⟩,
    ⟨areaIndex (0,4,6),true,(167317/1000000)⟩, ⟨areaIndex (1,6,8),false,(201209/500000)⟩, ⟨areaIndex (2,1,8),true,(735093/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 82,[5, 517, 32, 530, 491],⟨areaIndex (2,4,9),true,(201477/1000000)⟩⟩, ⟨.polynomial 60,[1, 518, 531, 14, 492],⟨areaIndex (4,7,9),true,(34447/250000)⟩⟩,
    ⟨.polynomial 62,[8, 522, 38, 28, 40],⟨areaIndex (3,5,1),true,(277917/1000000)⟩⟩, ⟨.polynomial 97,[39, 19, 53, 523, 20],⟨areaIndex (0,4,5),true,(21247/50000)⟩⟩,
    ⟨.polynomial 97,[40, 20, 54, 524, 42],⟨areaIndex (5,1,8),true,(256863/1000000)⟩⟩, ⟨.polynomial 108,[9, 50, 35, 534, 495],⟨areaIndex (2,5,7),true,(107891/500000)⟩⟩,
    ⟨.polynomial 113,[32, 51, 535, 22, 496],⟨areaIndex (4,5,7),true,(154277/500000)⟩⟩, ⟨.polynomial 114,[10, 52, 536, 53, 497],⟨areaIndex (5,6,7),true,(125843/1000000)⟩⟩,
    ⟨.polynomial 15,[20, 536, 548, 35, 510],⟨areaIndex (4,1,6),true,(253693/1000000)⟩⟩, ⟨.polynomial 98,[40, 537, 549, 6, 511],⟨areaIndex (5,1,6),true,(54501/500000)⟩⟩,
    ⟨.polynomial 66,[564, 24, 19, 38, 510],⟨areaIndex (0,6,8),true,(178263/1000000)⟩⟩, ⟨.polynomial 83,[565, 57, 561, 39, 46],⟨areaIndex (2,5,6),true,(130637/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(130637/1000000)⟩, ⟨areaIndex (0,6,8),true,(178263/1000000)⟩, ⟨areaIndex (5,1,6),true,(54501/500000)⟩,
    ⟨areaIndex (4,1,6),true,(253693/1000000)⟩, ⟨areaIndex (5,6,7),true,(125843/1000000)⟩, ⟨areaIndex (4,5,7),true,(154277/500000)⟩,
    ⟨areaIndex (2,5,7),true,(107891/500000)⟩, ⟨areaIndex (5,1,8),true,(256863/1000000)⟩, ⟨areaIndex (0,4,5),true,(21247/50000)⟩,
    ⟨areaIndex (3,5,1),true,(277917/1000000)⟩, ⟨areaIndex (4,7,9),true,(34447/250000)⟩, ⟨areaIndex (2,4,9),true,(201477/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 115,[561, 31, 1, 540, 22],⟨areaIndex (0,3,6),true,(116361/1000000)⟩⟩, ⟨.polynomial 99,[553, 32, 41, 541, 23],⟨areaIndex (2,3,6),true,(87473/500000)⟩⟩,
    ⟨.polynomial 99,[554, 33, 42, 542, 493],⟨areaIndex (1,6,8),true,(215757/1000000)⟩⟩, ⟨.polynomial 69,[44, 527, 23, 529, 35],⟨areaIndex (2,6,7),true,(13839/100000)⟩⟩,
    ⟨.polynomial 116,[9, 528, 29, 8, 39],⟨areaIndex (4,6,7),true,(193163/1000000)⟩⟩, ⟨.polynomial 23,[562, 30, 25, 42, 516],⟨areaIndex (3,7,8),true,(70907/500000)⟩⟩,
    ⟨.polynomial 25,[29, 533, 60, 13, 515],⟨areaIndex (1,8,9),true,(124543/1000000)⟩⟩, ⟨.polynomial 117,[44, 0, 40, 536, 504],⟨areaIndex (3,8,9),true,(52901/500000)⟩⟩,
    ⟨.polynomial 70,[36, 5, 34, 15, 505],⟨areaIndex (5,6,8),true,(305691/1000000)⟩⟩, ⟨.polynomial 88,[37, 64, 34, 16, 506],⟨areaIndex (5,7,8),true,(237059/1000000)⟩⟩,
    ⟨.polynomial 89,[36, 537, 539, 1, 508],⟨areaIndex (6,8,9),true,(10791/100000)⟩⟩, ⟨.polynomial 72,[41, 535, 36, 8, 507],⟨areaIndex (1,7,8),true,(38107/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(38107/200000)⟩, ⟨areaIndex (6,8,9),true,(10791/100000)⟩, ⟨areaIndex (5,7,8),true,(237059/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(305691/1000000)⟩, ⟨areaIndex (3,8,9),true,(52901/500000)⟩, ⟨areaIndex (1,8,9),true,(124543/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(70907/500000)⟩, ⟨areaIndex (4,6,7),true,(193163/1000000)⟩, ⟨areaIndex (2,6,7),true,(13839/100000)⟩,
    ⟨areaIndex (1,6,8),true,(215757/1000000)⟩, ⟨areaIndex (2,3,6),true,(87473/500000)⟩, ⟨areaIndex (0,3,6),true,(116361/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 28,[23, 5, 561, 541, 39],⟨areaIndex (2,8,9),true,(86109/500000)⟩⟩, ⟨.polynomial 90,[555, 540, 47, 542, 502],⟨areaIndex (4,5,9),true,(316329/1000000)⟩⟩,
    ⟨.polynomial 73,[556, 3, 457, 543, 503],⟨areaIndex (4,6,9),true,(261111/1000000)⟩⟩, ⟨.polynomial 91,[14, 576, 555],⟨areaIndex (0,3,1),true,(302361/1000000)⟩⟩,
    ⟨.polynomial 32,[536, 64, 515],⟨areaIndex (0,4,5),false,(356479/500000)⟩⟩, ⟨.polynomial 32,[25, 65, 516],⟨areaIndex (0,4,1),true,(530447/1000000)⟩⟩,
    ⟨.polynomial 102,[580, 579, 20],⟨areaIndex (0,5,1),true,(147501/500000)⟩⟩, ⟨.polynomial 34,[580, 536, 16],⟨areaIndex (0,6,8),false,(509709/1000000)⟩⟩,
    ⟨.polynomial 35,[18, 572, 560],⟨areaIndex (2,3,1),true,(180473/500000)⟩⟩, ⟨.polynomial 74,[534, 64, 520],⟨areaIndex (2,4,5),false,(852983/1000000)⟩⟩,
    ⟨.polynomial 36,[577, 18, 17],⟨areaIndex (2,4,6),true,(424553/1000000)⟩⟩, ⟨.polynomial 37,[34, 10, 552],⟨areaIndex (2,4,8),true,(93339/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(93339/200000)⟩, ⟨areaIndex (2,4,6),true,(424553/1000000)⟩, ⟨areaIndex (2,4,5),false,(852983/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(180473/500000)⟩, ⟨areaIndex (0,6,8),false,(509709/1000000)⟩, ⟨areaIndex (0,5,1),true,(147501/500000)⟩,
    ⟨areaIndex (0,4,1),true,(530447/1000000)⟩, ⟨areaIndex (0,4,5),false,(356479/500000)⟩, ⟨areaIndex (0,3,1),true,(302361/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(261111/1000000)⟩, ⟨areaIndex (4,5,9),true,(316329/1000000)⟩, ⟨areaIndex (2,8,9),true,(86109/500000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 75,[24, 576, 26],⟨areaIndex (2,5,1),true,(332639/1000000)⟩⟩, ⟨.polynomial 109,[31, 45, 15],⟨areaIndex (2,5,8),true,(668217/1000000)⟩⟩,
    ⟨.polynomial 76,[578, 22, 552],⟨areaIndex (2,1,7),true,(32439/100000)⟩⟩, ⟨.polynomial 118,[579, 534, 24],⟨areaIndex (2,6,8),false,(154607/250000)⟩⟩,
    ⟨.polynomial 38,[24, 48, 552],⟨areaIndex (2,6,8),true,(223383/500000)⟩⟩, ⟨.polynomial 110,[67, 38, 528],⟨areaIndex (3,4,1),true,(344999/500000)⟩⟩,
    ⟨.polynomial 103,[533, 66, 58],⟨areaIndex (3,4,5),true,(309669/500000)⟩⟩, ⟨.polynomial 119,[43, 44, 26],⟨areaIndex (3,4,6),true,(92747/200000)⟩⟩,
    ⟨.polynomial 92,[574, 24, 561],⟨areaIndex (3,4,8),true,(145901/500000)⟩⟩, ⟨.polynomial 78,[574, 27, 23],⟨areaIndex (3,5,8),true,(471873/1000000)⟩⟩,
    ⟨.polynomial 78,[575, 536, 28],⟨areaIndex (5,7,8),false,(8843/25000)⟩⟩, ⟨.polynomial 79,[1, 524, 562],⟨areaIndex (3,5,9),true,(104653/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(104653/250000)⟩, ⟨areaIndex (5,7,8),false,(8843/25000)⟩, ⟨areaIndex (3,5,8),true,(471873/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(145901/500000)⟩, ⟨areaIndex (3,4,6),true,(92747/200000)⟩, ⟨areaIndex (3,4,5),true,(309669/500000)⟩,
    ⟨areaIndex (3,4,1),true,(344999/500000)⟩, ⟨areaIndex (2,6,8),true,(223383/500000)⟩, ⟨areaIndex (2,6,8),false,(154607/250000)⟩,
    ⟨areaIndex (2,1,7),true,(32439/100000)⟩, ⟨areaIndex (2,5,8),true,(668217/1000000)⟩, ⟨areaIndex (2,5,1),true,(332639/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 39,[50, 30, 24],⟨areaIndex (3,1,8),true,(18573/40000)⟩⟩, ⟨.polynomial 93,[50, 31, 561],⟨areaIndex (3,6,8),true,(334501/1000000)⟩⟩,
    ⟨.polynomial 94,[537, 66, 45],⟨areaIndex (4,1,8),true,(565547/1000000)⟩⟩, ⟨.polynomial 95,[25, 568, 566],⟨areaIndex (4,5,8),true,(502329/1000000)⟩⟩,
    ⟨.polynomial 41,[537, 569, 33],⟨areaIndex (4,1,9),false,(128957/250000)⟩⟩, ⟨.polynomial 80,[26, 570, 30],⟨areaIndex (4,6,8),true,(462021/1000000)⟩⟩,
    ⟨.polynomial 42,[52, 571, 563],⟨areaIndex (4,7,8),true,(80947/250000)⟩⟩, ⟨.polynomial 52,[20, 595, 46],⟨areaIndex (2,4,1),true,(385623/500000)⟩⟩,
    ⟨.polynomial 52,[557, 21, 596],⟨areaIndex (4,1,6),false,(472803/1000000)⟩⟩, ⟨.polynomial 96,[597, 16, 42],⟨areaIndex (2,1,8),true,(755523/1000000)⟩⟩,
    ⟨.polynomial 96,[553, 598, 17],⟨areaIndex (1,6,8),false,(387419/1000000)⟩⟩, ⟨.polynomial 105,[55, 608, 29, 609, 565],⟨areaIndex (0,4,6),true,(17623/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(17623/100000)⟩, ⟨areaIndex (1,6,8),false,(387419/1000000)⟩, ⟨areaIndex (2,1,8),true,(755523/1000000)⟩,
    ⟨areaIndex (4,1,6),false,(472803/1000000)⟩, ⟨areaIndex (2,4,1),true,(385623/500000)⟩, ⟨areaIndex (4,7,8),true,(80947/250000)⟩,
    ⟨areaIndex (4,6,8),true,(462021/1000000)⟩, ⟨areaIndex (4,1,9),false,(128957/250000)⟩, ⟨areaIndex (4,5,8),true,(502329/1000000)⟩,
    ⟨areaIndex (4,1,8),true,(565547/1000000)⟩, ⟨areaIndex (3,6,8),true,(334501/1000000)⟩, ⟨areaIndex (3,1,8),true,(18573/40000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 120,[65, 21, 27, 603, 561],⟨areaIndex (2,3,7),true,(3741/31250)⟩⟩, ⟨.polynomial 6,[604, 3, 25, 22, 562],⟨areaIndex (2,7,8),true,(223813/1000000)⟩⟩,
    ⟨.polynomial 56,[618, 13, 34, 607, 564],⟨areaIndex (0,3,8),true,(139179/1000000)⟩⟩, ⟨.polynomial 106,[35, 17, 0, 60, 552],⟨areaIndex (0,3,5),true,(18299/62500)⟩⟩,
    ⟨.polynomial 10,[31, 19, 609, 22, 553],⟨areaIndex (2,3,4),true,(54727/200000)⟩⟩, ⟨.polynomial 107,[32, 19, 610, 62, 554],⟨areaIndex (2,3,5),true,(63339/200000)⟩⟩,
    ⟨.polynomial 111,[63, 16, 20, 594, 555],⟨areaIndex (3,5,6),true,(220929/1000000)⟩⟩, ⟨.polynomial 81,[64, 49, 596, 18, 557],⟨areaIndex (3,1,7),true,(140339/1000000)⟩⟩,
    ⟨.polynomial 112,[1, 50, 597, 18, 558],⟨areaIndex (3,6,7),true,(106093/1000000)⟩⟩, ⟨.polynomial 12,[4, 14, 612, 24, 568],⟨areaIndex (3,4,7),true,(177993/1000000)⟩⟩,
    ⟨.polynomial 82,[5, 587, 34, 600, 561],⟨areaIndex (2,4,9),true,(207219/1000000)⟩⟩, ⟨.polynomial 60,[1, 588, 601, 16, 562],⟨areaIndex (4,7,9),true,(4389/31250)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(4389/31250)⟩, ⟨areaIndex (2,4,9),true,(207219/1000000)⟩, ⟨areaIndex (3,4,7),true,(177993/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(106093/1000000)⟩, ⟨areaIndex (3,1,7),true,(140339/1000000)⟩, ⟨areaIndex (3,5,6),true,(220929/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(63339/200000)⟩, ⟨areaIndex (2,3,4),true,(54727/200000)⟩, ⟨areaIndex (0,3,5),true,(18299/62500)⟩,
    ⟨areaIndex (0,3,8),true,(139179/1000000)⟩, ⟨areaIndex (2,7,8),true,(223813/1000000)⟩, ⟨areaIndex (2,3,7),true,(3741/31250)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 62,[8, 592, 41, 29, 43],⟨areaIndex (3,5,1),true,(36807/125000)⟩⟩, ⟨.polynomial 108,[7, 51, 35, 602, 563],⟨areaIndex (2,5,7),true,(46631/200000)⟩⟩,
    ⟨.polynomial 121,[37, 22, 36, 594, 40],⟨areaIndex (5,1,8),true,(268749/1000000)⟩⟩, ⟨.polynomial 113,[32, 53, 604, 23, 565],⟨areaIndex (4,5,7),true,(82211/250000)⟩⟩,
    ⟨.polynomial 114,[9, 54, 605, 55, 566],⟨areaIndex (5,6,7),true,(68647/500000)⟩⟩, ⟨.polynomial 15,[21, 605, 617, 35, 579],⟨areaIndex (4,1,6),true,(53053/200000)⟩⟩,
    ⟨.polynomial 98,[41, 606, 618, 5, 580],⟨areaIndex (5,1,6),true,(113839/1000000)⟩⟩, ⟨.polynomial 83,[633, 58, 629, 38, 47],⟨areaIndex (2,5,6),true,(137291/1000000)⟩⟩,
    ⟨.polynomial 84,[20, 608, 629, 36, 23],⟨areaIndex (0,3,6),true,(3147/25000)⟩⟩, ⟨.polynomial 99,[621, 31, 40, 609, 22],⟨areaIndex (2,3,6),true,(187543/1000000)⟩⟩,
    ⟨.polynomial 99,[622, 32, 41, 610, 561],⟨areaIndex (1,6,8),true,(222671/1000000)⟩⟩, ⟨.polynomial 122,[9, 595, 21, 6, 36],⟨areaIndex (2,6,7),true,(37043/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(37043/250000)⟩, ⟨areaIndex (1,6,8),true,(222671/1000000)⟩, ⟨areaIndex (2,3,6),true,(187543/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(3147/25000)⟩, ⟨areaIndex (2,5,6),true,(137291/1000000)⟩, ⟨areaIndex (5,1,6),true,(113839/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(53053/200000)⟩, ⟨areaIndex (5,6,7),true,(68647/500000)⟩, ⟨areaIndex (4,5,7),true,(82211/250000)⟩,
    ⟨areaIndex (5,1,8),true,(268749/1000000)⟩, ⟨areaIndex (2,5,7),true,(46631/200000)⟩, ⟨areaIndex (3,5,1),true,(36807/125000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 116,[8, 596, 29, 7, 37],⟨areaIndex (4,6,7),true,(42427/200000)⟩⟩, ⟨.polynomial 23,[630, 30, 23, 40, 584],⟨areaIndex (3,7,8),true,(146749/1000000)⟩⟩,
    ⟨.polynomial 24,[50, 67, 28, 603, 571],⟨areaIndex (2,8,9),true,(21883/125000)⟩⟩, ⟨.polynomial 25,[29, 602, 0, 12, 584],⟨areaIndex (1,8,9),true,(32721/250000)⟩⟩,
    ⟨.polynomial 123,[30, 600, 26, 5, 48],⟨areaIndex (1,7,8),true,(97101/500000)⟩⟩, ⟨.polynomial 117,[44, 1, 40, 606, 574],⟨areaIndex (3,8,9),true,(110959/1000000)⟩⟩,
    ⟨.polynomial 70,[38, 7, 36, 15, 575],⟨areaIndex (5,6,8),true,(321831/1000000)⟩⟩, ⟨.polynomial 88,[39, 2, 36, 16, 576],⟨areaIndex (5,7,8),true,(125837/500000)⟩⟩,
    ⟨.polynomial 72,[41, 604, 37, 9, 576],⟨areaIndex (1,7,8),true,(12357/62500)⟩⟩, ⟨.polynomial 28,[22, 5, 630, 610, 40],⟨areaIndex (2,8,9),true,(177701/1000000)⟩⟩,
    ⟨.polynomial 90,[624, 609, 46, 611, 571],⟨areaIndex (4,5,9),true,(81327/250000)⟩⟩, ⟨.polynomial 91,[14, 644, 623],⟨areaIndex (0,3,1),true,(7797/25000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(7797/25000)⟩, ⟨areaIndex (4,5,9),true,(81327/250000)⟩, ⟨areaIndex (2,8,9),true,(177701/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(12357/62500)⟩, ⟨areaIndex (5,7,8),true,(125837/500000)⟩, ⟨areaIndex (5,6,8),true,(321831/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(110959/1000000)⟩, ⟨areaIndex (1,7,8),true,(97101/500000)⟩, ⟨areaIndex (1,8,9),true,(32721/250000)⟩,
    ⟨areaIndex (2,8,9),true,(21883/125000)⟩, ⟨areaIndex (3,7,8),true,(146749/1000000)⟩, ⟨areaIndex (4,6,7),true,(42427/200000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 32,[604, 65, 583],⟨areaIndex (0,4,5),false,(354313/500000)⟩⟩, ⟨.polynomial 102,[647, 646, 18],⟨areaIndex (0,5,1),true,(299839/1000000)⟩⟩,
    ⟨.polynomial 34,[647, 603, 15],⟨areaIndex (0,6,8),false,(100559/200000)⟩⟩, ⟨.polynomial 35,[17, 639, 627],⟨areaIndex (2,3,1),true,(373543/1000000)⟩⟩,
    ⟨.polynomial 74,[601, 63, 587],⟨areaIndex (2,4,5),false,(842879/1000000)⟩⟩, ⟨.polynomial 36,[644, 17, 16],⟨areaIndex (2,4,6),true,(453307/1000000)⟩⟩,
    ⟨.polynomial 37,[31, 8, 619],⟨areaIndex (2,4,8),true,(2987/6250)⟩⟩, ⟨.polynomial 75,[23, 643, 24],⟨areaIndex (2,5,1),true,(34413/100000)⟩⟩,
    ⟨.polynomial 109,[30, 42, 12],⟨areaIndex (2,5,8),true,(354321/500000)⟩⟩, ⟨.polynomial 76,[645, 21, 619],⟨areaIndex (2,1,7),true,(83543/250000)⟩⟩,
    ⟨.polynomial 118,[646, 601, 23],⟨areaIndex (2,6,8),false,(305757/500000)⟩⟩, ⟨.polynomial 38,[23, 45, 619],⟨areaIndex (2,6,8),true,(92997/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(92997/200000)⟩, ⟨areaIndex (2,6,8),false,(305757/500000)⟩, ⟨areaIndex (2,1,7),true,(83543/250000)⟩,
    ⟨areaIndex (2,5,8),true,(354321/500000)⟩, ⟨areaIndex (2,5,1),true,(34413/100000)⟩, ⟨areaIndex (2,4,8),true,(2987/6250)⟩,
    ⟨areaIndex (2,4,6),true,(453307/1000000)⟩, ⟨areaIndex (2,4,5),false,(842879/1000000)⟩, ⟨areaIndex (2,3,1),true,(373543/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(100559/200000)⟩, ⟨areaIndex (0,5,1),true,(299839/1000000)⟩, ⟨areaIndex (0,4,5),false,(354313/500000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 110,[65, 35, 595],⟨areaIndex (3,4,1),true,(728631/1000000)⟩⟩, ⟨.polynomial 103,[600, 63, 57],⟨areaIndex (3,4,5),true,(641941/1000000)⟩⟩,
    ⟨.polynomial 92,[640, 20, 627],⟨areaIndex (3,4,8),true,(296959/1000000)⟩⟩, ⟨.polynomial 78,[640, 25, 19],⟨areaIndex (3,5,8),true,(491423/1000000)⟩⟩,
    ⟨.polynomial 78,[641, 602, 26],⟨areaIndex (5,7,8),false,(69757/200000)⟩⟩, ⟨.polynomial 79,[1, 590, 628],⟨areaIndex (3,5,9),true,(219081/500000)⟩⟩,
    ⟨.polynomial 39,[46, 28, 21],⟨areaIndex (3,1,8),true,(303/625)⟩⟩, ⟨.polynomial 124,[542, 592, 27],⟨areaIndex (3,1,8),false,(615943/1000000)⟩⟩,
    ⟨.polynomial 124,[1, 593, 28],⟨areaIndex (3,1,9),true,(469423/1000000)⟩⟩, ⟨.polynomial 93,[48, 31, 629],⟨areaIndex (3,6,8),true,(172921/500000)⟩⟩,
    ⟨.polynomial 95,[23, 635, 633],⟨areaIndex (4,5,8),true,(127827/250000)⟩⟩, ⟨.polynomial 41,[604, 636, 31],⟨areaIndex (4,1,9),false,(509487/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(509487/1000000)⟩, ⟨areaIndex (4,5,8),true,(127827/250000)⟩, ⟨areaIndex (3,6,8),true,(172921/500000)⟩,
    ⟨areaIndex (3,1,9),true,(469423/1000000)⟩, ⟨areaIndex (3,1,8),false,(615943/1000000)⟩, ⟨areaIndex (3,1,8),true,(303/625)⟩,
    ⟨areaIndex (3,5,9),true,(219081/500000)⟩, ⟨areaIndex (5,7,8),false,(69757/200000)⟩, ⟨areaIndex (3,5,8),true,(491423/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(296959/1000000)⟩, ⟨areaIndex (3,4,5),true,(641941/1000000)⟩, ⟨areaIndex (3,4,1),true,(728631/1000000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 42,[48, 637, 629],⟨areaIndex (4,7,8),true,(20403/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[60, 664, 59, 604, 603, 602, 601],⟨areaIndex (2,7,9),true,(135961/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[614, 6, 605, 604, 603, 602],⟨areaIndex (3,1,9),false,(299809/500000)⟩⟩, ⟨.polynomial 52,[21, 663, 45],⟨areaIndex (2,4,1),true,(202893/250000)⟩⟩,
    ⟨.polynomial 96,[664, 16, 41],⟨areaIndex (2,1,8),true,(48791/62500)⟩⟩, ⟨.polynomial 96,[620, 665, 17],⟨areaIndex (1,6,8),false,(923/2500)⟩⟩,
    ⟨.polynomial 6,[669, 1, 23, 20, 627],⟨areaIndex (2,7,8),true,(23457/100000)⟩⟩, ⟨.polynomial 56,[683, 12, 31, 672, 629],⟨areaIndex (0,3,8),true,(9039/62500)⟩⟩,
    ⟨.polynomial 106,[32, 16, 0, 55, 12],⟨areaIndex (0,3,5),true,(19873/62500)⟩⟩, ⟨.polynomial 10,[29, 18, 674, 20, 13],⟨areaIndex (2,3,4),true,(290107/1000000)⟩⟩,
    ⟨.polynomial 107,[30, 18, 675, 57, 14],⟨areaIndex (2,3,5),true,(171243/500000)⟩⟩, ⟨.polynomial 111,[58, 13, 19, 659, 15],⟨areaIndex (3,5,6),true,(239531/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(239531/1000000)⟩, ⟨areaIndex (2,3,5),true,(171243/500000)⟩, ⟨areaIndex (2,3,4),true,(290107/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(19873/62500)⟩, ⟨areaIndex (0,3,8),true,(9039/62500)⟩, ⟨areaIndex (2,7,8),true,(23457/100000)⟩,
    ⟨areaIndex (1,6,8),false,(923/2500)⟩, ⟨areaIndex (2,1,8),true,(48791/62500)⟩, ⟨areaIndex (2,4,1),true,(202893/250000)⟩,
    ⟨areaIndex (3,1,9),false,(299809/500000)⟩, ⟨areaIndex (2,7,9),true,(135961/1000000)⟩, ⟨areaIndex (4,7,8),true,(20403/62500)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 81,[59, 46, 661, 17, 622],⟨areaIndex (3,1,7),true,(150029/1000000)⟩⟩, ⟨.polynomial 112,[1, 47, 662, 15, 623],⟨areaIndex (3,6,7),true,(14297/125000)⟩⟩,
    ⟨.polynomial 12,[4, 13, 677, 23, 633],⟨areaIndex (3,4,7),true,(188119/1000000)⟩⟩, ⟨.polynomial 82,[5, 652, 32, 665, 626],⟨areaIndex (2,4,9),true,(214971/1000000)⟩⟩,
    ⟨.polynomial 60,[1, 653, 666, 15, 627],⟨areaIndex (4,7,9),true,(144027/1000000)⟩⟩, ⟨.polynomial 62,[8, 657, 39, 27, 40],⟨areaIndex (3,5,1),true,(39169/125000)⟩⟩,
    ⟨.polynomial 108,[7, 46, 33, 667, 628],⟨areaIndex (2,5,7),true,(64609/250000)⟩⟩, ⟨.polynomial 121,[35, 20, 34, 659, 38],⟨areaIndex (5,1,8),true,(57389/200000)⟩⟩,
    ⟨.polynomial 113,[30, 48, 669, 21, 630],⟨areaIndex (4,5,7),true,(355309/1000000)⟩⟩, ⟨.polynomial 114,[9, 49, 670, 50, 631],⟨areaIndex (5,6,7),true,(76643/500000)⟩⟩,
    ⟨.polynomial 125,[671, 657, 28, 50, 632],⟨areaIndex (5,7,9),true,(101033/500000)⟩⟩, ⟨.polynomial 15,[19, 671, 683, 34, 645],⟨areaIndex (4,1,6),true,(279599/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(279599/1000000)⟩, ⟨areaIndex (5,7,9),true,(101033/500000)⟩, ⟨areaIndex (5,6,7),true,(76643/500000)⟩,
    ⟨areaIndex (4,5,7),true,(355309/1000000)⟩, ⟨areaIndex (5,1,8),true,(57389/200000)⟩, ⟨areaIndex (2,5,7),true,(64609/250000)⟩,
    ⟨areaIndex (3,5,1),true,(39169/125000)⟩, ⟨areaIndex (4,7,9),true,(144027/1000000)⟩, ⟨areaIndex (2,4,9),true,(214971/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(188119/1000000)⟩, ⟨areaIndex (3,6,7),true,(14297/125000)⟩, ⟨areaIndex (3,1,7),true,(150029/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 98,[40, 672, 684, 6, 646],⟨areaIndex (5,1,6),true,(23871/200000)⟩⟩, ⟨.polynomial 17,[685, 28, 682, 673, 647],⟨areaIndex (1,6,9),true,(211201/1000000)⟩⟩,
    ⟨.polynomial 83,[700, 55, 696, 38, 47],⟨areaIndex (2,5,6),true,(72767/500000)⟩⟩, ⟨.polynomial 99,[687, 29, 39, 675, 21],⟨areaIndex (2,3,6),true,(51061/250000)⟩⟩,
    ⟨.polynomial 99,[688, 30, 40, 676, 627],⟨areaIndex (1,6,8),true,(28887/125000)⟩⟩, ⟨.polynomial 122,[10, 661, 22, 7, 36],⟨areaIndex (2,6,7),true,(171999/1000000)⟩⟩,
    ⟨.polynomial 116,[9, 662, 29, 8, 37],⟨areaIndex (4,6,7),true,(3722/15625)⟩⟩, ⟨.polynomial 126,[9, 660, 8, 663, 38],⟨areaIndex (6,7,9),true,(94751/1000000)⟩⟩,
    ⟨.polynomial 127,[697, 60, 25, 40, 649],⟨areaIndex (3,7,8),true,(154723/1000000)⟩⟩, ⟨.polynomial 100,[50, 13, 28, 34, 650],⟨areaIndex (4,1,8),true,(29917/50000)⟩⟩,
    ⟨.polynomial 24,[51, 66, 29, 671, 639],⟨areaIndex (2,8,9),true,(18429/100000)⟩⟩, ⟨.polynomial 25,[30, 670, 0, 15, 652],⟨areaIndex (1,8,9),true,(7/50)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(7/50)⟩, ⟨areaIndex (2,8,9),true,(18429/100000)⟩, ⟨areaIndex (4,1,8),true,(29917/50000)⟩,
    ⟨areaIndex (3,7,8),true,(154723/1000000)⟩, ⟨areaIndex (6,7,9),true,(94751/1000000)⟩, ⟨areaIndex (4,6,7),true,(3722/15625)⟩,
    ⟨areaIndex (2,6,7),true,(171999/1000000)⟩, ⟨areaIndex (1,6,8),true,(28887/125000)⟩, ⟨areaIndex (2,3,6),true,(51061/250000)⟩,
    ⟨areaIndex (2,5,6),true,(72767/500000)⟩, ⟨areaIndex (1,6,9),true,(211201/1000000)⟩, ⟨areaIndex (5,1,6),true,(23871/200000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 123,[31, 668, 29, 7, 49],⟨areaIndex (1,7,8),true,(207369/1000000)⟩⟩, ⟨.polynomial 117,[46, 1, 42, 674, 642],⟨areaIndex (3,8,9),true,(118167/1000000)⟩⟩,
    ⟨.polynomial 88,[39, 1, 37, 18, 643],⟨areaIndex (5,7,8),true,(272307/1000000)⟩⟩, ⟨.polynomial 72,[5, 671, 38, 10, 643],⟨areaIndex (1,7,8),true,(25981/125000)⟩⟩,
    ⟨.polynomial 28,[24, 4, 697, 677, 40],⟨areaIndex (2,8,9),true,(185751/1000000)⟩⟩, ⟨.polynomial 90,[691, 676, 47, 678, 638],⟨areaIndex (4,5,9),true,(337739/1000000)⟩⟩,
    ⟨.polynomial 35,[14, 702, 690],⟨areaIndex (2,3,1),true,(97561/250000)⟩⟩, ⟨.polynomial 74,[664, 59, 650],⟨areaIndex (2,4,5),false,(207847/250000)⟩⟩,
    ⟨.polynomial 128,[707, 25, 23],⟨areaIndex (2,4,5),true,(141349/200000)⟩⟩, ⟨.polynomial 128,[1, 708, 26],⟨areaIndex (4,5,7),false,(29997/62500)⟩⟩,
    ⟨.polynomial 36,[709, 16, 15],⟨areaIndex (2,4,6),true,(503207/1000000)⟩⟩, ⟨.polynomial 37,[31, 6, 684],⟨areaIndex (2,4,8),true,(246861/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(246861/500000)⟩, ⟨areaIndex (2,4,6),true,(503207/1000000)⟩, ⟨areaIndex (4,5,7),false,(29997/62500)⟩,
    ⟨areaIndex (2,4,5),true,(141349/200000)⟩, ⟨areaIndex (2,4,5),false,(207847/250000)⟩, ⟨areaIndex (2,3,1),true,(97561/250000)⟩,
    ⟨areaIndex (4,5,9),true,(337739/1000000)⟩, ⟨areaIndex (2,8,9),true,(185751/1000000)⟩, ⟨areaIndex (1,7,8),true,(25981/125000)⟩,
    ⟨areaIndex (5,7,8),true,(272307/1000000)⟩, ⟨areaIndex (3,8,9),true,(118167/1000000)⟩, ⟨areaIndex (1,7,8),true,(207369/1000000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 75,[21, 708, 23],⟨areaIndex (2,5,1),true,(357889/1000000)⟩⟩, ⟨.polynomial 76,[709, 19, 683],⟨areaIndex (2,1,7),true,(357999/1000000)⟩⟩,
    ⟨.polynomial 118,[710, 665, 21],⟨areaIndex (2,6,8),false,(603089/1000000)⟩⟩, ⟨.polynomial 38,[0, 44, 683],⟨areaIndex (2,6,7),false,(275519/1000000)⟩⟩,
    ⟨.polynomial 38,[22, 45, 684],⟨areaIndex (2,6,8),true,(499569/1000000)⟩⟩, ⟨.polynomial 129,[23, 51, 21],⟨areaIndex (2,6,9),true,(402711/1000000)⟩⟩,
    ⟨.polynomial 110,[64, 36, 661],⟨areaIndex (3,4,1),true,(77013/100000)⟩⟩, ⟨.polynomial 103,[666, 63, 56],⟨areaIndex (3,4,5),true,(67047/100000)⟩⟩,
    ⟨.polynomial 92,[706, 18, 693],⟨areaIndex (3,4,8),true,(304167/1000000)⟩⟩, ⟨.polynomial 78,[706, 24, 18],⟨areaIndex (3,5,8),true,(52003/100000)⟩⟩,
    ⟨.polynomial 79,[0, 655, 693],⟨areaIndex (3,5,9),true,(466769/1000000)⟩⟩, ⟨.polynomial 39,[46, 26, 19],⟨areaIndex (3,1,8),true,(2563/5000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(2563/5000)⟩, ⟨areaIndex (3,5,9),true,(466769/1000000)⟩, ⟨areaIndex (3,5,8),true,(52003/100000)⟩,
    ⟨areaIndex (3,4,8),true,(304167/1000000)⟩, ⟨areaIndex (3,4,5),true,(67047/100000)⟩, ⟨areaIndex (3,4,1),true,(77013/100000)⟩,
    ⟨areaIndex (2,6,9),true,(402711/1000000)⟩, ⟨areaIndex (2,6,8),true,(499569/1000000)⟩, ⟨areaIndex (2,6,7),false,(275519/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(603089/1000000)⟩, ⟨areaIndex (2,1,7),true,(357999/1000000)⟩, ⟨areaIndex (2,5,1),true,(357889/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 124,[57, 657, 24],⟨areaIndex (3,1,8),false,(605879/1000000)⟩⟩, ⟨.polynomial 124,[1, 658, 25],⟨areaIndex (3,1,9),true,(506339/1000000)⟩⟩,
    ⟨.polynomial 93,[48, 29, 694],⟨areaIndex (3,6,8),true,(362099/1000000)⟩⟩, ⟨.polynomial 95,[21, 700, 698],⟨areaIndex (4,5,8),true,(523739/1000000)⟩⟩,
    ⟨.polynomial 42,[47, 701, 693],⟨areaIndex (4,7,8),true,(330027/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[677, 4, 668, 667, 666, 665],⟨areaIndex (3,1,9),false,(298437/500000)⟩⟩,
    ⟨.polynomial 49,[4, 30],⟨areaIndex (4,1,9),true,(387803/1000000)⟩⟩, ⟨.polynomial 52,[20, 727, 43],⟨areaIndex (2,4,1),true,(437903/500000)⟩⟩,
    ⟨.polynomial 130,[689, 731, 18],⟨areaIndex (4,1,7),false,(539357/1000000)⟩⟩, ⟨.polynomial 96,[729, 16, 40],⟨areaIndex (2,1,8),true,(164733/200000)⟩⟩,
    ⟨.polynomial 1,[730, 16, 44],⟨areaIndex (2,1,9),true,(22091/31250)⟩⟩, ⟨.polynomial 4,[4, 708, 35],⟨areaIndex (4,1,8),true,(620803/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(620803/1000000)⟩, ⟨areaIndex (2,1,9),true,(22091/31250)⟩, ⟨areaIndex (2,1,8),true,(164733/200000)⟩,
    ⟨areaIndex (4,1,7),false,(539357/1000000)⟩, ⟨areaIndex (2,4,1),true,(437903/500000)⟩, ⟨areaIndex (4,1,9),true,(387803/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(298437/500000)⟩, ⟨areaIndex (4,7,8),true,(330027/1000000)⟩, ⟨areaIndex (4,5,8),true,(523739/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(362099/1000000)⟩, ⟨areaIndex (3,1,9),true,(506339/1000000)⟩, ⟨areaIndex (3,1,8),false,(605879/1000000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 5,[29, 31, 737, 1, 687],⟨areaIndex (2,3,9),true,(74543/500000)⟩⟩, ⟨.polynomial 131,[28, 3, 25, 24, 694],⟨areaIndex (2,5,8),true,(11972/15625)⟩⟩,
    ⟨.polynomial 10,[31, 17, 739, 19, 13],⟨areaIndex (2,3,4),true,(78531/250000)⟩⟩, ⟨.polynomial 132,[32, 16, 2, 57, 9],⟨areaIndex (2,3,5),true,(47931/125000)⟩⟩,
    ⟨.polynomial 81,[58, 43, 725, 16, 686],⟨areaIndex (3,1,7),true,(163379/1000000)⟩⟩, ⟨.polynomial 133,[2, 56, 740, 21, 33],⟨areaIndex (3,4,7),true,(104623/500000)⟩⟩,
    ⟨.polynomial 108,[2, 39, 4, 727, 688],⟨areaIndex (2,5,7),true,(74623/250000)⟩⟩, ⟨.polynomial 121,[30, 15, 5, 719, 35],⟨areaIndex (5,1,8),true,(311163/1000000)⟩⟩,
    ⟨.polynomial 134,[31, 41, 1, 0, 697],⟨areaIndex (5,1,7),true,(53089/250000)⟩⟩, ⟨.polynomial 16,[741, 21, 11, 729, 703],⟨areaIndex (1,6,8),true,(242577/1000000)⟩⟩,
    ⟨.polynomial 135,[14, 42, 32, 10, 697],⟨areaIndex (4,1,7),true,(436031/1000000)⟩⟩, ⟨.polynomial 136,[731, 43, 6, 1, 22],⟨areaIndex (1,6,7),true,(24329/250000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(24329/250000)⟩, ⟨areaIndex (4,1,7),true,(436031/1000000)⟩, ⟨areaIndex (1,6,8),true,(242577/1000000)⟩,
    ⟨areaIndex (5,1,7),true,(53089/250000)⟩, ⟨areaIndex (5,1,8),true,(311163/1000000)⟩, ⟨areaIndex (2,5,7),true,(74623/250000)⟩,
    ⟨areaIndex (3,4,7),true,(104623/500000)⟩, ⟨areaIndex (3,1,7),true,(163379/1000000)⟩, ⟨areaIndex (2,3,5),true,(47931/125000)⟩,
    ⟨areaIndex (2,3,4),true,(78531/250000)⟩, ⟨areaIndex (2,5,8),true,(11972/15625)⟩, ⟨areaIndex (2,3,9),true,(74543/500000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 99,[744, 21, 31, 732, 683],⟨areaIndex (1,6,8),true,(245587/1000000)⟩⟩, ⟨.polynomial 137,[748, 46, 6, 20, 39],⟨areaIndex (2,7,8),true,(51603/200000)⟩⟩,
    ⟨.polynomial 69,[36, 718, 0, 2, 34],⟨areaIndex (1,7,8),true,(105987/500000)⟩⟩, ⟨.polynomial 138,[9, 6, 736, 4, 41],⟨areaIndex (3,1,7),true,(17707/100000)⟩⟩,
    ⟨.polynomial 139,[10, 1, 0, 23, 19],⟨areaIndex (3,7,8),true,(190583/1000000)⟩⟩, ⟨.polynomial 123,[19, 721, 3, 4, 38],⟨areaIndex (1,7,8),true,(232081/1000000)⟩⟩,
    ⟨.polynomial 87,[33, 725, 32, 727, 687],⟨areaIndex (4,5,8),true,(104813/200000)⟩⟩, ⟨.polynomial 88,[0, 1, 26, 11, 696],⟨areaIndex (5,7,8),true,(19117/62500)⟩⟩,
    ⟨.polynomial 78,[702, 3, 0],⟨areaIndex (3,5,7),false,(92079/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(92079/1000000)⟩, ⟨areaIndex (5,7,8),true,(19117/62500)⟩, ⟨areaIndex (4,5,8),true,(104813/200000)⟩,
    ⟨areaIndex (1,7,8),true,(232081/1000000)⟩, ⟨areaIndex (3,7,8),true,(190583/1000000)⟩, ⟨areaIndex (3,1,7),true,(17707/100000)⟩,
    ⟨areaIndex (1,7,8),true,(105987/500000)⟩, ⟨areaIndex (2,7,8),true,(51603/200000)⟩, ⟨areaIndex (1,6,8),true,(245587/1000000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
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
  exact false_of_endpoints (l := 742) (u := 0)
    (index := areaIndex (3,5,7)) (low := (93/1000)) (high := (92079/1000000)) hb57
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rpppmpmp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
