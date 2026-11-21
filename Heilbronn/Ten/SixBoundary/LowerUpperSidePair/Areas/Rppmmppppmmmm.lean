module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppppmmmm

/-! Scalar-area row `rppmmppppmmmm` of the six-contact BIRR proof. -/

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

namespace rppmmppppmmmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,8),false,(3391848256/6163609375)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩, ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (2,3,7),false,(4646561/10000000)⟩,
    ⟨areaIndex (2,3,1),false,(5123/10000)⟩, ⟨areaIndex (2,3,5),false,(5123/10000)⟩, ⟨areaIndex (2,3,4),false,(4646561/10000000)⟩,
    ⟨areaIndex (0,8,9),false,(251612522939/806545268375)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,1,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,6),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(93/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(279/1000)⟩,
    ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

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
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (2,3,7) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC046 p),
    cap_seed hs (2,3,1) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cap_seed hs (2,3,5) true ((5123/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (2,3,4) true ((4646561/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (0,8,9) true ((251612522939/806545268375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC044 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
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
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,5) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,7,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,1,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,4) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,1) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,8) 6)

def clause1 : Clause := [(rel1.index facts false).getD []]

def rel2 : Relation := (.fan (0,4,8) 9)

def clause2 : Clause := [(rel2.index facts false).getD []]

def rel3 : Relation := (.fan (2,3,5) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (2,3,1) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (3,4,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,4,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨0,4,1,6,9⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨0,4,6,8,9⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,0,5,1,6⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,7,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨5,3,1,6,8⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨5,4,1,6,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨1,0,2,4,5⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨1,3,5,6,8⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨6,0,2,5,1⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨6,0,3,5,1⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨6,0,5,1,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨6,2,3,5,1⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨6,2,4,1,7⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨6,3,5,1,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,0,2,3,4⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.affine (0,3,4,8))

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.affine (0,4,5,1))

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.affine (0,4,6,8))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (0,4,8,9))

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.affine (0,5,6,8))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (2,3,1,6))

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.affine (2,3,7,8))

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.affine (2,4,6,7))

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.affine (4,5,8,9))

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.affine (4,1,6,7))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (4,6,8,9))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (4,7,8,9))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.quad (3,8,4,1) [7, 9] false)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (0,5,9) 6)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (0,1,9) 6)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (0,7,9) 6)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨0,3,4,5,7⟩)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨0,3,4,6,9⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨3,0,2,4,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨3,0,2,1,6⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨3,0,4,1,6⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,0,4,8,9⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨4,0,3,8,9⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨4,3,6,8,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨7,2,3,4,6⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.affine (0,3,5,6))

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.affine (0,3,1,6))

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.affine (0,3,6,7))

def clause61 : Clause := [(rel61.index facts false).getD []]

def rel62 : Relation := (.affine (0,1,6,8))

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.affine (2,3,5,6))

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.affine (3,4,1,7))

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.fan (0,4,9) 6)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.fan (4,6,8) 9)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨0,3,4,5,1⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨0,4,5,6,9⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨0,4,6,7,9⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨3,0,2,5,6⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.plucker ⟨1,0,3,5,7⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.plucker ⟨1,0,3,6,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨6,0,4,5,9⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨8,0,4,5,6⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.affine (0,4,6,9))

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.affine (0,5,1,7))

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.affine (4,5,1,6))

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.affine (4,5,1,8))

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨0,3,4,8,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨6,0,4,1,9⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨0,4,5,1,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,3,4,5,6⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.affine (0,3,8,9))

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.affine (0,4,5,8))

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.affine (3,5,1,6))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.affine (3,5,8,9))

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.affine (4,5,6,8))

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨0,3,5,1,6⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨0,3,5,8,9⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨0,5,1,6,8⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.plucker ⟨3,0,5,6,9⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨5,0,3,6,8⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨6,0,3,4,5⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨6,0,3,4,9⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 false (by decide) (by decide +kernel),
    equation_clause hs rel2 false (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,1) [7, 9] false (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 false (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[23, 78, 44],⟨areaIndex (0,1,6),false,(12727/40000)⟩⟩, ⟨.polynomial 1,[21, 75, 66],⟨areaIndex (4,6,8),false,(269733/500000)⟩⟩,
    ⟨.polynomial 2,[22, 64, 34],⟨areaIndex (0,4,9),false,(269733/500000)⟩⟩, ⟨.polynomial 3,[19, 62, 56],⟨areaIndex (3,5,6),false,(3263/10000)⟩⟩,
    ⟨.polynomial 4,[19, 63, 48],⟨areaIndex (2,1,6),false,(3263/10000)⟩⟩, ⟨.polynomial 5,[15, 51, 37],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 6,[89, 79, 88, 82, 31],⟨areaIndex (0,2,8),true,(114449/1000000)⟩⟩, ⟨.polynomial 7,[82, 71, 81, 74, 4],⟨areaIndex (0,1,6),true,(19239/200000)⟩⟩,
    ⟨.polynomial 8,[82, 70, 81, 72, 5],⟨areaIndex (0,6,8),true,(135673/1000000)⟩⟩, ⟨.polynomial 9,[88, 53, 87, 54, 32],⟨areaIndex (3,5,6),true,(6433/62500)⟩⟩,
    ⟨.polynomial 10,[71, 57, 67, 60, 27],⟨areaIndex (3,5,8),true,(186137/1000000)⟩⟩, ⟨.polynomial 11,[71, 58, 68, 60, 19],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (3,5,8),true,(186137/1000000)⟩, ⟨areaIndex (3,5,6),true,(6433/62500)⟩,
    ⟨areaIndex (0,6,8),true,(135673/1000000)⟩, ⟨areaIndex (0,1,6),true,(19239/200000)⟩, ⟨areaIndex (0,2,8),true,(114449/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(146261/1000000)⟩, ⟨areaIndex (2,1,6),false,(3263/10000)⟩, ⟨areaIndex (3,5,6),false,(3263/10000)⟩,
    ⟨areaIndex (0,4,9),false,(269733/500000)⟩, ⟨areaIndex (4,6,8),false,(269733/500000)⟩, ⟨areaIndex (0,1,6),false,(12727/40000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 11,[72, 59, 69, 61, 29],⟨areaIndex (3,1,8),true,(44673/200000)⟩⟩, ⟨.polynomial 12,[71, 60, 70, 61, 30],⟨areaIndex (3,7,8),true,(186137/1000000)⟩⟩,
    ⟨.polynomial 13,[89, 51, 87, 52, 19],⟨areaIndex (0,4,5),true,(48537/250000)⟩⟩, ⟨.polynomial 14,[3, 48, 69, 62, 27],⟨areaIndex (3,4,7),true,(95803/500000)⟩⟩,
    ⟨.polynomial 15,[87, 53, 85, 54, 38],⟨areaIndex (5,1,8),true,(8569/62500)⟩⟩, ⟨.polynomial 16,[7, 0, 6, 48, 26],⟨areaIndex (5,6,8),true,(53607/500000)⟩⟩,
    ⟨.polynomial 17,[56, 0, 55, 49, 22],⟨areaIndex (4,5,6),true,(15957/100000)⟩⟩, ⟨.polynomial 18,[100, 57, 90, 75, 30],⟨areaIndex (0,4,1),true,(20523/62500)⟩⟩,
    ⟨.polynomial 19,[64, 3, 7, 51, 29],⟨areaIndex (1,6,8),true,(60933/500000)⟩⟩, ⟨.polynomial 20,[101, 52, 13, 74, 16],⟨areaIndex (0,5,6),true,(21387/200000)⟩⟩,
    ⟨.polynomial 21,[100, 53, 0, 66, 18],⟨areaIndex (0,1,6),true,(27499/250000)⟩⟩, ⟨.polynomial 21,[101, 54, 1, 67, 22],⟨areaIndex (3,5,6),true,(22561/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(22561/200000)⟩, ⟨areaIndex (0,1,6),true,(27499/250000)⟩, ⟨areaIndex (0,5,6),true,(21387/200000)⟩,
    ⟨areaIndex (1,6,8),true,(60933/500000)⟩, ⟨areaIndex (0,4,1),true,(20523/62500)⟩, ⟨areaIndex (4,5,6),true,(15957/100000)⟩,
    ⟨areaIndex (5,6,8),true,(53607/500000)⟩, ⟨areaIndex (5,1,8),true,(8569/62500)⟩, ⟨areaIndex (3,4,7),true,(95803/500000)⟩,
    ⟨areaIndex (0,4,5),true,(48537/250000)⟩, ⟨areaIndex (3,7,8),true,(186137/1000000)⟩, ⟨areaIndex (3,1,8),true,(44673/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 22,[2, 3, 15, 55, 23],⟨areaIndex (5,6,8),true,(79963/500000)⟩⟩, ⟨.polynomial 23,[84, 56, 78, 69, 21],⟨areaIndex (2,1,6),true,(4241/40000)⟩⟩,
    ⟨.polynomial 24,[81, 54, 78, 62, 21],⟨areaIndex (4,6,7),true,(4241/40000)⟩⟩, ⟨.polynomial 25,[71, 2, 68, 58, 23],⟨areaIndex (1,6,8),true,(125099/1000000)⟩⟩,
    ⟨.polynomial 26,[80, 14, 79, 70, 42],⟨areaIndex (6,7,8),true,(11637/125000)⟩⟩, ⟨.polynomial 27,[22, 76, 102, 86, 41],⟨areaIndex (0,3,8),true,(74183/500000)⟩⟩,
    ⟨.polynomial 28,[0, 64, 21, 77, 50],⟨areaIndex (3,6,8),true,(21847/200000)⟩⟩, ⟨.polynomial 29,[104, 58, 22, 63, 29],⟨areaIndex (0,8,9),true,(143029/1000000)⟩⟩,
    ⟨.polynomial 30,[104, 61, 100, 64, 50],⟨areaIndex (4,5,9),true,(83173/500000)⟩⟩, ⟨.polynomial 31,[105, 59, 96, 65, 51],⟨areaIndex (4,7,9),true,(83173/500000)⟩⟩,
    ⟨.polynomial 32,[80, 61, 74, 66, 28],⟨areaIndex (4,6,9),true,(29567/250000)⟩⟩, ⟨.polynomial 33,[5, 108, 45],⟨areaIndex (0,3,4),true,(102021/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(102021/200000)⟩, ⟨areaIndex (4,6,9),true,(29567/250000)⟩, ⟨areaIndex (4,7,9),true,(83173/500000)⟩,
    ⟨areaIndex (4,5,9),true,(83173/500000)⟩, ⟨areaIndex (0,8,9),true,(143029/1000000)⟩, ⟨areaIndex (3,6,8),true,(21847/200000)⟩,
    ⟨areaIndex (0,3,8),true,(74183/500000)⟩, ⟨areaIndex (6,7,8),true,(11637/125000)⟩, ⟨areaIndex (1,6,8),true,(125099/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(4241/40000)⟩, ⟨areaIndex (2,1,6),true,(4241/40000)⟩, ⟨areaIndex (5,6,8),true,(79963/500000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 34,[57, 107, 43],⟨areaIndex (0,4,5),false,(181157/250000)⟩⟩, ⟨.polynomial 35,[111, 57, 28],⟨areaIndex (4,6,8),false,(496793/1000000)⟩⟩,
    ⟨.polynomial 36,[58, 6, 70],⟨areaIndex (0,4,9),false,(489437/1000000)⟩⟩, ⟨.polynomial 37,[17, 30, 14],⟨areaIndex (0,5,8),true,(201267/500000)⟩⟩,
    ⟨.polynomial 38,[99, 14, 84],⟨areaIndex (2,3,1),true,(11681/40000)⟩⟩, ⟨.polynomial 39,[99, 54, 27],⟨areaIndex (2,7,8),true,(325637/1000000)⟩⟩,
    ⟨.polynomial 40,[97, 94, 15],⟨areaIndex (2,4,7),true,(11681/40000)⟩⟩, ⟨.polynomial 41,[10, 75, 72],⟨areaIndex (4,5,8),true,(176173/500000)⟩⟩,
    ⟨.polynomial 42,[79, 17, 72],⟨areaIndex (4,1,6),true,(11681/40000)⟩⟩, ⟨.polynomial 43,[10, 77, 72],⟨areaIndex (4,6,8),true,(76067/250000)⟩⟩,
    ⟨.polynomial 44,[12, 78, 72],⟨areaIndex (4,7,8),true,(176173/500000)⟩⟩, ⟨.polynomial 45,[57],⟨areaIndex (3,4,1),true,(411739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,1),true,(411739/1000000)⟩, ⟨areaIndex (4,7,8),true,(176173/500000)⟩, ⟨areaIndex (4,6,8),true,(76067/250000)⟩,
    ⟨areaIndex (4,1,6),true,(11681/40000)⟩, ⟨areaIndex (4,5,8),true,(176173/500000)⟩, ⟨areaIndex (2,4,7),true,(11681/40000)⟩,
    ⟨areaIndex (2,7,8),true,(325637/1000000)⟩, ⟨areaIndex (2,3,1),true,(11681/40000)⟩, ⟨areaIndex (0,5,8),true,(201267/500000)⟩,
    ⟨areaIndex (0,4,9),false,(489437/1000000)⟩, ⟨areaIndex (4,6,8),false,(496793/1000000)⟩, ⟨areaIndex (0,4,5),false,(181157/250000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[12, 18, 51, 50, 49, 48],⟨areaIndex (0,3,9),true,(179583/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[19, 69, 52, 51, 50, 49],⟨areaIndex (0,8,9),false,(144647/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[26, 31, 25, 53, 52, 51, 50],⟨areaIndex (5,6,9),true,(13841/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[95, 6, 23, 54, 53, 52, 51],⟨areaIndex (1,6,9),true,(156033/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[94, 25, 23, 55, 54, 53, 52],⟨areaIndex (6,7,9),true,(48289/500000)⟩⟩, ⟨.polynomial 46,[31, 117, 2],⟨areaIndex (0,5,9),true,(67669/200000)⟩⟩,
    ⟨.polynomial 47,[31, 118, 2],⟨areaIndex (0,1,9),true,(359029/1000000)⟩⟩, ⟨.polynomial 48,[121, 119, 2],⟨areaIndex (0,7,9),true,(141289/500000)⟩⟩,
    ⟨.polynomial 49,[20, 126, 133, 41, 80],⟨areaIndex (0,4,7),true,(82473/500000)⟩⟩, ⟨.polynomial 50,[21, 121, 8, 131, 18],⟨areaIndex (0,3,6),true,(2621/20000)⟩⟩,
    ⟨.polynomial 7,[38, 122, 132, 3, 19],⟨areaIndex (0,1,6),true,(26123/200000)⟩⟩, ⟨.polynomial 8,[133, 27, 132, 123, 20],⟨areaIndex (0,6,8),true,(159047/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(159047/1000000)⟩, ⟨areaIndex (0,1,6),true,(26123/200000)⟩, ⟨areaIndex (0,3,6),true,(2621/20000)⟩,
    ⟨areaIndex (0,4,7),true,(82473/500000)⟩, ⟨areaIndex (0,7,9),true,(141289/500000)⟩, ⟨areaIndex (0,1,9),true,(359029/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(67669/200000)⟩, ⟨areaIndex (6,7,9),true,(48289/500000)⟩, ⟨areaIndex (1,6,9),true,(156033/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(13841/100000)⟩, ⟨areaIndex (0,8,9),false,(144647/500000)⟩, ⟨areaIndex (0,3,9),true,(179583/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 51,[143, 107, 24, 117, 77],⟨areaIndex (0,3,8),true,(157937/1000000)⟩⟩, ⟨.polynomial 52,[144, 105, 3, 20, 84],⟨areaIndex (2,3,6),true,(4653/50000)⟩⟩,
    ⟨.polynomial 53,[26, 106, 4, 14, 85],⟨areaIndex (3,4,6),true,(201117/1000000)⟩⟩, ⟨.polynomial 54,[27, 102, 2, 109, 73],⟨areaIndex (0,3,9),true,(37397/200000)⟩⟩,
    ⟨.polynomial 11,[23, 111, 121, 16, 81],⟨areaIndex (3,1,8),true,(257753/1000000)⟩⟩, ⟨.polynomial 12,[123, 112, 122, 49, 82],⟨areaIndex (3,7,8),true,(205873/1000000)⟩⟩,
    ⟨.polynomial 55,[30, 19, 9, 113, 86],⟨areaIndex (3,4,7),true,(19449/62500)⟩⟩, ⟨.polynomial 56,[31, 99, 140, 113, 77],⟨areaIndex (0,4,9),true,(33703/100000)⟩⟩,
    ⟨.polynomial 57,[5, 100, 114, 22, 78],⟨areaIndex (4,6,9),true,(141457/1000000)⟩⟩, ⟨.polynomial 15,[140, 25, 29, 107, 73],⟨areaIndex (0,4,5),true,(30833/125000)⟩⟩,
    ⟨.polynomial 15,[141, 26, 30, 108, 33],⟨areaIndex (5,1,8),true,(187323/1000000)⟩⟩, ⟨.polynomial 17,[109, 46, 27, 102, 75],⟨areaIndex (4,5,6),true,(6427/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(6427/31250)⟩, ⟨areaIndex (5,1,8),true,(187323/1000000)⟩, ⟨areaIndex (0,4,5),true,(30833/125000)⟩,
    ⟨areaIndex (4,6,9),true,(141457/1000000)⟩, ⟨areaIndex (0,4,9),true,(33703/100000)⟩, ⟨areaIndex (3,4,7),true,(19449/62500)⟩,
    ⟨areaIndex (3,7,8),true,(205873/1000000)⟩, ⟨areaIndex (3,1,8),true,(257753/1000000)⟩, ⟨areaIndex (0,3,9),true,(37397/200000)⟩,
    ⟨areaIndex (3,4,6),true,(201117/1000000)⟩, ⟨areaIndex (2,3,6),true,(4653/50000)⟩, ⟨areaIndex (0,3,8),true,(157937/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 19,[116, 1, 7, 103, 81],⟨areaIndex (1,6,8),true,(72511/500000)⟩⟩, ⟨.polynomial 20,[153, 104, 14, 126, 68],⟨areaIndex (0,5,6),true,(23349/200000)⟩⟩,
    ⟨.polynomial 21,[16, 105, 0, 118, 70],⟨areaIndex (0,1,6),true,(145327/1000000)⟩⟩, ⟨.polynomial 21,[17, 106, 1, 119, 74],⟨areaIndex (3,5,6),true,(74519/500000)⟩⟩,
    ⟨.polynomial 22,[2, 3, 16, 107, 75],⟨areaIndex (5,6,8),true,(48169/250000)⟩⟩, ⟨.polynomial 23,[15, 108, 130, 121, 73],⟨areaIndex (2,1,6),true,(26519/250000)⟩⟩,
    ⟨.polynomial 25,[122, 1, 47, 109, 74],⟨areaIndex (1,6,8),true,(29663/200000)⟩⟩, ⟨.polynomial 58,[36, 121, 131, 12, 93],⟨areaIndex (4,6,7),true,(120731/1000000)⟩⟩,
    ⟨.polynomial 26,[132, 14, 38, 122, 94],⟨areaIndex (6,7,8),true,(5319/50000)⟩⟩, ⟨.polynomial 28,[20, 35, 21, 128, 101],⟨areaIndex (3,6,8),true,(63703/500000)⟩⟩,
    ⟨.polynomial 29,[155, 109, 22, 114, 44],⟨areaIndex (0,8,9),true,(159691/1000000)⟩⟩, ⟨.polynomial 30,[15, 112, 29, 115, 33],⟨areaIndex (4,5,9),true,(108557/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(108557/500000)⟩, ⟨areaIndex (0,8,9),true,(159691/1000000)⟩, ⟨areaIndex (3,6,8),true,(63703/500000)⟩,
    ⟨areaIndex (6,7,8),true,(5319/50000)⟩, ⟨areaIndex (4,6,7),true,(120731/1000000)⟩, ⟨areaIndex (1,6,8),true,(29663/200000)⟩,
    ⟨areaIndex (2,1,6),true,(26519/250000)⟩, ⟨areaIndex (5,6,8),true,(48169/250000)⟩, ⟨areaIndex (3,5,6),true,(74519/500000)⟩,
    ⟨areaIndex (0,1,6),true,(145327/1000000)⟩, ⟨areaIndex (0,5,6),true,(23349/200000)⟩, ⟨areaIndex (1,6,8),true,(72511/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 31,[16, 110, 28, 116, 34],⟨areaIndex (4,7,9),true,(99593/500000)⟩⟩, ⟨.polynomial 33,[24, 158, 95],⟨areaIndex (0,3,4),true,(129919/250000)⟩⟩,
    ⟨.polynomial 59,[110, 28, 10],⟨areaIndex (0,5,6),false,(41989/125000)⟩⟩, ⟨.polynomial 60,[29, 12, 131],⟨areaIndex (0,3,1),true,(369377/1000000)⟩⟩,
    ⟨.polynomial 60,[111, 30, 132],⟨areaIndex (0,1,6),false,(2241/8000)⟩⟩, ⟨.polynomial 61,[31, 155, 131],⟨areaIndex (0,3,7),true,(6341/20000)⟩⟩,
    ⟨.polynomial 35,[164, 110, 30],⟨areaIndex (4,6,8),false,(473419/1000000)⟩⟩, ⟨.polynomial 36,[111, 8, 123],⟨areaIndex (0,4,9),false,(18911/40000)⟩⟩,
    ⟨.polynomial 62,[17, 32, 13],⟨areaIndex (0,1,8),true,(452689/1000000)⟩⟩, ⟨.polynomial 63,[31, 146, 17],⟨areaIndex (2,3,5),true,(167549/500000)⟩⟩,
    ⟨.polynomial 63,[110, 32, 147],⟨areaIndex (3,5,6),false,(2039/6250)⟩⟩, ⟨.polynomial 38,[33, 17, 139],⟨areaIndex (2,3,1),true,(36517/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(36517/125000)⟩, ⟨areaIndex (3,5,6),false,(2039/6250)⟩, ⟨areaIndex (2,3,5),true,(167549/500000)⟩,
    ⟨areaIndex (0,1,8),true,(452689/1000000)⟩, ⟨areaIndex (0,4,9),false,(18911/40000)⟩, ⟨areaIndex (4,6,8),false,(473419/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(6341/20000)⟩, ⟨areaIndex (0,1,6),false,(2241/8000)⟩, ⟨areaIndex (0,3,1),true,(369377/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(41989/125000)⟩, ⟨areaIndex (0,3,4),true,(129919/250000)⟩, ⟨areaIndex (4,7,9),true,(99593/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 64,[29, 139, 131],⟨areaIndex (3,4,1),true,(15537/31250)⟩⟩, ⟨.polynomial 41,[13, 129, 126],⟨areaIndex (4,5,8),true,(201557/500000)⟩⟩,
    ⟨.polynomial 42,[133, 18, 126],⟨areaIndex (4,1,6),true,(306731/1000000)⟩⟩, ⟨.polynomial 43,[30, 131, 126],⟨areaIndex (4,6,8),true,(327457/1000000)⟩⟩,
    ⟨.polynomial 44,[15, 132, 126],⟨areaIndex (4,7,8),true,(192593/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[40, 121, 104, 103, 102, 101],⟨areaIndex (0,8,9),false,(71671/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[39, 2, 105, 104, 103, 102],⟨areaIndex (4,6,9),true,(36039/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[27, 31, 26, 106, 105, 104, 103],⟨areaIndex (5,6,9),true,(88191/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[148, 5, 25, 107, 106, 105, 104],⟨areaIndex (1,6,9),true,(20797/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[147, 25, 24, 108, 107, 106, 105],⟨areaIndex (6,7,9),true,(26053/250000)⟩⟩,
    ⟨.polynomial 65,[14, 180, 170],⟨areaIndex (4,6,9),false,(11471/40000)⟩⟩, ⟨.polynomial 46,[33, 171, 3],⟨areaIndex (0,5,9),true,(386127/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(386127/1000000)⟩, ⟨areaIndex (4,6,9),false,(11471/40000)⟩, ⟨areaIndex (6,7,9),true,(26053/250000)⟩,
    ⟨areaIndex (1,6,9),true,(20797/125000)⟩, ⟨areaIndex (5,6,9),true,(88191/500000)⟩, ⟨areaIndex (4,6,9),true,(36039/250000)⟩,
    ⟨areaIndex (0,8,9),false,(71671/250000)⟩, ⟨areaIndex (4,7,8),true,(192593/500000)⟩, ⟨areaIndex (4,6,8),true,(327457/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(306731/1000000)⟩, ⟨areaIndex (4,5,8),true,(201557/500000)⟩, ⟨areaIndex (3,4,1),true,(15537/31250)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 47,[33, 172, 3],⟨areaIndex (0,1,9),true,(404703/1000000)⟩⟩, ⟨.polynomial 48,[175, 173, 3],⟨areaIndex (0,7,9),true,(72553/250000)⟩⟩,
    ⟨.polynomial 66,[7, 142, 137],⟨areaIndex (4,6,8),true,(82539/250000)⟩⟩, ⟨.polynomial 67,[25, 182, 23, 41, 135],⟨areaIndex (0,4,1),true,(383281/1000000)⟩⟩,
    ⟨.polynomial 49,[26, 182, 22, 42, 136],⟨areaIndex (0,4,7),true,(205413/1000000)⟩⟩, ⟨.polynomial 50,[27, 177, 49, 187, 21],⟨areaIndex (0,3,6),true,(139007/1000000)⟩⟩,
    ⟨.polynomial 68,[44, 178, 188, 6, 22],⟨areaIndex (0,5,6),true,(31119/250000)⟩⟩, ⟨.polynomial 7,[3, 179, 189, 6, 23],⟨areaIndex (0,1,6),true,(31001/200000)⟩⟩,
    ⟨.polynomial 69,[190, 6, 3, 180, 24],⟨areaIndex (0,6,7),true,(48747/500000)⟩⟩, ⟨.polynomial 8,[191, 34, 190, 181, 25],⟨areaIndex (0,6,8),true,(16793/100000)⟩⟩,
    ⟨.polynomial 51,[201, 165, 32, 175, 135],⟨areaIndex (0,3,8),true,(159853/1000000)⟩⟩, ⟨.polynomial 70,[202, 43, 5, 25, 143],⟨areaIndex (2,3,6),true,(98119/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(98119/1000000)⟩, ⟨areaIndex (0,3,8),true,(159853/1000000)⟩, ⟨areaIndex (0,6,8),true,(16793/100000)⟩,
    ⟨areaIndex (0,6,7),true,(48747/500000)⟩, ⟨areaIndex (0,1,6),true,(31001/200000)⟩, ⟨areaIndex (0,5,6),true,(31119/250000)⟩,
    ⟨areaIndex (0,3,6),true,(139007/1000000)⟩, ⟨areaIndex (0,4,7),true,(205413/1000000)⟩, ⟨areaIndex (0,4,1),true,(383281/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(82539/250000)⟩, ⟨areaIndex (0,7,9),true,(72553/250000)⟩, ⟨areaIndex (0,1,9),true,(404703/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 53,[34, 164, 6, 23, 143],⟨areaIndex (3,4,6),true,(116469/500000)⟩⟩, ⟨.polynomial 54,[35, 160, 2, 167, 131],⟨areaIndex (0,3,9),true,(951/5000)⟩⟩,
    ⟨.polynomial 11,[26, 169, 179, 25, 139],⟨areaIndex (3,1,8),true,(274921/1000000)⟩⟩, ⟨.polynomial 55,[37, 22, 10, 170, 143],⟨areaIndex (3,4,7),true,(354919/1000000)⟩⟩,
    ⟨.polynomial 56,[38, 156, 197, 170, 134],⟨areaIndex (0,4,9),true,(339709/1000000)⟩⟩, ⟨.polynomial 13,[13, 27, 198, 163, 130],⟨areaIndex (0,4,5),true,(149343/500000)⟩⟩,
    ⟨.polynomial 57,[5, 158, 172, 15, 136],⟨areaIndex (4,6,9),true,(15761/100000)⟩⟩, ⟨.polynomial 71,[3, 159, 173, 26, 137],⟨areaIndex (4,7,9),true,(51789/250000)⟩⟩,
    ⟨.polynomial 17,[166, 51, 30, 159, 132],⟨areaIndex (4,5,6),true,(118469/500000)⟩⟩, ⟨.polynomial 72,[41, 159, 200, 172, 138],⟨areaIndex (0,1,7),true,(3059/31250)⟩⟩,
    ⟨.polynomial 73,[14, 7, 37, 174, 153],⟨areaIndex (1,6,8),true,(6721/40000)⟩⟩, ⟨.polynomial 20,[211, 162, 15, 184, 44],⟨areaIndex (2,1,6),true,(120157/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(120157/1000000)⟩, ⟨areaIndex (1,6,8),true,(6721/40000)⟩, ⟨areaIndex (0,1,7),true,(3059/31250)⟩,
    ⟨areaIndex (4,5,6),true,(118469/500000)⟩, ⟨areaIndex (4,7,9),true,(51789/250000)⟩, ⟨areaIndex (4,6,9),true,(15761/100000)⟩,
    ⟨areaIndex (0,4,5),true,(149343/500000)⟩, ⟨areaIndex (0,4,9),true,(339709/1000000)⟩, ⟨areaIndex (3,4,7),true,(354919/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(274921/1000000)⟩, ⟨areaIndex (0,3,9),true,(951/5000)⟩, ⟨areaIndex (3,4,6),true,(116469/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 21,[18, 163, 17, 176, 43],⟨areaIndex (3,5,6),true,(89887/500000)⟩⟩, ⟨.polynomial 74,[207, 29, 197, 4, 26],⟨areaIndex (0,5,6),true,(67019/500000)⟩⟩,
    ⟨.polynomial 22,[0, 3, 16, 165, 45],⟨areaIndex (5,6,8),true,(123827/500000)⟩⟩, ⟨.polynomial 25,[179, 0, 53, 166, 40],⟨areaIndex (1,6,8),true,(35911/200000)⟩⟩,
    ⟨.polynomial 28,[17, 25, 18, 183, 156],⟨areaIndex (3,6,8),true,(13733/100000)⟩⟩, ⟨.polynomial 75,[210, 2, 19, 39, 46],⟨areaIndex (0,5,8),true,(101207/200000)⟩⟩,
    ⟨.polynomial 75,[157, 47, 20, 40, 211],⟨areaIndex (5,6,8),false,(230391/500000)⟩⟩, ⟨.polynomial 76,[212, 168, 1, 171, 145],⟨areaIndex (0,8,9),true,(169573/1000000)⟩⟩,
    ⟨.polynomial 30,[15, 169, 32, 172, 38],⟨areaIndex (4,5,9),true,(11773/50000)⟩⟩, ⟨.polynomial 33,[22, 214, 151],⟨areaIndex (0,3,4),true,(65199/125000)⟩⟩,
    ⟨.polynomial 59,[166, 28, 9],⟨areaIndex (0,5,6),false,(297219/1000000)⟩⟩, ⟨.polynomial 60,[29, 27, 187],⟨areaIndex (0,3,1),true,(96753/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(96753/250000)⟩, ⟨areaIndex (0,5,6),false,(297219/1000000)⟩, ⟨areaIndex (0,3,4),true,(65199/125000)⟩,
    ⟨areaIndex (4,5,9),true,(11773/50000)⟩, ⟨areaIndex (0,8,9),true,(169573/1000000)⟩, ⟨areaIndex (5,6,8),false,(230391/500000)⟩,
    ⟨areaIndex (0,5,8),true,(101207/200000)⟩, ⟨areaIndex (3,6,8),true,(13733/100000)⟩, ⟨areaIndex (1,6,8),true,(35911/200000)⟩,
    ⟨areaIndex (5,6,8),true,(123827/500000)⟩, ⟨areaIndex (0,5,6),true,(67019/500000)⟩, ⟨areaIndex (3,5,6),true,(89887/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 60,[167, 30, 188],⟨areaIndex (0,1,6),false,(34021/125000)⟩⟩, ⟨.polynomial 61,[31, 28, 187],⟨areaIndex (0,3,7),true,(329501/1000000)⟩⟩,
    ⟨.polynomial 35,[220, 166, 28],⟨areaIndex (4,6,8),false,(58067/125000)⟩⟩, ⟨.polynomial 77,[221, 211, 20],⟨areaIndex (0,4,9),true,(34361/100000)⟩⟩,
    ⟨.polynomial 36,[168, 8, 180],⟨areaIndex (0,4,9),false,(462893/1000000)⟩⟩, ⟨.polynomial 78,[219, 19, 179],⟨areaIndex (0,5,1),true,(17743/62500)⟩⟩,
    ⟨.polynomial 62,[34, 32, 14],⟨areaIndex (0,1,8),true,(50249/100000)⟩⟩, ⟨.polynomial 63,[31, 204, 18],⟨areaIndex (2,3,5),true,(370893/1000000)⟩⟩,
    ⟨.polynomial 63,[168, 32, 205],⟨areaIndex (3,5,6),false,(321181/1000000)⟩⟩, ⟨.polynomial 38,[33, 21, 197],⟨areaIndex (2,3,1),true,(77819/250000)⟩⟩,
    ⟨.polynomial 64,[30, 197, 189],⟨areaIndex (3,4,1),true,(540919/1000000)⟩⟩, ⟨.polynomial 79,[162, 26, 186],⟨areaIndex (4,1,6),true,(13231/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(13231/40000)⟩, ⟨areaIndex (3,4,1),true,(540919/1000000)⟩, ⟨areaIndex (2,3,1),true,(77819/250000)⟩,
    ⟨areaIndex (3,5,6),false,(321181/1000000)⟩, ⟨areaIndex (2,3,5),true,(370893/1000000)⟩, ⟨areaIndex (0,1,8),true,(50249/100000)⟩,
    ⟨areaIndex (0,5,1),true,(17743/62500)⟩, ⟨areaIndex (0,4,9),false,(462893/1000000)⟩, ⟨areaIndex (0,4,9),true,(34361/100000)⟩,
    ⟨areaIndex (4,6,8),false,(58067/125000)⟩, ⟨areaIndex (0,3,7),true,(329501/1000000)⟩, ⟨areaIndex (0,1,6),false,(34021/125000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 80,[163, 58, 161],⟨areaIndex (5,1,8),false,(515419/1000000)⟩⟩, ⟨.polynomial 41,[16, 189, 186],⟨areaIndex (4,5,8),true,(21073/50000)⟩⟩,
    ⟨.polynomial 43,[31, 190, 185],⟨areaIndex (4,6,8),true,(34361/100000)⟩⟩, ⟨.polynomial 44,[31, 191, 185],⟨areaIndex (4,7,8),true,(98289/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[41, 180, 163, 162, 161, 160],⟨areaIndex (0,8,9),false,(286161/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[28, 32, 26, 164, 163, 162, 161],⟨areaIndex (5,6,9),true,(53469/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[206, 6, 26, 165, 164, 163, 162],⟨areaIndex (1,6,9),true,(181453/1000000)⟩⟩, ⟨.polynomial 65,[14, 237, 227],⟨areaIndex (4,6,9),false,(276893/1000000)⟩⟩,
    ⟨.polynomial 46,[30, 228, 2],⟨areaIndex (0,5,9),true,(220457/500000)⟩⟩, ⟨.polynomial 47,[49, 229, 2],⟨areaIndex (0,1,9),true,(214729/500000)⟩⟩,
    ⟨.polynomial 67,[24, 16, 22, 40, 190],⟨areaIndex (0,4,1),true,(428033/1000000)⟩⟩, ⟨.polynomial 49,[25, 237, 21, 41, 191],⟨areaIndex (0,4,7),true,(47703/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(47703/200000)⟩, ⟨areaIndex (0,4,1),true,(428033/1000000)⟩, ⟨areaIndex (0,1,9),true,(214729/500000)⟩,
    ⟨areaIndex (0,5,9),true,(220457/500000)⟩, ⟨areaIndex (4,6,9),false,(276893/1000000)⟩, ⟨areaIndex (1,6,9),true,(181453/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(53469/250000)⟩, ⟨areaIndex (0,8,9),false,(286161/1000000)⟩, ⟨areaIndex (4,7,8),true,(98289/250000)⟩,
    ⟨areaIndex (4,6,8),true,(34361/100000)⟩, ⟨areaIndex (4,5,8),true,(21073/50000)⟩, ⟨areaIndex (5,1,8),false,(515419/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 50,[26, 232, 46, 242, 19],⟨areaIndex (0,3,6),true,(71503/500000)⟩⟩, ⟨.polynomial 81,[27, 29, 50, 21, 189],⟨areaIndex (0,3,9),true,(197631/1000000)⟩⟩,
    ⟨.polynomial 68,[44, 234, 244, 5, 21],⟨areaIndex (0,5,6),true,(148593/1000000)⟩⟩, ⟨.polynomial 7,[4, 235, 245, 5, 22],⟨areaIndex (0,1,6),true,(86139/500000)⟩⟩,
    ⟨.polynomial 8,[246, 32, 245, 236, 23],⟨areaIndex (0,6,8),true,(347/2000)⟩⟩, ⟨.polynomial 51,[256, 220, 31, 230, 190],⟨areaIndex (0,3,8),true,(40059/250000)⟩⟩,
    ⟨.polynomial 70,[257, 41, 5, 22, 198],⟨areaIndex (2,3,6),true,(28311/250000)⟩⟩, ⟨.polynomial 11,[21, 222, 232, 20, 192],⟨areaIndex (3,1,8),true,(295167/1000000)⟩⟩,
    ⟨.polynomial 55,[34, 16, 8, 223, 196],⟨areaIndex (3,4,7),true,(374397/1000000)⟩⟩, ⟨.polynomial 13,[10, 19, 250, 215, 182],⟨areaIndex (0,4,5),true,(333993/1000000)⟩⟩,
    ⟨.polynomial 17,[216, 43, 20, 209, 21],⟨areaIndex (4,5,6),true,(34103/125000)⟩⟩, ⟨.polynomial 72,[35, 209, 29, 222, 188],⟨areaIndex (0,1,7),true,(12661/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12661/125000)⟩, ⟨areaIndex (4,5,6),true,(34103/125000)⟩, ⟨areaIndex (0,4,5),true,(333993/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(374397/1000000)⟩, ⟨areaIndex (3,1,8),true,(295167/1000000)⟩, ⟨areaIndex (2,3,6),true,(28311/250000)⟩,
    ⟨areaIndex (0,3,8),true,(40059/250000)⟩, ⟨areaIndex (0,6,8),true,(347/2000)⟩, ⟨areaIndex (0,1,6),true,(86139/500000)⟩,
    ⟨areaIndex (0,5,6),true,(148593/1000000)⟩, ⟨areaIndex (0,3,9),true,(197631/1000000)⟩, ⟨areaIndex (0,3,6),true,(71503/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 73,[8, 4, 29, 224, 203],⟨areaIndex (1,6,8),true,(48387/250000)⟩⟩, ⟨.polynomial 20,[261, 212, 9, 234, 38],⟨areaIndex (2,1,6),true,(28241/200000)⟩⟩,
    ⟨.polynomial 21,[13, 213, 11, 226, 37],⟨areaIndex (3,5,6),true,(19737/100000)⟩⟩, ⟨.polynomial 74,[257, 21, 247, 4, 19],⟨areaIndex (0,5,6),true,(163467/1000000)⟩⟩,
    ⟨.polynomial 82,[258, 21, 248, 28, 39],⟨areaIndex (4,6,9),true,(43757/250000)⟩⟩, ⟨.polynomial 22,[1, 4, 12, 216, 46],⟨areaIndex (0,1,6),true,(43429/250000)⟩⟩,
    ⟨.polynomial 22,[2, 5, 13, 217, 41],⟨areaIndex (5,6,8),true,(147051/500000)⟩⟩, ⟨.polynomial 25,[231, 0, 50, 218, 34],⟨areaIndex (1,6,8),true,(204453/1000000)⟩⟩,
    ⟨.polynomial 28,[14, 29, 15, 235, 208],⟨areaIndex (3,6,8),true,(71309/500000)⟩⟩, ⟨.polynomial 75,[262, 2, 16, 31, 42],⟨areaIndex (0,5,8),true,(596789/1000000)⟩⟩,
    ⟨.polynomial 75,[209, 43, 17, 32, 263],⟨areaIndex (5,6,8),false,(110621/250000)⟩⟩, ⟨.polynomial 76,[264, 220, 1, 223, 197],⟨areaIndex (0,8,9),true,(182397/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(182397/1000000)⟩, ⟨areaIndex (5,6,8),false,(110621/250000)⟩, ⟨areaIndex (0,5,8),true,(596789/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(71309/500000)⟩, ⟨areaIndex (1,6,8),true,(204453/1000000)⟩, ⟨areaIndex (5,6,8),true,(147051/500000)⟩,
    ⟨areaIndex (0,1,6),true,(43429/250000)⟩, ⟨areaIndex (4,6,9),true,(43757/250000)⟩, ⟨areaIndex (0,5,6),true,(163467/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(19737/100000)⟩, ⟨areaIndex (2,1,6),true,(28241/200000)⟩, ⟨areaIndex (1,6,8),true,(48387/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 30,[44, 221, 27, 224, 31],⟨areaIndex (4,5,9),true,(254963/1000000)⟩⟩, ⟨.polynomial 33,[19, 266, 203],⟨areaIndex (0,3,4),true,(20879/40000)⟩⟩,
    ⟨.polynomial 60,[25, 8, 238],⟨areaIndex (0,3,1),true,(204861/500000)⟩⟩, ⟨.polynomial 60,[218, 26, 239],⟨areaIndex (0,1,6),false,(268169/1000000)⟩⟩,
    ⟨.polynomial 35,[270, 216, 23],⟨areaIndex (4,6,8),false,(229483/500000)⟩⟩, ⟨.polynomial 77,[271, 261, 12],⟨areaIndex (0,4,9),true,(90257/250000)⟩⟩,
    ⟨.polynomial 36,[218, 0, 230],⟨areaIndex (0,8,9),false,(135719/500000)⟩⟩, ⟨.polynomial 36,[219, 7, 231],⟨areaIndex (0,4,9),false,(450069/1000000)⟩⟩,
    ⟨.polynomial 78,[270, 20, 230],⟨areaIndex (0,5,1),true,(35911/125000)⟩⟩, ⟨.polynomial 62,[15, 28, 13],⟨areaIndex (0,1,8),true,(551669/1000000)⟩⟩,
    ⟨.polynomial 63,[218, 27, 255],⟨areaIndex (3,5,6),false,(38257/125000)⟩⟩, ⟨.polynomial 38,[28, 21, 247],⟨areaIndex (2,3,1),true,(347449/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(347449/1000000)⟩, ⟨areaIndex (3,5,6),false,(38257/125000)⟩, ⟨areaIndex (0,1,8),true,(551669/1000000)⟩,
    ⟨areaIndex (0,5,1),true,(35911/125000)⟩, ⟨areaIndex (0,4,9),false,(450069/1000000)⟩, ⟨areaIndex (0,8,9),false,(135719/500000)⟩,
    ⟨areaIndex (0,4,9),true,(90257/250000)⟩, ⟨areaIndex (4,6,8),false,(229483/500000)⟩, ⟨areaIndex (0,1,6),false,(268169/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(204861/500000)⟩, ⟨areaIndex (0,3,4),true,(20879/40000)⟩, ⟨areaIndex (4,5,9),true,(254963/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 64,[27, 247, 239],⟨areaIndex (3,4,1),true,(560397/1000000)⟩⟩, ⟨.polynomial 79,[212, 26, 236],⟨areaIndex (4,1,6),true,(366661/1000000)⟩⟩,
    ⟨.polynomial 80,[213, 48, 211],⟨areaIndex (5,1,8),false,(497073/1000000)⟩⟩, ⟨.polynomial 41,[14, 239, 236],⟨areaIndex (4,5,8),true,(440963/1000000)⟩⟩,
    ⟨.polynomial 43,[23, 240, 235],⟨areaIndex (4,6,8),true,(90257/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[26, 30, 22, 212, 211, 210, 209],⟨areaIndex (5,6,9),true,(244329/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,6, false⟩,[254, 4, 22, 213, 212, 211, 210],⟨areaIndex (1,6,9),true,(198031/1000000)⟩⟩, ⟨.polynomial 65,[11, 285, 275],⟨areaIndex (4,6,9),false,(264069/1000000)⟩⟩,
    ⟨.polynomial 46,[28, 276, 2],⟨areaIndex (0,5,9),true,(125199/250000)⟩⟩, ⟨.polynomial 47,[27, 277, 2],⟨areaIndex (0,1,9),true,(464747/1000000)⟩⟩,
    ⟨.polynomial 50,[20, 278, 44, 288, 14],⟨areaIndex (0,3,6),true,(29739/200000)⟩⟩, ⟨.polynomial 83,[37, 13, 288, 14, 234],⟨areaIndex (0,4,1),true,(5859/12500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(5859/12500)⟩, ⟨areaIndex (0,3,6),true,(29739/200000)⟩, ⟨areaIndex (0,1,9),true,(464747/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(125199/250000)⟩, ⟨areaIndex (4,6,9),false,(264069/1000000)⟩, ⟨areaIndex (1,6,9),true,(198031/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(244329/1000000)⟩, ⟨areaIndex (4,6,8),true,(90257/250000)⟩, ⟨areaIndex (4,5,8),true,(440963/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(497073/1000000)⟩, ⟨areaIndex (4,1,6),true,(366661/1000000)⟩, ⟨areaIndex (3,4,1),true,(560397/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 68,[38, 280, 290, 3, 16],⟨areaIndex (0,5,6),true,(10781/62500)⟩⟩, ⟨.polynomial 7,[1, 281, 291, 3, 17],⟨areaIndex (0,1,6),true,(96443/500000)⟩⟩,
    ⟨.polynomial 8,[292, 26, 291, 282, 18],⟨areaIndex (0,6,8),true,(90547/500000)⟩⟩, ⟨.polynomial 51,[302, 266, 25, 276, 236],⟨areaIndex (0,3,8),true,(160313/1000000)⟩⟩,
    ⟨.polynomial 11,[16, 267, 277, 15, 237],⟨areaIndex (3,1,8),true,(160393/500000)⟩⟩, ⟨.polynomial 17,[259, 34, 13, 252, 14],⟨areaIndex (4,5,6),true,(302531/1000000)⟩⟩,
    ⟨.polynomial 72,[27, 252, 21, 265, 231],⟨areaIndex (0,1,7),true,(10523/100000)⟩⟩, ⟨.polynomial 73,[5, 2, 21, 267, 246],⟨areaIndex (1,6,8),true,(112243/500000)⟩⟩,
    ⟨.polynomial 21,[9, 255, 7, 268, 28],⟨areaIndex (3,5,6),true,(214521/1000000)⟩⟩, ⟨.polynomial 74,[299, 15, 289, 3, 13],⟨areaIndex (0,5,6),true,(192593/1000000)⟩⟩,
    ⟨.polynomial 22,[0, 2, 7, 257, 35],⟨areaIndex (0,1,6),true,(211893/1000000)⟩⟩, ⟨.polynomial 22,[1, 3, 8, 258, 31],⟨areaIndex (5,6,8),true,(87407/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(87407/250000)⟩, ⟨areaIndex (0,1,6),true,(211893/1000000)⟩, ⟨areaIndex (0,5,6),true,(192593/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(214521/1000000)⟩, ⟨areaIndex (1,6,8),true,(112243/500000)⟩, ⟨areaIndex (0,1,7),true,(10523/100000)⟩,
    ⟨areaIndex (4,5,6),true,(302531/1000000)⟩, ⟨areaIndex (3,1,8),true,(160393/500000)⟩, ⟨areaIndex (0,3,8),true,(160313/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(90547/500000)⟩, ⟨areaIndex (0,1,6),true,(96443/500000)⟩, ⟨areaIndex (0,5,6),true,(10781/62500)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 25,[272, 0, 39, 259, 25],⟨areaIndex (1,6,8),true,(189/800)⟩⟩, ⟨.polynomial 28,[9, 20, 10, 276, 249],⟨areaIndex (3,6,8),true,(9339/62500)⟩⟩,
    ⟨.polynomial 75,[303, 2, 11, 22, 33],⟨areaIndex (0,5,8),true,(702661/1000000)⟩⟩, ⟨.polynomial 75,[250, 34, 12, 23, 304],⟨areaIndex (5,6,8),false,(213107/500000)⟩⟩,
    ⟨.polynomial 76,[305, 261, 1, 264, 238],⟨areaIndex (0,8,9),true,(98679/500000)⟩⟩, ⟨.polynomial 76,[306, 262, 2, 265, 34],⟨areaIndex (4,5,8),true,(478523/1000000)⟩⟩,
    ⟨.polynomial 84,[281, 6, 4, 0, 37],⟨areaIndex (3,5,8),true,(14733/40000)⟩⟩, ⟨.polynomial 30,[37, 264, 22, 267, 36],⟨areaIndex (4,5,9),true,(295277/1000000)⟩⟩,
    ⟨.polynomial 59,[21, 10, 11],⟨areaIndex (0,3,5),true,(555809/1000000)⟩⟩, ⟨.polynomial 60,[22, 10, 281],⟨areaIndex (0,3,1),true,(113397/250000)⟩⟩,
    ⟨.polynomial 60,[261, 23, 282],⟨areaIndex (0,1,6),false,(3281/12500)⟩⟩, ⟨.polynomial 60,[262, 24, 12],⟨areaIndex (3,1,6),false,(143587/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,1,6),false,(143587/1000000)⟩, ⟨areaIndex (0,1,6),false,(3281/12500)⟩, ⟨areaIndex (0,3,1),true,(113397/250000)⟩,
    ⟨areaIndex (0,3,5),true,(555809/1000000)⟩, ⟨areaIndex (4,5,9),true,(295277/1000000)⟩, ⟨areaIndex (3,5,8),true,(14733/40000)⟩,
    ⟨areaIndex (4,5,8),true,(478523/1000000)⟩, ⟨areaIndex (0,8,9),true,(98679/500000)⟩, ⟨areaIndex (5,6,8),false,(213107/500000)⟩,
    ⟨areaIndex (0,5,8),true,(702661/1000000)⟩, ⟨areaIndex (3,6,8),true,(9339/62500)⟩, ⟨areaIndex (1,6,8),true,(189/800)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 85,[20, 7, 234],⟨areaIndex (0,3,9),true,(21141/100000)⟩⟩, ⟨.polynomial 86,[261, 10, 7],⟨areaIndex (0,4,5),true,(227859/500000)⟩⟩,
    ⟨.polynomial 35,[316, 262, 23],⟨areaIndex (4,6,8),false,(112843/250000)⟩⟩, ⟨.polynomial 36,[263, 10, 275],⟨areaIndex (0,4,9),false,(108777/250000)⟩⟩,
    ⟨.polynomial 78,[314, 21, 274],⟨areaIndex (0,5,1),true,(29123/100000)⟩⟩, ⟨.polynomial 62,[18, 26, 16],⟨areaIndex (0,1,8),true,(629237/1000000)⟩⟩,
    ⟨.polynomial 87,[21, 6, 277],⟨areaIndex (3,5,1),true,(174967/500000)⟩⟩, ⟨.polynomial 88,[12, 241, 276],⟨areaIndex (3,5,9),true,(39383/125000)⟩⟩,
    ⟨.polynomial 80,[255, 14, 253],⟨areaIndex (5,1,8),false,(44001/100000)⟩⟩, ⟨.polynomial 89,[15, 6, 21],⟨areaIndex (4,5,6),true,(376779/1000000)⟩⟩,
    ⟨.polynomial 41,[14, 282, 279],⟨areaIndex (4,5,8),true,(481277/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,6, false⟩,[26, 1, 23, 254, 253, 252, 251],⟨areaIndex (5,6,9),true,(14781/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(14781/50000)⟩, ⟨areaIndex (4,5,8),true,(481277/1000000)⟩, ⟨areaIndex (4,5,6),true,(376779/1000000)⟩,
    ⟨areaIndex (5,1,8),false,(44001/100000)⟩, ⟨areaIndex (3,5,9),true,(39383/125000)⟩, ⟨areaIndex (3,5,1),true,(174967/500000)⟩,
    ⟨areaIndex (0,1,8),true,(629237/1000000)⟩, ⟨areaIndex (0,5,1),true,(29123/100000)⟩, ⟨areaIndex (0,4,9),false,(108777/250000)⟩,
    ⟨areaIndex (4,6,8),false,(112843/250000)⟩, ⟨areaIndex (0,4,5),true,(227859/500000)⟩, ⟨areaIndex (0,3,9),true,(21141/100000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 65,[8, 326, 316],⟨areaIndex (4,6,9),false,(62277/250000)⟩⟩, ⟨.polynomial 46,[27, 317, 1],⟨areaIndex (0,5,9),true,(581213/1000000)⟩⟩,
    ⟨.polynomial 90,[17, 327, 34, 12, 273],⟨areaIndex (0,3,4),true,(560547/1000000)⟩⟩, ⟨.polynomial 50,[0, 319, 14, 329, 11],⟨areaIndex (0,3,6),true,(82499/500000)⟩⟩,
    ⟨.polynomial 91,[280, 17, 0, 11, 18],⟨areaIndex (0,5,6),false,(125263/500000)⟩⟩, ⟨.polynomial 92,[20, 24, 37, 3, 276],⟨areaIndex (0,3,9),true,(49573/200000)⟩⟩,
    ⟨.polynomial 68,[16, 322, 332, 4, 14],⟨areaIndex (0,5,6),true,(221633/1000000)⟩⟩, ⟨.polynomial 8,[333, 26, 332, 323, 15],⟨areaIndex (0,6,8),true,(95259/500000)⟩⟩,
    ⟨.polynomial 93,[15, 0, 1, 14, 21],⟨areaIndex (0,5,8),true,(742701/1000000)⟩⟩, ⟨.polynomial 9,[24, 305, 5, 14, 284],⟨areaIndex (3,5,6),true,(43409/200000)⟩⟩,
    ⟨.polynomial 94,[6, 14, 4, 0, 286],⟨areaIndex (3,6,9),true,(6869/40000)⟩⟩, ⟨.polynomial 95,[4, 28, 2, 1, 287],⟨areaIndex (5,6,8),true,(12319/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(12319/31250)⟩, ⟨areaIndex (3,6,9),true,(6869/40000)⟩, ⟨areaIndex (3,5,6),true,(43409/200000)⟩,
    ⟨areaIndex (0,5,8),true,(742701/1000000)⟩, ⟨areaIndex (0,6,8),true,(95259/500000)⟩, ⟨areaIndex (0,5,6),true,(221633/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(49573/200000)⟩, ⟨areaIndex (0,5,6),false,(125263/500000)⟩, ⟨areaIndex (0,3,6),true,(82499/500000)⟩,
    ⟨areaIndex (0,3,4),true,(560547/1000000)⟩, ⟨areaIndex (0,5,9),true,(581213/1000000)⟩, ⟨areaIndex (4,6,9),false,(62277/250000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 95,[288, 32, 5, 29, 3],⟨areaIndex (3,5,6),false,(243591/1000000)⟩⟩, ⟨.polynomial 17,[303, 1, 14, 296, 16],⟨areaIndex (4,5,6),true,(77697/200000)⟩⟩,
    ⟨.polynomial 96,[10, 0, 340, 4, 9],⟨areaIndex (3,4,6),true,(336429/1000000)⟩⟩, ⟨.polynomial 97,[341, 4, 331, 0, 14],⟨areaIndex (0,3,6),true,(18971/100000)⟩⟩,
    ⟨.polynomial 21,[0, 299, 9, 312, 3],⟨areaIndex (0,1,6),true,(301903/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(301903/1000000)⟩, ⟨areaIndex (0,3,6),true,(18971/100000)⟩, ⟨areaIndex (3,4,6),true,(336429/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(77697/200000)⟩, ⟨areaIndex (3,5,6),false,(243591/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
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
  exact false_of_endpoints (l := 0) (u := 30)
    (index := areaIndex (0,1,6)) (low := (301903/1000000)) (high := (3281/12500)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmmppppmmmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
