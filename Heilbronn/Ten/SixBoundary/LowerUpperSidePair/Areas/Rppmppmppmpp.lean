module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmppmpp

/-! Scalar-area row `rppmppmppmpp` of the six-contact BIRR proof. -/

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

namespace rppmppmppmpp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(1996715486/10783609375)⟩,
    ⟨areaIndex (3,1,8),false,(17730685453093/28624750000000)⟩, ⟨areaIndex (3,5,8),false,(1052914223723/1789046875000)⟩, ⟨areaIndex (3,4,8),false,(425542517939/1280750000000)⟩,
    ⟨areaIndex (3,4,5),false,(13367777/15625000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩,
    ⟨areaIndex (2,4,8),false,(33311536243/51230000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (2,4,5),false,(8963/10000)⟩,
    ⟨areaIndex (2,3,8),false,(279/2000)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,8),false,(445132103342243/1016178625000000)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,9),false,(473296919240529/894237190000000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(279/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,1,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,1),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,1),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩]

theorem seeds_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC000 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC027 p),
    cap_seed hs (4,5,1) true ((1996715486/10783609375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC026 p),
    cap_seed hs (3,1,8) false ((17730685453093/28624750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC001 p),
    cap_seed hs (3,5,8) false ((1052914223723/1789046875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,8) false ((425542517939/1280750000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (3,4,5) true ((13367777/15625000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC041 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (2,4,8) false ((33311536243/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC006 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (2,3,8) true ((279/2000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC047 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (0,3,8) true ((445132103342243/1016178625000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC043 p),
    cap_seed hs (0,2,9) true ((473296919240529/894237190000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC062 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC059 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cost_seed p.originalDomain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (1,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,1,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (3,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,5,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,4,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (2,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,3,4) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.originalDomain hs (0,2,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,2,9) 6)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,3,8) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,4,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.fan (3,5,8) 7)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (4,5,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,3,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,3,1,6,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨2,4,5,1,6⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,2,3,6,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨1,2,3,4,5⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨6,0,3,4,8⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨6,0,3,5,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨6,0,5,1,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨6,2,3,5,9⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨6,2,5,1,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨7,3,4,5,8⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,0,2,4,7⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨8,0,4,6,7⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.affine (0,2,4,6))

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.affine (0,2,6,8))

def clause36 : Clause := [(rel36.index facts false).getD []]

def rel37 : Relation := (.affine (0,3,5,6))

def clause37 : Clause := [(rel37.index facts true).getD []]

def rel38 : Relation := (.affine (0,3,6,8))

def clause38 : Clause := [(rel38.index facts false).getD []]

def rel39 : Relation := (.affine (0,3,6,9))

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.affine (0,5,7,8))

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.affine (2,4,8,9))

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.affine (2,5,1,6))

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.affine (2,5,7,8))

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.affine (3,5,7,8))

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.affine (3,5,7,9))

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.affine (4,5,6,7))

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.affine (4,6,8,9))

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.affine (4,7,8,9))

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.affine (5,6,7,8))

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.quad (0,3,8,4) [6, 9] true)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.quad (3,8,4,5) [7, 9] false)

def clause51 : Clause := [(rel51.index facts true).getD []]

def terms52 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply signed_clause hs terms52 _ (by decide +kernel)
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
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms53 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply signed_clause hs terms53 _ (by decide +kernel)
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
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel54 : Relation := (.fan (0,4,8) 9)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.fan (0,5,9) 7)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (2,4,8) 9)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.fan (5,6,9) 7)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨0,3,5,6,8⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨2,0,5,6,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨3,2,5,1,8⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨5,0,2,3,6⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨5,0,3,7,9⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨5,2,3,4,1⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨6,0,3,4,5⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.plucker ⟨6,2,4,5,1⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.affine (0,2,6,7))

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.affine (0,3,4,6))

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.affine (0,3,6,7))

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.affine (0,4,8,9))

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.affine (3,4,5,8))

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.affine (4,1,6,7))

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨0,3,6,8,9⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨5,2,3,1,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨6,0,3,5,7⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨6,2,4,1,7⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨8,4,5,6,9⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.affine (2,3,5,8))

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.affine (2,4,5,1))

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.affine (3,4,8,9))

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.affine (3,5,8,9))

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.affine (4,5,8,9))

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨6,0,2,3,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨9,0,4,7,8⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.affine (0,2,5,6))

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.affine (0,3,8,9))

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.affine (0,4,5,7))

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.affine (3,5,6,8))

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.fan (4,6,8) 9)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (p : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 false (by decide) (by decide +kernel),
    equation_clause hs rel37 true (by decide) (by decide +kernel),
    equation_clause hs rel38 false (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    quad_cost_clause p.originalDomain hs (0,3,8,4) [6, 9] true (by decide +kernel),
    quad_cost_clause p.originalDomain hs (3,8,4,5) [7, 9] false (by decide +kernel),
    clause52_holds p hs,
    clause53_holds p hs,
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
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
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[20, 74, 51],⟨areaIndex (0,5,6),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[20, 75, 61],⟨areaIndex (2,6,9),false,(13731/40000)⟩⟩,
    ⟨.polynomial 2,[19, 71, 63],⟨areaIndex (3,6,8),false,(126023/500000)⟩⟩, ⟨.polynomial 3,[11, 47, 35],⟨areaIndex (3,8,9),false,(146261/1000000)⟩⟩,
    ⟨.polynomial 4,[11, 46, 31],⟨areaIndex (3,7,8),false,(201267/500000)⟩⟩, ⟨.polynomial 5,[9, 37, 30],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 6,[79, 69, 78, 70, 27],⟨areaIndex (0,7,8),true,(76863/500000)⟩⟩, ⟨.polynomial 7,[77, 70, 74, 72, 25],⟨areaIndex (0,1,8),true,(39381/200000)⟩⟩,
    ⟨.polynomial 8,[78, 69, 77, 0, 25],⟨areaIndex (0,1,6),true,(101037/1000000)⟩⟩, ⟨.polynomial 9,[64, 58, 63, 60, 20],⟨areaIndex (2,4,6),true,(146897/1000000)⟩⟩,
    ⟨.polynomial 10,[68, 55, 66, 56, 16],⟨areaIndex (2,3,4),true,(167557/1000000)⟩⟩, ⟨.polynomial 11,[82, 44, 75, 56, 27],⟨areaIndex (3,4,7),true,(143063/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(143063/1000000)⟩, ⟨areaIndex (2,3,4),true,(167557/1000000)⟩, ⟨areaIndex (2,4,6),true,(146897/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(101037/1000000)⟩, ⟨areaIndex (0,1,8),true,(39381/200000)⟩, ⟨areaIndex (0,7,8),true,(76863/500000)⟩,
    ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (3,7,8),false,(201267/500000)⟩, ⟨areaIndex (3,8,9),false,(146261/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(126023/500000)⟩, ⟨areaIndex (2,6,9),false,(13731/40000)⟩, ⟨areaIndex (0,5,6),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[1, 48, 66, 57, 24],⟨areaIndex (3,4,1),true,(369673/1000000)⟩⟩, ⟨.polynomial 13,[2, 47, 3, 58, 25],⟨areaIndex (3,4,6),true,(33731/250000)⟩⟩,
    ⟨.polynomial 14,[3, 46, 67, 58, 22],⟨areaIndex (2,4,9),true,(124991/1000000)⟩⟩, ⟨.polynomial 15,[73, 54, 67, 2, 28],⟨areaIndex (3,5,1),true,(65171/500000)⟩⟩,
    ⟨.polynomial 16,[90, 45, 77, 67, 15],⟨areaIndex (2,6,8),true,(4959/40000)⟩⟩, ⟨.polynomial 17,[86, 51, 78, 3, 14],⟨areaIndex (0,4,6),true,(152729/1000000)⟩⟩,
    ⟨.polynomial 18,[87, 47, 79, 61, 15],⟨areaIndex (0,5,6),true,(6863/50000)⟩⟩, ⟨.polynomial 18,[88, 48, 80, 62, 18],⟨areaIndex (3,6,8),true,(4959/40000)⟩⟩,
    ⟨.polynomial 19,[89, 48, 80, 63, 19],⟨areaIndex (3,6,9),true,(4959/40000)⟩⟩, ⟨.polynomial 20,[12, 49, 81, 52, 20],⟨areaIndex (1,6,9),true,(13201/100000)⟩⟩,
    ⟨.polynomial 21,[79, 50, 73, 1, 20],⟨areaIndex (3,5,6),true,(109173/1000000)⟩⟩, ⟨.polynomial 22,[74, 1, 72, 51, 21],⟨areaIndex (5,1,6),true,(2227/20000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,1,6),true,(2227/20000)⟩, ⟨areaIndex (3,5,6),true,(109173/1000000)⟩, ⟨areaIndex (1,6,9),true,(13201/100000)⟩,
    ⟨areaIndex (3,6,9),true,(4959/40000)⟩, ⟨areaIndex (3,6,8),true,(4959/40000)⟩, ⟨areaIndex (0,5,6),true,(6863/50000)⟩,
    ⟨areaIndex (0,4,6),true,(152729/1000000)⟩, ⟨areaIndex (2,6,8),true,(4959/40000)⟩, ⟨areaIndex (3,5,1),true,(65171/500000)⟩,
    ⟨areaIndex (2,4,9),true,(124991/1000000)⟩, ⟨areaIndex (3,4,6),true,(33731/250000)⟩, ⟨areaIndex (3,4,1),true,(369673/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[92, 51, 17, 66, 19],⟨areaIndex (0,5,7),true,(3999/40000)⟩⟩, ⟨.polynomial 24,[13, 52, 67, 58, 20],⟨areaIndex (4,5,7),true,(97511/1000000)⟩⟩,
    ⟨.polynomial 25,[98, 59, 19, 79, 42],⟨areaIndex (2,7,8),true,(166417/1000000)⟩⟩, ⟨.polynomial 26,[94, 60, 20, 72, 43],⟨areaIndex (3,7,8),true,(166417/1000000)⟩⟩,
    ⟨.polynomial 27,[44, 24, 95, 60, 73],⟨areaIndex (0,8,9),false,(143657/500000)⟩⟩, ⟨.polynomial 28,[96, 51, 22, 69, 24],⟨areaIndex (0,8,9),true,(3999/40000)⟩⟩,
    ⟨.polynomial 29,[91, 63, 23, 64, 46],⟨areaIndex (6,7,8),true,(47443/500000)⟩⟩, ⟨.polynomial 30,[97, 63, 1, 75, 27],⟨areaIndex (0,4,9),true,(240971/1000000)⟩⟩,
    ⟨.polynomial 31,[98, 54, 91, 72, 3],⟨areaIndex (3,7,9),true,(120411/1000000)⟩⟩, ⟨.polynomial 32,[1, 58, 95, 65, 27],⟨areaIndex (0,8,9),true,(102421/1000000)⟩⟩,
    ⟨.polynomial 33,[78, 57, 13, 66, 30],⟨areaIndex (4,6,9),true,(137963/1000000)⟩⟩, ⟨.polynomial 34,[79, 57, 2, 67, 31],⟨areaIndex (4,7,9),true,(135697/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(135697/1000000)⟩, ⟨areaIndex (4,6,9),true,(137963/1000000)⟩, ⟨areaIndex (0,8,9),true,(102421/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(120411/1000000)⟩, ⟨areaIndex (0,4,9),true,(240971/1000000)⟩, ⟨areaIndex (6,7,8),true,(47443/500000)⟩,
    ⟨areaIndex (0,8,9),true,(3999/40000)⟩, ⟨areaIndex (0,8,9),false,(143657/500000)⟩, ⟨areaIndex (3,7,8),true,(166417/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(166417/1000000)⟩, ⟨areaIndex (4,5,7),true,(97511/1000000)⟩, ⟨areaIndex (0,5,7),true,(3999/40000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[57, 110, 18],⟨areaIndex (2,4,6),false,(429417/1000000)⟩⟩, ⟨.polynomial 36,[111, 98, 20],⟨areaIndex (0,2,8),true,(12399/40000)⟩⟩,
    ⟨.polynomial 37,[107, 19, 15],⟨areaIndex (0,3,5),true,(339433/1000000)⟩⟩, ⟨.polynomial 38,[108, 100, 19],⟨areaIndex (0,3,8),true,(12399/40000)⟩⟩,
    ⟨.polynomial 39,[109, 100, 19],⟨areaIndex (0,3,9),true,(12399/40000)⟩⟩, ⟨.polynomial 40,[16, 34, 68],⟨areaIndex (0,5,8),true,(346701/1000000)⟩⟩,
    ⟨.polynomial 41,[27, 89, 74],⟨areaIndex (2,4,8),true,(310991/1000000)⟩⟩, ⟨.polynomial 42,[94, 92, 19],⟨areaIndex (2,5,1),true,(5947/20000)⟩⟩,
    ⟨.polynomial 43,[94, 17, 71],⟨areaIndex (2,5,8),true,(352417/1000000)⟩⟩, ⟨.polynomial 44,[87, 17, 72],⟨areaIndex (3,5,8),true,(352417/1000000)⟩⟩,
    ⟨.polynomial 45,[88, 13, 72],⟨areaIndex (3,5,9),true,(306411/1000000)⟩⟩, ⟨.polynomial 46,[21, 82, 77],⟨areaIndex (4,5,6),true,(283511/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(283511/1000000)⟩, ⟨areaIndex (3,5,9),true,(306411/1000000)⟩, ⟨areaIndex (3,5,8),true,(352417/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(352417/1000000)⟩, ⟨areaIndex (2,5,1),true,(5947/20000)⟩, ⟨areaIndex (2,4,8),true,(310991/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(346701/1000000)⟩, ⟨areaIndex (0,3,9),true,(12399/40000)⟩, ⟨areaIndex (0,3,8),true,(12399/40000)⟩,
    ⟨areaIndex (0,3,5),true,(339433/1000000)⟩, ⟨areaIndex (0,2,8),true,(12399/40000)⟩, ⟨areaIndex (2,4,6),false,(429417/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 47,[13, 80, 71],⟨areaIndex (4,6,8),true,(323963/1000000)⟩⟩, ⟨.polynomial 48,[13, 81, 71],⟨areaIndex (4,7,8),true,(321697/1000000)⟩⟩,
    ⟨.polynomial 49,[80, 77, 19],⟨areaIndex (5,6,8),true,(140443/500000)⟩⟩, ⟨.polynomial 50,[59],⟨areaIndex (0,3,4),true,(411739/1000000)⟩⟩,
    ⟨.polynomial 51,[60],⟨areaIndex (3,4,5),true,(411739/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[121, 117, 46, 56, 55, 54, 53],⟨areaIndex (0,7,9),true,(5009/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[14, 70, 57, 56, 55, 54],⟨areaIndex (0,8,9),false,(245219/1000000)⟩⟩, ⟨.polynomial 52,[14, 21],⟨areaIndex (0,4,9),true,(247437/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,4, true⟩,[45, 13, 59, 58, 57, 56],⟨areaIndex (2,4,9),true,(130513/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[66, 64, 60, 59, 58, 57],⟨areaIndex (3,5,9),false,(54939/100000)⟩⟩,
    ⟨.polynomial 53,[11, 83],⟨areaIndex (4,5,9),true,(119823/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[100, 94, 28, 62, 61, 60, 59],⟨areaIndex (6,7,9),true,(46757/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(46757/500000)⟩, ⟨areaIndex (4,5,9),true,(119823/500000)⟩, ⟨areaIndex (3,5,9),false,(54939/100000)⟩,
    ⟨areaIndex (2,4,9),true,(130513/1000000)⟩, ⟨areaIndex (0,4,9),true,(247437/1000000)⟩, ⟨areaIndex (0,8,9),false,(245219/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(5009/31250)⟩, ⟨areaIndex (3,4,5),true,(411739/1000000)⟩, ⟨areaIndex (0,3,4),true,(411739/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(140443/500000)⟩, ⟨areaIndex (4,7,8),true,(321697/1000000)⟩, ⟨areaIndex (4,6,8),true,(323963/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 54,[4, 26, 92],⟨areaIndex (0,4,8),true,(221429/500000)⟩⟩, ⟨.polynomial 55,[36, 7, 87],⟨areaIndex (0,5,9),true,(353263/1000000)⟩⟩,
    ⟨.polynomial 56,[5, 109, 94],⟨areaIndex (2,4,8),true,(316513/1000000)⟩⟩, ⟨.polynomial 5,[4, 95, 88],⟨areaIndex (4,5,8),true,(212823/500000)⟩⟩,
    ⟨.polynomial 57,[94, 90, 4],⟨areaIndex (5,6,9),true,(139757/500000)⟩⟩, ⟨.polynomial 6,[138, 4, 27, 129, 86],⟨areaIndex (0,7,8),true,(112853/500000)⟩⟩,
    ⟨.polynomial 58,[14, 127, 135, 5, 83],⟨areaIndex (0,4,6),true,(45359/250000)⟩⟩, ⟨.polynomial 59,[28, 128, 136, 25, 84],⟨areaIndex (0,5,6),true,(14567/100000)⟩⟩,
    ⟨.polynomial 60,[137, 2, 136, 129, 85],⟨areaIndex (0,6,7),true,(6697/62500)⟩⟩, ⟨.polynomial 61,[143, 24, 31, 120, 89],⟨areaIndex (2,6,8),true,(66231/500000)⟩⟩,
    ⟨.polynomial 62,[128, 24, 126, 54, 76],⟨areaIndex (2,3,5),true,(89153/500000)⟩⟩, ⟨.polynomial 63,[4, 21, 135, 22, 87],⟨areaIndex (4,6,7),true,(24397/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(24397/200000)⟩, ⟨areaIndex (2,3,5),true,(89153/500000)⟩, ⟨areaIndex (2,6,8),true,(66231/500000)⟩,
    ⟨areaIndex (0,6,7),true,(6697/62500)⟩, ⟨areaIndex (0,5,6),true,(14567/100000)⟩, ⟨areaIndex (0,4,6),true,(45359/250000)⟩,
    ⟨areaIndex (0,7,8),true,(112853/500000)⟩, ⟨areaIndex (5,6,9),true,(139757/500000)⟩, ⟨areaIndex (4,5,8),true,(212823/500000)⟩,
    ⟨areaIndex (2,4,8),true,(316513/1000000)⟩, ⟨areaIndex (0,5,9),true,(353263/1000000)⟩, ⟨areaIndex (0,4,8),true,(221429/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 64,[33, 123, 4, 1, 92],⟨areaIndex (3,5,6),true,(123729/1000000)⟩⟩, ⟨.polynomial 65,[34, 99, 11, 115, 15],⟨areaIndex (0,5,7),true,(58629/500000)⟩⟩,
    ⟨.polynomial 66,[3, 113, 30, 21, 88],⟨areaIndex (3,5,1),true,(19387/125000)⟩⟩, ⟨.polynomial 67,[31, 11, 30, 114, 89],⟨areaIndex (5,1,8),true,(7111/40000)⟩⟩,
    ⟨.polynomial 68,[23, 103, 118, 12, 83],⟨areaIndex (4,5,7),true,(132323/1000000)⟩⟩, ⟨.polynomial 69,[146, 29, 10, 4, 76],⟨areaIndex (3,4,6),true,(17493/100000)⟩⟩,
    ⟨.polynomial 17,[147, 29, 139, 0, 75],⟨areaIndex (0,4,6),true,(184081/1000000)⟩⟩, ⟨.polynomial 18,[148, 28, 140, 6, 76],⟨areaIndex (0,5,6),true,(74647/500000)⟩⟩,
    ⟨.polynomial 18,[149, 29, 141, 7, 79],⟨areaIndex (3,6,8),true,(33711/250000)⟩⟩, ⟨.polynomial 19,[150, 16, 141, 8, 80],⟨areaIndex (3,6,9),true,(134387/1000000)⟩⟩,
    ⟨.polynomial 70,[133, 120, 131, 34, 45],⟨areaIndex (5,1,6),true,(3807/31250)⟩⟩, ⟨.polynomial 25,[45, 33, 17, 20, 99],⟨areaIndex (2,7,8),true,(117963/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(117963/500000)⟩, ⟨areaIndex (5,1,6),true,(3807/31250)⟩, ⟨areaIndex (3,6,9),true,(134387/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(33711/250000)⟩, ⟨areaIndex (0,5,6),true,(74647/500000)⟩, ⟨areaIndex (0,4,6),true,(184081/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(17493/100000)⟩, ⟨areaIndex (4,5,7),true,(132323/1000000)⟩, ⟨areaIndex (5,1,8),true,(7111/40000)⟩,
    ⟨areaIndex (3,5,1),true,(19387/125000)⟩, ⟨areaIndex (0,5,7),true,(58629/500000)⟩, ⟨areaIndex (3,5,6),true,(123729/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 26,[44, 34, 18, 129, 100],⟨areaIndex (3,7,8),true,(44851/200000)⟩⟩, ⟨.polynomial 28,[45, 107, 19, 125, 80],⟨areaIndex (0,8,9),true,(123761/1000000)⟩⟩,
    ⟨.polynomial 29,[147, 36, 20, 37, 102],⟨areaIndex (6,7,8),true,(14203/100000)⟩⟩, ⟨.polynomial 30,[46, 119, 1, 131, 83],⟨areaIndex (0,4,9),true,(27579/100000)⟩⟩,
    ⟨.polynomial 31,[47, 110, 34, 128, 33],⟨areaIndex (3,7,9),true,(44587/250000)⟩⟩, ⟨.polynomial 32,[1, 114, 27, 121, 83],⟨areaIndex (0,8,9),true,(30977/250000)⟩⟩,
    ⟨.polynomial 33,[134, 113, 8, 122, 86],⟨areaIndex (4,6,9),true,(144583/1000000)⟩⟩, ⟨.polynomial 34,[135, 113, 2, 123, 87],⟨areaIndex (4,7,9),true,(21567/125000)⟩⟩,
    ⟨.polynomial 35,[113, 166, 13],⟨areaIndex (2,4,6),false,(79613/200000)⟩⟩, ⟨.polynomial 71,[167, 24, 141],⟨areaIndex (0,2,7),true,(9161/31250)⟩⟩,
    ⟨.polynomial 36,[168, 155, 24],⟨areaIndex (0,2,8),true,(159231/500000)⟩⟩, ⟨.polynomial 72,[164, 16, 17],⟨areaIndex (0,3,4),true,(452011/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(452011/1000000)⟩, ⟨areaIndex (0,2,8),true,(159231/500000)⟩, ⟨areaIndex (0,2,7),true,(9161/31250)⟩,
    ⟨areaIndex (2,4,6),false,(79613/200000)⟩, ⟨areaIndex (4,7,9),true,(21567/125000)⟩, ⟨areaIndex (4,6,9),true,(144583/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(30977/250000)⟩, ⟨areaIndex (3,7,9),true,(44587/250000)⟩, ⟨areaIndex (0,4,9),true,(27579/100000)⟩,
    ⟨areaIndex (6,7,8),true,(14203/100000)⟩, ⟨areaIndex (0,8,9),true,(123761/1000000)⟩, ⟨areaIndex (3,7,8),true,(44851/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 37,[165, 16, 23],⟨areaIndex (0,3,5),true,(366023/1000000)⟩⟩, ⟨.polynomial 73,[166, 28, 138],⟨areaIndex (0,3,7),true,(9161/31250)⟩⟩,
    ⟨.polynomial 38,[167, 159, 17],⟨areaIndex (0,3,8),true,(80211/250000)⟩⟩, ⟨.polynomial 39,[168, 159, 17],⟨areaIndex (0,3,9),true,(320387/1000000)⟩⟩,
    ⟨.polynomial 74,[12, 10, 132],⟨areaIndex (0,4,8),true,(246349/500000)⟩⟩, ⟨.polynomial 40,[27, 35, 128],⟨areaIndex (0,5,8),true,(108991/250000)⟩⟩,
    ⟨.polynomial 42,[153, 151, 19],⟨areaIndex (2,5,1),true,(19239/62500)⟩⟩, ⟨.polynomial 43,[153, 19, 130],⟨areaIndex (2,5,8),true,(210963/500000)⟩⟩,
    ⟨.polynomial 75,[112, 58, 40],⟨areaIndex (3,4,5),true,(222901/500000)⟩⟩, ⟨.polynomial 44,[147, 20, 132],⟨areaIndex (3,5,8),true,(82051/200000)⟩⟩,
    ⟨.polynomial 45,[148, 17, 132],⟨areaIndex (3,5,9),true,(91087/250000)⟩⟩, ⟨.polynomial 46,[30, 35, 137],⟨areaIndex (4,5,6),true,(86827/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(86827/250000)⟩, ⟨areaIndex (3,5,9),true,(91087/250000)⟩, ⟨areaIndex (3,5,8),true,(82051/200000)⟩,
    ⟨areaIndex (3,4,5),true,(222901/500000)⟩, ⟨areaIndex (2,5,8),true,(210963/500000)⟩, ⟨areaIndex (2,5,1),true,(19239/62500)⟩,
    ⟨areaIndex (0,5,8),true,(108991/250000)⟩, ⟨areaIndex (0,4,8),true,(246349/500000)⟩, ⟨areaIndex (0,3,9),true,(320387/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(80211/250000)⟩, ⟨areaIndex (0,3,7),true,(9161/31250)⟩, ⟨areaIndex (0,3,5),true,(366023/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 76,[145, 36, 132],⟨areaIndex (4,1,6),true,(61597/200000)⟩⟩, ⟨.polynomial 47,[18, 141, 132],⟨areaIndex (4,6,8),true,(330583/1000000)⟩⟩,
    ⟨.polynomial 48,[18, 142, 132],⟨areaIndex (4,7,8),true,(44817/125000)⟩⟩, ⟨.polynomial 49,[141, 138, 24],⟨areaIndex (5,6,8),true,(32803/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[14, 176, 46, 115, 114, 113, 112],⟨areaIndex (0,7,9),true,(183779/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[14, 129, 116, 115, 114, 113],⟨areaIndex (0,8,9),false,(48451/200000)⟩⟩,
    ⟨.polynomial 53,[7, 139],⟨areaIndex (4,5,9),true,(34301/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[156, 43, 28, 118, 117, 116, 115],⟨areaIndex (6,7,9),true,(28569/250000)⟩⟩,
    ⟨.polynomial 55,[42, 3, 142],⟨areaIndex (0,5,9),true,(394037/1000000)⟩⟩, ⟨.polynomial 5,[2, 149, 142],⟨areaIndex (4,5,8),true,(57551/125000)⟩⟩,
    ⟨.polynomial 57,[148, 144, 2],⟨areaIndex (5,6,9),true,(75069/250000)⟩⟩, ⟨.polynomial 6,[25, 18, 24, 183, 140],⟨areaIndex (0,7,8),true,(257799/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(257799/1000000)⟩, ⟨areaIndex (5,6,9),true,(75069/250000)⟩, ⟨areaIndex (4,5,8),true,(57551/125000)⟩,
    ⟨areaIndex (0,5,9),true,(394037/1000000)⟩, ⟨areaIndex (6,7,9),true,(28569/250000)⟩, ⟨areaIndex (4,5,9),true,(34301/125000)⟩,
    ⟨areaIndex (0,8,9),false,(48451/200000)⟩, ⟨areaIndex (0,7,9),true,(183779/1000000)⟩, ⟨areaIndex (5,6,8),true,(32803/100000)⟩,
    ⟨areaIndex (4,7,8),true,(44817/125000)⟩, ⟨areaIndex (4,6,8),true,(330583/1000000)⟩, ⟨areaIndex (4,1,6),true,(61597/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 58,[24, 181, 189, 19, 137],⟨areaIndex (0,4,6),true,(25071/125000)⟩⟩, ⟨.polynomial 59,[24, 182, 190, 19, 138],⟨areaIndex (0,5,6),true,(170267/1000000)⟩⟩,
    ⟨.polynomial 60,[191, 2, 24, 183, 139],⟨areaIndex (0,6,7),true,(11697/100000)⟩⟩, ⟨.polynomial 77,[192, 33, 23, 184, 140],⟨areaIndex (0,6,9),true,(47163/500000)⟩⟩,
    ⟨.polynomial 61,[198, 20, 29, 175, 144],⟨areaIndex (2,6,8),true,(148059/1000000)⟩⟩, ⟨.polynomial 62,[183, 19, 181, 50, 131],⟨areaIndex (2,3,5),true,(104037/500000)⟩⟩,
    ⟨.polynomial 63,[5, 15, 190, 16, 142],⟨areaIndex (4,6,7),true,(70751/500000)⟩⟩, ⟨.polynomial 64,[30, 178, 5, 1, 147],⟨areaIndex (3,5,6),true,(2334/15625)⟩⟩,
    ⟨.polynomial 65,[31, 154, 11, 170, 70],⟨areaIndex (0,5,7),true,(128661/1000000)⟩⟩, ⟨.polynomial 78,[3, 53, 26, 23, 139],⟨areaIndex (3,5,1),true,(182167/1000000)⟩⟩,
    ⟨.polynomial 68,[25, 157, 172, 12, 137],⟨areaIndex (4,5,7),true,(143199/1000000)⟩⟩, ⟨.polynomial 69,[200, 23, 10, 3, 130],⟨areaIndex (3,4,6),true,(55777/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(55777/250000)⟩, ⟨areaIndex (4,5,7),true,(143199/1000000)⟩, ⟨areaIndex (3,5,1),true,(182167/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(128661/1000000)⟩, ⟨areaIndex (3,5,6),true,(2334/15625)⟩, ⟨areaIndex (4,6,7),true,(70751/500000)⟩,
    ⟨areaIndex (2,3,5),true,(104037/500000)⟩, ⟨areaIndex (2,6,8),true,(148059/1000000)⟩, ⟨areaIndex (0,6,9),true,(47163/500000)⟩,
    ⟨areaIndex (0,6,7),true,(11697/100000)⟩, ⟨areaIndex (0,5,6),true,(170267/1000000)⟩, ⟨areaIndex (0,4,6),true,(25071/125000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 17,[201, 22, 193, 0, 129],⟨areaIndex (0,4,6),true,(204301/1000000)⟩⟩, ⟨.polynomial 79,[202, 163, 10, 5, 132],⟨areaIndex (3,6,7),true,(46803/500000)⟩⟩,
    ⟨.polynomial 18,[203, 22, 195, 6, 131],⟨areaIndex (0,5,6),true,(176153/1000000)⟩⟩, ⟨.polynomial 18,[204, 23, 196, 7, 134],⟨areaIndex (3,6,8),true,(159103/1000000)⟩⟩,
    ⟨.polynomial 19,[205, 17, 12, 8, 135],⟨areaIndex (3,6,9),true,(150563/1000000)⟩⟩, ⟨.polynomial 70,[188, 28, 186, 29, 44],⟨areaIndex (5,1,6),true,(19137/125000)⟩⟩,
    ⟨.polynomial 80,[187, 11, 186, 29, 45],⟨areaIndex (1,6,7),true,(105013/1000000)⟩⟩, ⟨.polynomial 26,[40, 28, 19, 184, 155],⟨areaIndex (3,7,8),true,(25771/100000)⟩⟩,
    ⟨.polynomial 28,[41, 162, 20, 180, 135],⟨areaIndex (0,8,9),true,(133687/1000000)⟩⟩, ⟨.polynomial 29,[202, 30, 21, 31, 157],⟨areaIndex (6,7,8),true,(40859/250000)⟩⟩,
    ⟨.polynomial 81,[187, 167, 36, 174, 146],⟨areaIndex (3,8,9),true,(24349/250000)⟩⟩, ⟨.polynomial 82,[33, 168, 175, 31, 147],⟨areaIndex (6,8,9),true,(46533/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(46533/500000)⟩, ⟨areaIndex (3,8,9),true,(24349/250000)⟩, ⟨areaIndex (6,7,8),true,(40859/250000)⟩,
    ⟨areaIndex (0,8,9),true,(133687/1000000)⟩, ⟨areaIndex (3,7,8),true,(25771/100000)⟩, ⟨areaIndex (1,6,7),true,(105013/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(19137/125000)⟩, ⟨areaIndex (3,6,9),true,(150563/1000000)⟩, ⟨areaIndex (3,6,8),true,(159103/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176153/1000000)⟩, ⟨areaIndex (3,6,7),true,(46803/500000)⟩, ⟨areaIndex (0,4,6),true,(204301/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 30,[44, 176, 3, 188, 140],⟨areaIndex (0,4,9),true,(144361/500000)⟩⟩, ⟨.polynomial 31,[45, 167, 32, 2, 31],⟨areaIndex (3,7,9),true,(2461/12500)⟩⟩,
    ⟨.polynomial 32,[1, 171, 29, 178, 140],⟨areaIndex (0,8,9),true,(67243/500000)⟩⟩, ⟨.polynomial 83,[191, 172, 40, 179, 143],⟨areaIndex (4,5,9),true,(72701/250000)⟩⟩,
    ⟨.polynomial 33,[192, 4, 11, 180, 144],⟨areaIndex (4,6,9),true,(154911/1000000)⟩⟩, ⟨.polynomial 34,[193, 171, 3, 181, 145],⟨areaIndex (4,7,9),true,(576/3125)⟩⟩,
    ⟨.polynomial 35,[171, 224, 17],⟨areaIndex (2,4,6),false,(75569/200000)⟩⟩, ⟨.polynomial 71,[225, 28, 199],⟨areaIndex (0,2,7),true,(30297/100000)⟩⟩,
    ⟨.polynomial 36,[226, 213, 27],⟨areaIndex (0,2,8),true,(334059/1000000)⟩⟩, ⟨.polynomial 72,[222, 20, 21],⟨areaIndex (0,3,4),true,(520409/1000000)⟩⟩,
    ⟨.polynomial 37,[223, 19, 26],⟨areaIndex (0,3,5),true,(418529/1000000)⟩⟩, ⟨.polynomial 73,[224, 32, 21],⟨areaIndex (0,3,7),true,(37947/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(37947/125000)⟩, ⟨areaIndex (0,3,5),true,(418529/1000000)⟩, ⟨areaIndex (0,3,4),true,(520409/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(334059/1000000)⟩, ⟨areaIndex (0,2,7),true,(30297/100000)⟩, ⟨areaIndex (2,4,6),false,(75569/200000)⟩,
    ⟨areaIndex (4,7,9),true,(576/3125)⟩, ⟨areaIndex (4,6,9),true,(154911/1000000)⟩, ⟨areaIndex (4,5,9),true,(72701/250000)⟩,
    ⟨areaIndex (0,8,9),true,(67243/500000)⟩, ⟨areaIndex (3,7,9),true,(2461/12500)⟩, ⟨areaIndex (0,4,9),true,(144361/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 38,[225, 217, 20],⟨areaIndex (0,3,8),true,(345103/1000000)⟩⟩, ⟨.polynomial 39,[226, 33, 20],⟨areaIndex (0,3,9),true,(337889/1000000)⟩⟩,
    ⟨.polynomial 74,[13, 11, 190],⟨areaIndex (0,4,8),true,(32263/62500)⟩⟩, ⟨.polynomial 40,[30, 39, 186],⟨areaIndex (0,5,8),true,(23973/50000)⟩⟩,
    ⟨.polynomial 84,[34, 175, 54],⟨areaIndex (2,5,8),true,(478829/1000000)⟩⟩, ⟨.polynomial 85,[174, 58, 166],⟨areaIndex (2,4,5),false,(433847/500000)⟩⟩,
    ⟨.polynomial 42,[213, 211, 24],⟨areaIndex (2,5,1),true,(42387/125000)⟩⟩, ⟨.polynomial 75,[171, 57, 45],⟨areaIndex (3,4,5),true,(269201/500000)⟩⟩,
    ⟨.polynomial 86,[208, 21, 196],⟨areaIndex (3,4,8),true,(70849/250000)⟩⟩, ⟨.polynomial 44,[207, 25, 192],⟨areaIndex (3,5,8),true,(44371/100000)⟩⟩,
    ⟨.polynomial 87,[0, 162, 191],⟨areaIndex (3,5,9),true,(390449/1000000)⟩⟩, ⟨.polynomial 46,[36, 40, 197],⟨areaIndex (4,5,6),true,(377701/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(377701/1000000)⟩, ⟨areaIndex (3,5,9),true,(390449/1000000)⟩, ⟨areaIndex (3,5,8),true,(44371/100000)⟩,
    ⟨areaIndex (3,4,8),true,(70849/250000)⟩, ⟨areaIndex (3,4,5),true,(269201/500000)⟩, ⟨areaIndex (2,5,1),true,(42387/125000)⟩,
    ⟨areaIndex (2,4,5),false,(433847/500000)⟩, ⟨areaIndex (2,5,8),true,(478829/1000000)⟩, ⟨areaIndex (0,5,8),true,(23973/50000)⟩,
    ⟨areaIndex (0,4,8),true,(32263/62500)⟩, ⟨areaIndex (0,3,9),true,(337889/1000000)⟩, ⟨areaIndex (0,3,8),true,(345103/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 88,[20, 200, 193],⟨areaIndex (4,5,8),true,(119201/250000)⟩⟩, ⟨.polynomial 76,[206, 42, 30],⟨areaIndex (4,1,6),true,(67903/200000)⟩⟩,
    ⟨.polynomial 47,[21, 202, 26],⟨areaIndex (4,6,8),true,(340977/1000000)⟩⟩, ⟨.polynomial 48,[21, 203, 193],⟨areaIndex (4,7,8),true,(4629/12500)⟩⟩,
    ⟨.polynomial 49,[202, 199, 30],⟨areaIndex (5,6,8),true,(87359/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[17, 237, 53, 176, 175, 174, 173],⟨areaIndex (0,7,9),true,(1563/8000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[17, 190, 177, 176, 175, 174],⟨areaIndex (0,8,9),false,(235639/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, true⟩,[41, 48, 33, 178, 177, 176, 175],⟨areaIndex (6,7,9),true,(125713/1000000)⟩⟩,
    ⟨.polynomial 57,[206, 202, 0],⟨areaIndex (5,6,9),true,(311713/1000000)⟩⟩, ⟨.polynomial 6,[25, 18, 24, 241, 198],⟨areaIndex (0,7,8),true,(277663/1000000)⟩⟩,
    ⟨.polynomial 58,[24, 239, 247, 19, 195],⟨areaIndex (0,4,6),true,(2751/12500)⟩⟩, ⟨.polynomial 59,[24, 240, 248, 19, 196],⟨areaIndex (0,5,6),true,(190649/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(190649/1000000)⟩, ⟨areaIndex (0,4,6),true,(2751/12500)⟩, ⟨areaIndex (0,7,8),true,(277663/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(311713/1000000)⟩, ⟨areaIndex (6,7,9),true,(125713/1000000)⟩, ⟨areaIndex (0,8,9),false,(235639/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(1563/8000)⟩, ⟨areaIndex (5,6,8),true,(87359/250000)⟩, ⟨areaIndex (4,7,8),true,(4629/12500)⟩,
    ⟨areaIndex (4,6,8),true,(340977/1000000)⟩, ⟨areaIndex (4,1,6),true,(67903/200000)⟩, ⟨areaIndex (4,5,8),true,(119201/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 60,[249, 2, 24, 241, 197],⟨areaIndex (0,6,7),true,(123401/1000000)⟩⟩, ⟨.polynomial 77,[250, 34, 23, 242, 198],⟨areaIndex (0,6,9),true,(1567/15625)⟩⟩,
    ⟨.polynomial 61,[256, 21, 29, 233, 202],⟨areaIndex (2,6,8),true,(81279/500000)⟩⟩, ⟨.polynomial 62,[241, 17, 239, 53, 189],⟨areaIndex (2,3,5),true,(227207/1000000)⟩⟩,
    ⟨.polynomial 63,[5, 12, 248, 13, 200],⟨areaIndex (4,6,7),true,(39013/250000)⟩⟩, ⟨.polynomial 64,[30, 236, 5, 1, 205],⟨areaIndex (3,5,6),true,(176839/1000000)⟩⟩,
    ⟨.polynomial 89,[31, 213, 26, 228, 193],⟨areaIndex (0,5,7),true,(1419/10000)⟩⟩, ⟨.polynomial 66,[3, 226, 24, 23, 25],⟨areaIndex (3,5,1),true,(5869/25000)⟩⟩,
    ⟨.polynomial 68,[24, 215, 230, 19, 195],⟨areaIndex (4,5,7),true,(80211/500000)⟩⟩, ⟨.polynomial 90,[258, 6, 250, 246, 186],⟨areaIndex (0,2,6),true,(18859/200000)⟩⟩,
    ⟨.polynomial 69,[259, 22, 11, 4, 189],⟨areaIndex (3,4,6),true,(13267/50000)⟩⟩, ⟨.polynomial 17,[260, 20, 252, 0, 188],⟨areaIndex (0,4,6),true,(223719/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(223719/1000000)⟩, ⟨areaIndex (3,4,6),true,(13267/50000)⟩, ⟨areaIndex (0,2,6),true,(18859/200000)⟩,
    ⟨areaIndex (4,5,7),true,(80211/500000)⟩, ⟨areaIndex (3,5,1),true,(5869/25000)⟩, ⟨areaIndex (0,5,7),true,(1419/10000)⟩,
    ⟨areaIndex (3,5,6),true,(176839/1000000)⟩, ⟨areaIndex (4,6,7),true,(39013/250000)⟩, ⟨areaIndex (2,3,5),true,(227207/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(81279/500000)⟩, ⟨areaIndex (0,6,9),true,(1567/15625)⟩, ⟨areaIndex (0,6,7),true,(123401/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 79,[261, 222, 11, 6, 191],⟨areaIndex (3,6,7),true,(109193/1000000)⟩⟩, ⟨.polynomial 18,[262, 20, 254, 7, 190],⟨areaIndex (0,5,6),true,(38837/200000)⟩⟩,
    ⟨.polynomial 18,[263, 21, 255, 8, 193],⟨areaIndex (3,6,8),true,(175389/1000000)⟩⟩, ⟨.polynomial 19,[264, 18, 13, 9, 194],⟨areaIndex (3,6,9),true,(41859/250000)⟩⟩,
    ⟨.polynomial 70,[247, 26, 245, 28, 45],⟨areaIndex (5,1,6),true,(17653/100000)⟩⟩, ⟨.polynomial 26,[40, 25, 19, 32, 213],⟨areaIndex (3,7,8),true,(142313/500000)⟩⟩,
    ⟨.polynomial 28,[41, 220, 20, 55, 193],⟨areaIndex (0,8,9),true,(146913/1000000)⟩⟩, ⟨.polynomial 81,[34, 224, 33, 231, 203],⟨areaIndex (3,8,9),true,(20549/200000)⟩⟩,
    ⟨.polynomial 82,[29, 225, 232, 27, 204],⟨areaIndex (6,8,9),true,(2439/25000)⟩⟩, ⟨.polynomial 30,[43, 233, 2, 245, 197],⟨areaIndex (0,4,9),true,(308261/1000000)⟩⟩,
    ⟨.polynomial 91,[0, 224, 28, 234, 27],⟨areaIndex (4,7,9),true,(19877/100000)⟩⟩, ⟨.polynomial 83,[247, 228, 36, 235, 199],⟨areaIndex (4,5,9),true,(1537/5000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(1537/5000)⟩, ⟨areaIndex (4,7,9),true,(19877/100000)⟩, ⟨areaIndex (0,4,9),true,(308261/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(2439/25000)⟩, ⟨areaIndex (3,8,9),true,(20549/200000)⟩, ⟨areaIndex (0,8,9),true,(146913/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(142313/500000)⟩, ⟨areaIndex (5,1,6),true,(17653/100000)⟩, ⟨areaIndex (3,6,9),true,(41859/250000)⟩,
    ⟨areaIndex (3,6,8),true,(175389/1000000)⟩, ⟨areaIndex (0,5,6),true,(38837/200000)⟩, ⟨areaIndex (3,6,7),true,(109193/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 33,[248, 3, 8, 236, 200],⟨areaIndex (4,6,9),true,(168497/1000000)⟩⟩, ⟨.polynomial 92,[15, 11, 256],⟨areaIndex (0,2,5),true,(9537/25000)⟩⟩,
    ⟨.polynomial 92,[226, 16, 257],⟨areaIndex (0,5,6),false,(277761/1000000)⟩⟩, ⟨.polynomial 71,[17, 26, 255],⟨areaIndex (0,2,7),true,(38837/125000)⟩⟩,
    ⟨.polynomial 36,[18, 269, 25],⟨areaIndex (0,2,8),true,(349853/1000000)⟩⟩, ⟨.polynomial 72,[278, 17, 18],⟨areaIndex (0,3,4),true,(582059/1000000)⟩⟩,
    ⟨.polynomial 37,[279, 16, 24],⟨areaIndex (0,3,5),true,(58003/125000)⟩⟩, ⟨.polynomial 73,[280, 30, 18],⟨areaIndex (0,3,7),true,(162797/500000)⟩⟩,
    ⟨.polynomial 38,[281, 273, 17],⟨areaIndex (0,3,8),true,(361389/1000000)⟩⟩, ⟨.polynomial 93,[0, 14, 209],⟨areaIndex (0,3,9),true,(362041/1000000)⟩⟩,
    ⟨.polynomial 94,[278, 27, 25],⟨areaIndex (0,4,5),true,(197661/500000)⟩⟩, ⟨.polynomial 74,[13, 16, 247],⟨areaIndex (0,4,8),true,(274087/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(274087/500000)⟩, ⟨areaIndex (0,4,5),true,(197661/500000)⟩, ⟨areaIndex (0,3,9),true,(362041/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(361389/1000000)⟩, ⟨areaIndex (0,3,7),true,(162797/500000)⟩, ⟨areaIndex (0,3,5),true,(58003/125000)⟩,
    ⟨areaIndex (0,3,4),true,(582059/1000000)⟩, ⟨areaIndex (0,2,8),true,(349853/1000000)⟩, ⟨areaIndex (0,2,7),true,(38837/125000)⟩,
    ⟨areaIndex (0,5,6),false,(277761/1000000)⟩, ⟨areaIndex (0,2,5),true,(9537/25000)⟩, ⟨areaIndex (4,6,9),true,(168497/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 84,[32, 231, 50],⟨areaIndex (2,5,8),true,(531417/1000000)⟩⟩, ⟨.polynomial 85,[230, 54, 222],⟨areaIndex (2,4,5),false,(418211/500000)⟩⟩,
    ⟨.polynomial 42,[269, 267, 21],⟨areaIndex (2,5,1),true,(36253/100000)⟩⟩, ⟨.polynomial 75,[227, 53, 50],⟨areaIndex (3,4,5),true,(588253/1000000)⟩⟩,
    ⟨.polynomial 86,[264, 20, 252],⟨areaIndex (3,4,8),true,(57749/200000)⟩⟩, ⟨.polynomial 95,[35, 55, 218],⟨areaIndex (5,6,8),true,(368503/1000000)⟩⟩,
    ⟨.polynomial 44,[264, 24, 249],⟨areaIndex (3,5,8),true,(235313/500000)⟩⟩, ⟨.polynomial 46,[34, 38, 253],⟨areaIndex (4,5,6),true,(204737/500000)⟩⟩,
    ⟨.polynomial 88,[20, 256, 249],⟨areaIndex (4,5,8),true,(2467/5000)⟩⟩, ⟨.polynomial 47,[20, 257, 24],⟨areaIndex (4,6,8),true,(359057/1000000)⟩⟩,
    ⟨.polynomial 48,[23, 258, 248],⟨areaIndex (4,7,8),true,(38477/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[15, 291, 49, 230, 229, 228, 227],⟨areaIndex (0,7,9),true,(206797/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(206797/1000000)⟩, ⟨areaIndex (4,7,8),true,(38477/100000)⟩, ⟨areaIndex (4,6,8),true,(359057/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(2467/5000)⟩, ⟨areaIndex (4,5,6),true,(204737/500000)⟩, ⟨areaIndex (3,5,8),true,(235313/500000)⟩,
    ⟨areaIndex (5,6,8),true,(368503/1000000)⟩, ⟨areaIndex (3,4,8),true,(57749/200000)⟩, ⟨areaIndex (3,4,5),true,(588253/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(36253/100000)⟩, ⟨areaIndex (2,4,5),false,(418211/500000)⟩, ⟨areaIndex (2,5,8),true,(531417/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[15, 244, 231, 230, 229, 228],⟨areaIndex (0,8,9),false,(231197/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,6, false⟩,[38, 3, 232, 231, 230, 229],⟨areaIndex (4,6,9),true,(17029/100000)⟩⟩,
    ⟨.polynomial 96,[0, 262, 29],⟨areaIndex (4,6,8),true,(7217/20000)⟩⟩, ⟨.polynomial 97,[25, 15, 22, 16, 252],⟨areaIndex (0,5,8),true,(128647/250000)⟩⟩,
    ⟨.polynomial 6,[24, 16, 23, 296, 253],⟨areaIndex (0,7,8),true,(37557/125000)⟩⟩, ⟨.polynomial 58,[23, 294, 302, 17, 250],⟨areaIndex (0,4,6),true,(59989/250000)⟩⟩,
    ⟨.polynomial 59,[23, 295, 303, 2, 251],⟨areaIndex (0,5,6),true,(103883/500000)⟩⟩, ⟨.polynomial 60,[304, 2, 23, 296, 252],⟨areaIndex (0,6,7),true,(66457/500000)⟩⟩,
    ⟨.polynomial 61,[46, 19, 27, 287, 256],⟨areaIndex (2,6,8),true,(11107/62500)⟩⟩, ⟨.polynomial 62,[295, 14, 293, 49, 243],⟨areaIndex (2,3,5),true,(247227/1000000)⟩⟩,
    ⟨.polynomial 64,[27, 289, 3, 0, 258],⟨areaIndex (3,5,6),true,(203243/1000000)⟩⟩, ⟨.polynomial 89,[28, 266, 7, 281, 246],⟨areaIndex (0,5,7),true,(1933/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(1933/12500)⟩, ⟨areaIndex (3,5,6),true,(203243/1000000)⟩, ⟨areaIndex (2,3,5),true,(247227/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(11107/62500)⟩, ⟨areaIndex (0,6,7),true,(66457/500000)⟩, ⟨areaIndex (0,5,6),true,(103883/500000)⟩,
    ⟨areaIndex (0,4,6),true,(59989/250000)⟩, ⟨areaIndex (0,7,8),true,(37557/125000)⟩, ⟨areaIndex (0,5,8),true,(128647/250000)⟩,
    ⟨areaIndex (4,6,8),true,(7217/20000)⟩, ⟨areaIndex (4,6,9),true,(17029/100000)⟩, ⟨areaIndex (0,8,9),false,(231197/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 66,[2, 279, 21, 20, 22],⟨areaIndex (3,5,1),true,(141227/500000)⟩⟩, ⟨.polynomial 68,[21, 268, 283, 16, 248],⟨areaIndex (4,5,7),true,(85461/500000)⟩⟩,
    ⟨.polynomial 90,[311, 5, 303, 299, 239],⟨areaIndex (0,2,6),true,(99887/1000000)⟩⟩, ⟨.polynomial 69,[312, 19, 9, 4, 36],⟨areaIndex (3,4,6),true,(7817/25000)⟩⟩,
    ⟨.polynomial 17,[313, 13, 305, 0, 241],⟨areaIndex (0,4,6),true,(248519/1000000)⟩⟩, ⟨.polynomial 18,[314, 23, 306, 6, 242],⟨areaIndex (0,5,6),true,(105481/500000)⟩⟩,
    ⟨.polynomial 18,[315, 24, 307, 7, 39],⟨areaIndex (3,6,8),true,(23929/125000)⟩⟩, ⟨.polynomial 26,[34, 20, 14, 26, 263],⟨areaIndex (3,7,8),true,(311257/1000000)⟩⟩,
    ⟨.polynomial 27,[35, 280, 49, 27, 264],⟨areaIndex (3,8,9),true,(104801/1000000)⟩⟩, ⟨.polynomial 28,[36, 271, 16, 0, 244],⟨areaIndex (0,8,9),true,(80859/500000)⟩⟩,
    ⟨.polynomial 81,[29, 275, 27, 282, 254],⟨areaIndex (3,8,9),true,(13413/125000)⟩⟩, ⟨.polynomial 30,[37, 283, 1, 295, 247],⟨areaIndex (0,4,9),true,(333031/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(333031/1000000)⟩, ⟨areaIndex (3,8,9),true,(13413/125000)⟩, ⟨areaIndex (0,8,9),true,(80859/500000)⟩,
    ⟨areaIndex (3,8,9),true,(104801/1000000)⟩, ⟨areaIndex (3,7,8),true,(311257/1000000)⟩, ⟨areaIndex (3,6,8),true,(23929/125000)⟩,
    ⟨areaIndex (0,5,6),true,(105481/500000)⟩, ⟨areaIndex (0,4,6),true,(248519/1000000)⟩, ⟨areaIndex (3,4,6),true,(7817/25000)⟩,
    ⟨areaIndex (0,2,6),true,(99887/1000000)⟩, ⟨areaIndex (4,5,7),true,(85461/500000)⟩, ⟨areaIndex (3,5,1),true,(141227/500000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 91,[0, 274, 24, 284, 23],⟨areaIndex (4,7,9),true,(54287/250000)⟩⟩, ⟨.polynomial 92,[10, 7, 304],⟨areaIndex (0,2,5),true,(403849/1000000)⟩⟩,
    ⟨.polynomial 92,[274, 11, 305],⟨areaIndex (0,5,6),false,(272169/1000000)⟩⟩, ⟨.polynomial 71,[12, 19, 303],⟨areaIndex (0,2,7),true,(325801/1000000)⟩⟩,
    ⟨.polynomial 36,[13, 317, 19],⟨areaIndex (0,2,8),true,(370599/1000000)⟩⟩, ⟨.polynomial 72,[326, 12, 13],⟨areaIndex (0,3,4),true,(654199/1000000)⟩⟩,
    ⟨.polynomial 37,[327, 12, 19],⟨areaIndex (0,3,5),true,(101441/200000)⟩⟩, ⟨.polynomial 38,[328, 320, 12],⟨areaIndex (0,3,8),true,(47179/125000)⟩⟩,
    ⟨.polynomial 94,[324, 20, 18],⟨areaIndex (0,4,5),true,(209281/500000)⟩⟩, ⟨.polynomial 74,[9, 11, 293],⟨areaIndex (0,4,8),true,(587749/1000000)⟩⟩,
    ⟨.polynomial 86,[306, 11, 294],⟨areaIndex (3,4,8),true,(36663/125000)⟩⟩, ⟨.polynomial 44,[305, 15, 290],⟨areaIndex (3,5,8),true,(497257/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(497257/1000000)⟩, ⟨areaIndex (3,4,8),true,(36663/125000)⟩, ⟨areaIndex (0,4,8),true,(587749/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(209281/500000)⟩, ⟨areaIndex (0,3,8),true,(47179/125000)⟩, ⟨areaIndex (0,3,5),true,(101441/200000)⟩,
    ⟨areaIndex (0,3,4),true,(654199/1000000)⟩, ⟨areaIndex (0,2,8),true,(370599/1000000)⟩, ⟨areaIndex (0,2,7),true,(325801/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(272169/1000000)⟩, ⟨areaIndex (0,2,5),true,(403849/1000000)⟩, ⟨areaIndex (4,7,9),true,(54287/250000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 48,[11, 296, 286],⟨areaIndex (4,7,8),true,(100787/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,4, true⟩,[7, 3, 268, 267, 266, 265],⟨areaIndex (0,4,9),true,(338713/1000000)⟩⟩,
    ⟨.polynomial 54,[0, 16, 298],⟨areaIndex (0,4,8),true,(593431/1000000)⟩⟩, ⟨.polynomial 97,[13, 0, 10, 6, 288],⟨areaIndex (0,5,8),true,(23389/40000)⟩⟩,
    ⟨.polynomial 6,[12, 1, 11, 332, 289],⟨areaIndex (0,7,8),true,(337417/1000000)⟩⟩, ⟨.polynomial 59,[10, 330, 338, 1, 286],⟨areaIndex (0,5,6),true,(14489/62500)⟩⟩,
    ⟨.polynomial 62,[328, 6, 326, 29, 276],⟨areaIndex (2,3,5),true,(266383/1000000)⟩⟩, ⟨.polynomial 64,[12, 322, 1, 0, 291],⟨areaIndex (3,5,6),true,(234217/1000000)⟩⟩,
    ⟨.polynomial 18,[17, 269, 333, 0, 341],⟨areaIndex (5,6,8),false,(31463/62500)⟩⟩, ⟨.polynomial 26,[13, 8, 4, 10, 289],⟨areaIndex (3,7,8),true,(346159/1000000)⟩⟩,
    ⟨.polynomial 95,[2, 271, 1],⟨areaIndex (3,5,8),false,(521237/1000000)⟩⟩, ⟨.polynomial 44,[0, 1, 302],⟨areaIndex (3,5,7),false,(41039/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(41039/500000)⟩, ⟨areaIndex (3,5,8),false,(521237/1000000)⟩, ⟨areaIndex (3,7,8),true,(346159/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(31463/62500)⟩, ⟨areaIndex (3,5,6),true,(234217/1000000)⟩, ⟨areaIndex (2,3,5),true,(266383/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(14489/62500)⟩, ⟨areaIndex (0,7,8),true,(337417/1000000)⟩, ⟨areaIndex (0,5,8),true,(23389/40000)⟩,
    ⟨areaIndex (0,4,8),true,(593431/1000000)⟩, ⟨areaIndex (0,4,9),true,(338713/1000000)⟩, ⟨areaIndex (4,7,8),true,(100787/250000)⟩] ++ state21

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
  exact false_of_endpoints (l := 318) (u := 0)
    (index := areaIndex (3,5,7)) (low := (93/1000)) (high := (41039/500000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppmppmpp

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
