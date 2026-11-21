module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppppmmpppmpmppmm

/-! Scalar-area row `rppppmmpppmpmppmm` of the six-contact IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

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
open ScalarTrace


namespace rppppmmpppmpmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩,
    ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,9),false,(3165732607/6130850000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,9),false,(654699218697/1226170000000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
    ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,9),true,(279/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,9) true ((3165732607/6130850000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC053 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,9) true ((654699218697/1226170000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC065 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 7)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,2,9) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,3,9) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,5,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (4,1,8) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (4,1,8) 9)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,6,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause10 : Clause := [(rel10.index facts false).getD []]

def rel11 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨7,0,2,5,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨7,0,2,5,9⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨7,0,3,5,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨7,0,5,1,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨7,2,3,5,9⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨7,3,5,1,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨8,0,2,4,1⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,2,4,1,6⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,4,1,6,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.quad (0,3,8,4) [7, 9] true)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (0,3,8,9) [7] true)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.quad (3,8,9,5) [6] false)

def clause35 : Clause := [(rel35.index facts true).getD []]

def terms36 : SignedPoly := [(3,[(0,9,3)]), (5,[(0,9,4)]), (3,[(0,9,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply signed_clause hs terms36 _ (by decide +kernel)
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
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms37 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms38 : SignedPoly := [(3,[(1,8,3)]), (5,[(1,8,4)]), (-11,[(1,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).2
  change 11*sarea (W 1) (W 8) (W 9) ≤ max (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + max (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + max (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel39 : Relation := (.fan (0,2,8) 7)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (0,3,5) 7)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.fan (0,3,8) 7)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (0,4,8) 9)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (0,5,9) 6)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,5,8) 6)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (4,1,9) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (4,6,8) 9)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (4,7,8) 9)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.fan (5,7,8) 6)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.fan (5,7,9) 6)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨0,3,4,7,8⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨0,3,5,7,9⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨2,0,5,7,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨4,2,3,1,9⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨4,3,5,1,8⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨5,0,3,6,9⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨8,2,4,1,9⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨9,0,2,6,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨9,0,4,6,8⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def terms67 : SignedPoly := [(3,[(6,8,3)]), (5,[(6,8,4)]), (-11,[(6,8,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply signed_clause hs terms67 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).2
  change 11*sarea (W 6) (W 8) (W 9) ≤ max (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + max (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + max (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel68 : Relation := (.fan (0,3,4) 7)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.fan (2,4,8) 9)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.fan (2,5,9) 6)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (2,1,8) 7)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (3,4,8) 9)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (3,5,1) 7)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.fan (3,1,8) 7)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (4,1,7) 6)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨2,0,5,7,9⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨2,4,5,1,7⟩)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨4,3,1,6,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨5,3,1,6,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨1,3,6,7,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨6,3,4,5,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,4,1,7,9⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.fan (0,2,4) 7)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.fan (3,4,5) 6)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.fan (3,1,6) 7)

def clause87 : Clause := [(rel87.index facts false).getD []]

def rel88 : Relation := (.fan (5,1,9) 6)

def clause88 : Clause := [(rel88.index facts true).getD []]

def rel89 : Relation := (.plucker ⟨4,0,2,6,8⟩)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.plucker ⟨7,3,5,1,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def terms91 : SignedPoly := [(3,[(0,8,3)]), (5,[(0,8,4)]), (-11,[(0,8,9)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply signed_clause hs terms91 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).2
  change 11*sarea (W 0) (W 8) (W 9) ≤ max (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + max (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + max (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel92 : Relation := (.fan (0,5,8) 6)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.fan (2,4,5) 6)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.fan (4,5,7) 6)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨0,3,5,7,8⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨4,0,3,6,8⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨1,0,3,4,6⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨7,0,4,1,8⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨7,2,3,4,5⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.plucker ⟨8,3,4,1,6⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.fan (0,4,1) 6)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.fan (2,1,6) 7)

def clause103 : Clause := [(rel103.index facts false).getD []]

def rel104 : Relation := (.fan (3,5,8) 6)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨0,3,6,7,8⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨3,2,5,7,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨5,0,2,3,7⟩)

def clause107 : Clause := [(rel107.index facts false).getD []]

def rel108 : Relation := (.plucker ⟨1,0,2,4,6⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause109 : Clause := [(rel109.index facts false).getD []]

def rel110 : Relation := (.plucker ⟨9,0,3,6,8⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.fan (0,2,6) 7)

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.fan (0,3,6) 7)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.fan (3,5,9) 6)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.fan (3,1,9) 7)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.fan (5,1,8) 6)

def clause115 : Clause := [(rel115.index facts true).getD []]

def rel116 : Relation := (.plucker ⟨2,0,4,5,7⟩)

def clause116 : Clause := [(rel116.index facts true).getD []]

def rel117 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.plucker ⟨3,5,1,7,9⟩)

def clause118 : Clause := [(rel118.index facts false).getD []]

def rel119 : Relation := (.plucker ⟨5,2,3,6,9⟩)

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.plucker ⟨1,3,5,7,8⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause121 : Clause := [(rel121.index facts true).getD []]

def rel122 : Relation := (.plucker ⟨7,0,5,1,8⟩)

def clause122 : Clause := [(rel122.index facts true).getD []]

def rel123 : Relation := (.plucker ⟨8,0,2,4,6⟩)

def clause123 : Clause := [(rel123.index facts false).getD []]

def rel124 : Relation := (.plucker ⟨9,3,1,6,8⟩)

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.fan (2,4,1) 6)

def clause125 : Clause := [(rel125.index facts true).getD []]

def rel126 : Relation := (.fan (3,4,1) 6)

def clause126 : Clause := [(rel126.index facts true).getD []]

def rel127 : Relation := (.plucker ⟨7,2,4,1,6⟩)

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.plucker ⟨8,0,4,6,7⟩)

def clause128 : Clause := [(rel128.index facts false).getD []]

def rel129 : Relation := (.plucker ⟨8,4,6,7,9⟩)

def clause129 : Clause := [(rel129.index facts false).getD []]

def rel130 : Relation := (.plucker ⟨3,2,6,7,8⟩)

def clause130 : Clause := [(rel130.index facts true).getD []]

def rel131 : Relation := (.plucker ⟨6,2,3,5,8⟩)

def clause131 : Clause := [(rel131.index facts true).getD []]

def rel132 : Relation := (.plucker ⟨7,2,3,4,6⟩)

def clause132 : Clause := [(rel132.index facts false).getD []]

def rel133 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause133 : Clause := [(rel133.index facts true).getD []]

def rel134 : Relation := (.plucker ⟨7,2,3,1,8⟩)

def clause134 : Clause := [(rel134.index facts true).getD []]

def rel135 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨2,5,1,7,8⟩)

def clause136 : Clause := [(rel136.index facts false).getD []]

def rel137 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause138 : Clause := [(rel138.index facts false).getD []]

def rel139 : Relation := (.plucker ⟨1,3,6,8,9⟩)

def clause139 : Clause := [(rel139.index facts false).getD []]

def rel140 : Relation := (.plucker ⟨7,0,2,1,8⟩)

def clause140 : Clause := [(rel140.index facts false).getD []]

def rel141 : Relation := (.plucker ⟨7,2,4,5,1⟩)

def clause141 : Clause := [(rel141.index facts true).getD []]

def rel142 : Relation := (.plucker ⟨7,3,4,5,1⟩)

def clause142 : Clause := [(rel142.index facts true).getD []]

def rel143 : Relation := (.fan (0,4,5) 6)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause144 : Clause := [(rel144.index facts false).getD []]

def rel145 : Relation := (.plucker ⟨7,0,2,3,5⟩)

def clause145 : Clause := [(rel145.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 false (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,4) [7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,9) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [6] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    clause38_holds p hs,
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    clause67_holds p hs,
    equation_clause hs rel68 true (by decide) (by decide +kernel),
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
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    equation_clause hs rel88 true (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    clause91_holds p hs,
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 false (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 false (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 false (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 true (by decide) (by decide +kernel),
    equation_clause hs rel116 true (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 false (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    equation_clause hs rel122 true (by decide) (by decide +kernel),
    equation_clause hs rel123 false (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 true (by decide) (by decide +kernel),
    equation_clause hs rel126 true (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 false (by decide) (by decide +kernel),
    equation_clause hs rel129 false (by decide) (by decide +kernel),
    equation_clause hs rel130 true (by decide) (by decide +kernel),
    equation_clause hs rel131 true (by decide) (by decide +kernel),
    equation_clause hs rel132 false (by decide) (by decide +kernel),
    equation_clause hs rel133 true (by decide) (by decide +kernel),
    equation_clause hs rel134 true (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 false (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 false (by decide) (by decide +kernel),
    equation_clause hs rel139 false (by decide) (by decide +kernel),
    equation_clause hs rel140 false (by decide) (by decide +kernel),
    equation_clause hs rel141 true (by decide) (by decide +kernel),
    equation_clause hs rel142 true (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 false (by decide) (by decide +kernel),
    equation_clause hs rel145 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[20, 74, 53],⟨areaIndex (0,5,7),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[20, 75, 62],⟨areaIndex (2,7,9),false,(347939/1000000)⟩⟩,
    ⟨.polynomial 2,[18, 73, 63],⟨areaIndex (3,7,9),false,(165181/500000)⟩⟩, ⟨.polynomial 3,[8, 39, 31],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 4,[8, 46, 30],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 5,[9, 41, 29],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 6,[81, 72, 79, 73, 27],⟨areaIndex (0,6,8),true,(76863/500000)⟩⟩, ⟨.polynomial 7,[84, 63, 83, 66, 28],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 8,[84, 63, 81, 64, 29],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩, ⟨.polynomial 9,[1, 59, 66, 60, 16],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩,
    ⟨.polynomial 10,[0, 50, 66, 60, 21],⟨areaIndex (2,4,8),true,(71431/250000)⟩⟩, ⟨.polynomial 11,[62, 47, 60, 51, 21],⟨areaIndex (4,1,9),true,(75709/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,1,9),true,(75709/200000)⟩, ⟨areaIndex (2,4,8),true,(71431/250000)⟩, ⟨areaIndex (2,3,4),true,(1851/15625)⟩,
    ⟨areaIndex (2,1,8),true,(325223/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,6,8),true,(76863/500000)⟩,
    ⟨areaIndex (4,1,9),false,(547371/1000000)⟩, ⟨areaIndex (4,6,8),false,(547371/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩,
    ⟨areaIndex (3,7,9),false,(165181/500000)⟩, ⟨areaIndex (2,7,9),false,(347939/1000000)⟩, ⟨areaIndex (0,5,7),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[88, 52, 80, 3, 26],⟨areaIndex (0,1,8),true,(156791/1000000)⟩⟩, ⟨.polynomial 13,[55, 37, 53, 38, 7],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩,
    ⟨.polynomial 14,[88, 44, 76, 67, 13],⟨areaIndex (2,7,8),true,(4959/40000)⟩⟩, ⟨.polynomial 15,[89, 44, 76, 68, 14],⟨areaIndex (2,7,9),true,(4959/40000)⟩⟩,
    ⟨.polynomial 16,[87, 46, 78, 63, 15],⟨areaIndex (3,7,8),true,(4959/40000)⟩⟩, ⟨.polynomial 17,[88, 46, 78, 64, 14],⟨areaIndex (0,5,7),true,(104721/1000000)⟩⟩,
    ⟨.polynomial 17,[89, 47, 79, 65, 17],⟨areaIndex (3,7,9),true,(4959/40000)⟩⟩, ⟨.polynomial 18,[82, 48, 80, 54, 18],⟨areaIndex (1,7,9),true,(4959/40000)⟩⟩,
    ⟨.polynomial 19,[78, 49, 73, 1, 18],⟨areaIndex (3,5,7),true,(10771/100000)⟩⟩, ⟨.polynomial 20,[0, 1, 66, 50, 18],⟨areaIndex (5,1,7),true,(118961/1000000)⟩⟩,
    ⟨.polynomial 21,[95, 62, 9, 11, 37],⟨areaIndex (2,1,8),true,(6573/20000)⟩⟩, ⟨.polynomial 22,[93, 63, 10, 73, 38],⟨areaIndex (3,1,8),true,(327197/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(327197/1000000)⟩, ⟨areaIndex (2,1,8),true,(6573/20000)⟩, ⟨areaIndex (5,1,7),true,(118961/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(10771/100000)⟩, ⟨areaIndex (1,7,9),true,(4959/40000)⟩, ⟨areaIndex (3,7,9),true,(4959/40000)⟩,
    ⟨areaIndex (0,5,7),true,(104721/1000000)⟩, ⟨areaIndex (3,7,8),true,(4959/40000)⟩, ⟨areaIndex (2,7,9),true,(4959/40000)⟩,
    ⟨areaIndex (2,7,8),true,(4959/40000)⟩, ⟨areaIndex (1,6,8),true,(133713/1000000)⟩, ⟨areaIndex (0,1,8),true,(156791/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 23,[11, 61, 86, 64, 39],⟨areaIndex (1,7,8),true,(29853/200000)⟩⟩, ⟨.polynomial 24,[14, 11, 2, 63, 29],⟨areaIndex (2,6,8),true,(1417/8000)⟩⟩,
    ⟨.polynomial 25,[32, 30, 2, 62, 76],⟨areaIndex (1,8,9),false,(298363/1000000)⟩⟩, ⟨.polynomial 26,[65, 2, 64, 13, 31],⟨areaIndex (6,7,8),true,(53827/500000)⟩⟩,
    ⟨.polynomial 27,[68, 51, 64, 14, 23],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 28,[98, 65, 89, 78, 35],⟨areaIndex (0,4,9),true,(279/1250)⟩⟩,
    ⟨.polynomial 29,[0, 58, 94, 66, 26],⟨areaIndex (0,8,9),true,(98921/1000000)⟩⟩, ⟨.polynomial 30,[80, 53, 12, 67, 37],⟨areaIndex (4,7,9),true,(26037/200000)⟩⟩,
    ⟨.polynomial 31,[20, 55, 68, 57, 5],⟨areaIndex (4,6,9),true,(7349/50000)⟩⟩, ⟨.polynomial 32,[43],⟨areaIndex (0,3,4),true,(403/1000)⟩⟩,
    ⟨.polynomial 33,[40],⟨areaIndex (0,3,9),true,(147/500)⟩⟩, ⟨.polynomial 34,[45],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (0,3,9),true,(147/500)⟩, ⟨areaIndex (0,3,4),true,(403/1000)⟩,
    ⟨areaIndex (4,6,9),true,(7349/50000)⟩, ⟨areaIndex (4,7,9),true,(26037/200000)⟩, ⟨areaIndex (0,8,9),true,(98921/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(279/1250)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩, ⟨areaIndex (6,7,8),true,(53827/500000)⟩,
    ⟨areaIndex (1,8,9),false,(298363/1000000)⟩, ⟨areaIndex (2,6,8),true,(1417/8000)⟩, ⟨areaIndex (1,7,8),true,(29853/200000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[42],⟨areaIndex (3,5,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[55, 54, 40, 39, 38, 37],⟨areaIndex (0,3,9),false,(31861/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[110, 105, 31, 41, 40, 39, 38],⟨areaIndex (0,6,9),true,(5009/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[109, 54, 42, 41, 40, 39],⟨areaIndex (0,8,9),false,(253667/1000000)⟩⟩,
    ⟨.polynomial 36,[5, 9],⟨areaIndex (0,4,9),true,(29469/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, false⟩,[53, 49, 44, 43, 42, 41],⟨areaIndex (3,5,9),false,(1503/2500)⟩⟩,
    ⟨.polynomial 37,[5, 70],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[19, 47, 46, 45, 44, 43],⟨areaIndex (1,8,9),false,(48823/200000)⟩⟩,
    ⟨.polynomial 38,[48, 15],⟨areaIndex (3,1,8),false,(353321/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[89, 84, 17, 48, 47, 46, 45],⟨areaIndex (6,7,9),true,(24249/250000)⟩⟩,
    ⟨.polynomial 39,[120, 108, 31],⟨areaIndex (0,2,8),true,(12399/40000)⟩⟩, ⟨.polynomial 1,[121, 108, 31],⟨areaIndex (0,2,9),true,(12399/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(12399/40000)⟩, ⟨areaIndex (0,2,8),true,(12399/40000)⟩, ⟨areaIndex (6,7,9),true,(24249/250000)⟩,
    ⟨areaIndex (3,1,8),false,(353321/500000)⟩, ⟨areaIndex (1,8,9),false,(48823/200000)⟩, ⟨areaIndex (4,5,9),true,(1161/5000)⟩,
    ⟨areaIndex (3,5,9),false,(1503/2500)⟩, ⟨areaIndex (0,4,9),true,(29469/125000)⟩, ⟨areaIndex (0,8,9),false,(253667/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(5009/31250)⟩, ⟨areaIndex (0,3,9),false,(31861/62500)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 40,[119, 30, 27],⟨areaIndex (0,3,5),true,(305431/1000000)⟩⟩, ⟨.polynomial 41,[120, 111, 32],⟨areaIndex (0,3,8),true,(12399/40000)⟩⟩,
    ⟨.polynomial 2,[121, 111, 31],⟨areaIndex (0,3,9),true,(12399/40000)⟩⟩, ⟨.polynomial 2,[13, 122, 112],⟨areaIndex (3,7,9),false,(5059/15625)⟩⟩,
    ⟨.polynomial 42,[11, 21, 88],⟨areaIndex (0,4,8),true,(427673/1000000)⟩⟩, ⟨.polynomial 43,[118, 14, 84],⟨areaIndex (0,5,9),true,(21643/62500)⟩⟩,
    ⟨.polynomial 44,[108, 28, 86],⟨areaIndex (2,5,8),true,(581/1600)⟩⟩, ⟨.polynomial 3,[12, 91, 83],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 4,[60, 98, 42],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 5,[61, 93, 28],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 45,[0, 100, 83],⟨areaIndex (4,6,9),false,(313741/1000000)⟩⟩, ⟨.polynomial 46,[26, 95, 82],⟨areaIndex (4,6,8),true,(16649/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(16649/50000)⟩, ⟨areaIndex (4,6,9),false,(313741/1000000)⟩, ⟨areaIndex (4,1,9),false,(499741/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩, ⟨areaIndex (2,5,8),true,(581/1600)⟩,
    ⟨areaIndex (0,5,9),true,(21643/62500)⟩, ⟨areaIndex (0,4,8),true,(427673/1000000)⟩, ⟨areaIndex (3,7,9),false,(5059/15625)⟩,
    ⟨areaIndex (0,3,9),true,(12399/40000)⟩, ⟨areaIndex (0,3,8),true,(12399/40000)⟩, ⟨areaIndex (0,3,5),true,(305431/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 47,[28, 96, 82],⟨areaIndex (4,7,8),true,(63237/200000)⟩⟩, ⟨.polynomial 48,[94, 93, 33],⟨areaIndex (5,7,8),true,(146827/500000)⟩⟩,
    ⟨.polynomial 49,[95, 93, 16],⟨areaIndex (5,7,9),true,(70749/250000)⟩⟩, ⟨.polynomial 50,[139, 10, 16, 131, 84],⟨areaIndex (0,1,8),true,(93503/500000)⟩⟩,
    ⟨.polynomial 6,[139, 11, 17, 131, 85],⟨areaIndex (0,6,8),true,(219431/1000000)⟩⟩, ⟨.polynomial 51,[31, 127, 136, 12, 82],⟨areaIndex (0,4,7),true,(35023/250000)⟩⟩,
    ⟨.polynomial 52,[17, 127, 137, 12, 28],⟨areaIndex (0,5,7),true,(23779/200000)⟩⟩, ⟨.polynomial 7,[144, 123, 143, 57, 88],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩,
    ⟨.polynomial 53,[142, 13, 21, 121, 88],⟨areaIndex (2,7,8),true,(134603/1000000)⟩⟩, ⟨.polynomial 9,[1, 119, 126, 120, 24],⟨areaIndex (2,3,4),true,(135523/1000000)⟩⟩,
    ⟨.polynomial 54,[34, 115, 121, 49, 79],⟨areaIndex (3,4,7),true,(182191/1000000)⟩⟩, ⟨.polynomial 55,[138, 10, 5, 11, 86],⟨areaIndex (4,6,7),true,(104833/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(104833/1000000)⟩, ⟨areaIndex (3,4,7),true,(182191/1000000)⟩, ⟨areaIndex (2,3,4),true,(135523/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(134603/1000000)⟩, ⟨areaIndex (2,3,1),true,(22383/200000)⟩, ⟨areaIndex (0,5,7),true,(23779/200000)⟩,
    ⟨areaIndex (0,4,7),true,(35023/250000)⟩, ⟨areaIndex (0,6,8),true,(219431/1000000)⟩, ⟨areaIndex (0,1,8),true,(93503/500000)⟩,
    ⟨areaIndex (5,7,9),true,(70749/250000)⟩, ⟨areaIndex (5,7,8),true,(146827/500000)⟩, ⟨areaIndex (4,7,8),true,(63237/200000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 10,[2, 112, 128, 122, 83],⟨areaIndex (2,4,8),true,(74497/250000)⟩⟩, ⟨.polynomial 56,[3, 61, 129, 122, 84],⟨areaIndex (2,4,9),true,(59997/500000)⟩⟩,
    ⟨.polynomial 57,[130, 18, 1, 117, 78],⟨areaIndex (2,4,5),true,(433537/1000000)⟩⟩, ⟨.polynomial 58,[126, 19, 125, 118, 79],⟨areaIndex (3,4,5),true,(431129/1000000)⟩⟩,
    ⟨.polynomial 59,[5, 112, 125, 15, 86],⟨areaIndex (4,7,9),true,(1699/12500)⟩⟩, ⟨.polynomial 60,[28, 108, 23, 125, 35],⟨areaIndex (0,5,6),true,(50407/500000)⟩⟩,
    ⟨.polynomial 61,[10, 119, 134, 123, 89],⟨areaIndex (2,1,7),true,(49599/500000)⟩⟩, ⟨.polynomial 13,[121, 50, 119, 104, 21],⟨areaIndex (1,6,8),true,(155321/1000000)⟩⟩,
    ⟨.polynomial 15,[154, 17, 141, 133, 79],⟨areaIndex (2,7,9),true,(62653/500000)⟩⟩, ⟨.polynomial 16,[152, 19, 143, 60, 80],⟨areaIndex (3,7,8),true,(133761/1000000)⟩⟩,
    ⟨.polynomial 17,[153, 19, 143, 61, 81],⟨areaIndex (3,7,9),true,(130209/1000000)⟩⟩, ⟨.polynomial 18,[146, 20, 144, 61, 82],⟨areaIndex (1,7,9),true,(66979/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(66979/500000)⟩, ⟨areaIndex (3,7,9),true,(130209/1000000)⟩, ⟨areaIndex (3,7,8),true,(133761/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(62653/500000)⟩, ⟨areaIndex (1,6,8),true,(155321/1000000)⟩, ⟨areaIndex (2,1,7),true,(49599/500000)⟩,
    ⟨areaIndex (0,5,6),true,(50407/500000)⟩, ⟨areaIndex (4,7,9),true,(1699/12500)⟩, ⟨areaIndex (3,4,5),true,(431129/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(433537/1000000)⟩, ⟨areaIndex (2,4,9),true,(59997/500000)⟩, ⟨areaIndex (2,4,8),true,(74497/250000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 19,[142, 21, 137, 1, 82],⟨areaIndex (3,5,7),true,(27611/250000)⟩⟩, ⟨.polynomial 20,[0, 1, 130, 22, 33],⟨areaIndex (5,1,7),true,(126981/1000000)⟩⟩,
    ⟨.polynomial 21,[39, 126, 22, 13, 101],⟨areaIndex (2,1,8),true,(373343/1000000)⟩⟩, ⟨.polynomial 22,[37, 127, 23, 137, 102],⟨areaIndex (3,1,8),true,(368449/1000000)⟩⟩,
    ⟨.polynomial 23,[24, 27, 150, 128, 103],⟨areaIndex (1,7,8),true,(17047/100000)⟩⟩, ⟨.polynomial 62,[36, 112, 24, 125, 32],⟨areaIndex (0,8,9),true,(118779/1000000)⟩⟩,
    ⟨.polynomial 24,[17, 10, 3, 30, 94],⟨areaIndex (2,6,8),true,(232623/1000000)⟩⟩, ⟨.polynomial 63,[18, 62, 4, 127, 95],⟨areaIndex (2,8,9),true,(20897/200000)⟩⟩,
    ⟨.polynomial 25,[142, 63, 4, 128, 96],⟨areaIndex (3,8,9),true,(1566/15625)⟩⟩, ⟨.polynomial 26,[33, 4, 32, 13, 97],⟨areaIndex (6,7,8),true,(28873/200000)⟩⟩,
    ⟨.polynomial 27,[134, 117, 130, 14, 37],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩, ⟨.polynomial 64,[47, 118, 56, 3, 55],⟨areaIndex (2,6,9),true,(89833/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(89833/500000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩, ⟨areaIndex (6,7,8),true,(28873/200000)⟩,
    ⟨areaIndex (3,8,9),true,(1566/15625)⟩, ⟨areaIndex (2,8,9),true,(20897/200000)⟩, ⟨areaIndex (2,6,8),true,(232623/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(118779/1000000)⟩, ⟨areaIndex (1,7,8),true,(17047/100000)⟩, ⟨areaIndex (3,1,8),true,(368449/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(373343/1000000)⟩, ⟨areaIndex (5,1,7),true,(126981/1000000)⟩, ⟨areaIndex (3,5,7),true,(27611/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 28,[45, 132, 6, 145, 102],⟨areaIndex (0,4,9),true,(64313/250000)⟩⟩, ⟨.polynomial 65,[0, 120, 58, 133, 38],⟨areaIndex (0,8,9),true,(15471/125000)⟩⟩,
    ⟨.polynomial 66,[86, 126, 134, 132, 54],⟨areaIndex (4,5,9),true,(250503/1000000)⟩⟩, ⟨.polynomial 31,[87, 122, 135, 124, 55],⟨areaIndex (4,6,9),true,(179643/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[172, 167, 35, 103, 102, 101, 100],⟨areaIndex (0,6,9),true,(5569/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[51, 116, 104, 103, 102, 101],⟨areaIndex (0,8,9),false,(245219/1000000)⟩⟩,
    ⟨.polynomial 36,[51, 4],⟨areaIndex (0,4,9),true,(52049/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[15, 107, 106, 105, 104, 103],⟨areaIndex (1,8,9),false,(46573/200000)⟩⟩,
    ⟨.polynomial 38,[108, 9],⟨areaIndex (3,1,8),false,(650663/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[149, 33, 11, 108, 107, 106, 105],⟨areaIndex (6,7,9),true,(22047/200000)⟩⟩,
    ⟨.polynomial 67,[49, 129],⟨areaIndex (3,6,8),false,(50343/100000)⟩⟩, ⟨.polynomial 39,[181, 169, 38],⟨areaIndex (0,2,8),true,(320603/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(320603/1000000)⟩, ⟨areaIndex (3,6,8),false,(50343/100000)⟩, ⟨areaIndex (6,7,9),true,(22047/200000)⟩,
    ⟨areaIndex (3,1,8),false,(650663/1000000)⟩, ⟨areaIndex (1,8,9),false,(46573/200000)⟩, ⟨areaIndex (0,4,9),true,(52049/200000)⟩,
    ⟨areaIndex (0,8,9),false,(245219/1000000)⟩, ⟨areaIndex (0,6,9),true,(5569/31250)⟩, ⟨areaIndex (4,6,9),true,(179643/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(250503/1000000)⟩, ⟨areaIndex (0,8,9),true,(15471/125000)⟩, ⟨areaIndex (0,4,9),true,(64313/250000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 1,[182, 169, 27],⟨areaIndex (0,2,9),true,(155653/500000)⟩⟩, ⟨.polynomial 68,[180, 43, 38],⟨areaIndex (0,3,4),true,(415283/1000000)⟩⟩,
    ⟨.polynomial 40,[181, 43, 25],⟨areaIndex (0,3,5),true,(322339/1000000)⟩⟩, ⟨.polynomial 41,[182, 173, 29],⟨areaIndex (0,3,8),true,(319761/1000000)⟩⟩,
    ⟨.polynomial 2,[183, 173, 29],⟨areaIndex (0,3,9),true,(316209/1000000)⟩⟩, ⟨.polynomial 42,[10, 15, 149],⟨areaIndex (0,4,8),true,(477013/1000000)⟩⟩,
    ⟨.polynomial 43,[36, 13, 145],⟨areaIndex (0,5,9),true,(186011/500000)⟩⟩, ⟨.polynomial 69,[41, 23, 151],⟨areaIndex (2,4,8),true,(317479/1000000)⟩⟩,
    ⟨.polynomial 44,[170, 25, 148],⟨areaIndex (2,5,8),true,(418623/1000000)⟩⟩, ⟨.polynomial 70,[171, 21, 148],⟨areaIndex (2,5,9),true,(182833/500000)⟩⟩,
    ⟨.polynomial 71,[39, 49, 29],⟨areaIndex (2,1,8),true,(404271/1000000)⟩⟩, ⟨.polynomial 72,[168, 26, 155],⟨areaIndex (3,4,8),true,(17889/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(17889/62500)⟩, ⟨areaIndex (2,1,8),true,(404271/1000000)⟩, ⟨areaIndex (2,5,9),true,(182833/500000)⟩,
    ⟨areaIndex (2,5,8),true,(418623/1000000)⟩, ⟨areaIndex (2,4,8),true,(317479/1000000)⟩, ⟨areaIndex (0,5,9),true,(186011/500000)⟩,
    ⟨areaIndex (0,4,8),true,(477013/1000000)⟩, ⟨areaIndex (0,3,9),true,(316209/1000000)⟩, ⟨areaIndex (0,3,8),true,(319761/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(322339/1000000)⟩, ⟨areaIndex (0,3,4),true,(415283/1000000)⟩, ⟨areaIndex (0,2,9),true,(155653/500000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 73,[35, 165, 34],⟨areaIndex (3,5,1),true,(13217/40000)⟩⟩, ⟨.polynomial 74,[166, 39, 32],⟨areaIndex (3,1,8),true,(397231/1000000)⟩⟩,
    ⟨.polynomial 3,[23, 158, 150],⟨areaIndex (4,5,8),true,(436503/1000000)⟩⟩, ⟨.polynomial 75,[165, 51, 150],⟨areaIndex (4,1,7),true,(290833/1000000)⟩⟩,
    ⟨.polynomial 4,[128, 166, 44],⟨areaIndex (4,6,8),false,(9701/20000)⟩⟩, ⟨.polynomial 5,[129, 161, 30],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩,
    ⟨.polynomial 45,[0, 26, 151],⟨areaIndex (4,1,6),false,(211831/1000000)⟩⟩, ⟨.polynomial 45,[1, 169, 152],⟨areaIndex (4,6,9),false,(149237/500000)⟩⟩,
    ⟨.polynomial 46,[28, 164, 151],⟨areaIndex (4,6,8),true,(365643/1000000)⟩⟩, ⟨.polynomial 47,[52, 165, 151],⟨areaIndex (4,7,8),true,(1006/3125)⟩⟩,
    ⟨.polynomial 48,[163, 162, 36],⟨areaIndex (5,7,8),true,(66073/200000)⟩⟩, ⟨.polynomial 49,[164, 162, 25],⟨areaIndex (5,7,9),true,(59247/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(59247/200000)⟩, ⟨areaIndex (5,7,8),true,(66073/200000)⟩, ⟨areaIndex (4,7,8),true,(1006/3125)⟩,
    ⟨areaIndex (4,6,8),true,(365643/1000000)⟩, ⟨areaIndex (4,6,9),false,(149237/500000)⟩, ⟨areaIndex (4,1,6),false,(211831/1000000)⟩,
    ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,6,8),false,(9701/20000)⟩, ⟨areaIndex (4,1,7),true,(290833/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(436503/1000000)⟩, ⟨areaIndex (3,1,8),true,(397231/1000000)⟩, ⟨areaIndex (3,5,1),true,(13217/40000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 50,[208, 18, 24, 200, 153],⟨areaIndex (0,1,8),true,(99097/500000)⟩⟩, ⟨.polynomial 6,[208, 19, 25, 200, 154],⟨areaIndex (0,6,8),true,(48257/200000)⟩⟩,
    ⟨.polynomial 51,[24, 196, 205, 20, 151],⟨areaIndex (0,4,7),true,(30097/200000)⟩⟩, ⟨.polynomial 52,[24, 196, 206, 20, 97],⟨areaIndex (0,5,7),true,(63337/500000)⟩⟩,
    ⟨.polynomial 7,[213, 192, 212, 66, 157],⟨areaIndex (2,3,1),true,(22853/200000)⟩⟩, ⟨.polynomial 53,[211, 20, 29, 190, 157],⟨areaIndex (2,7,8),true,(147827/1000000)⟩⟩,
    ⟨.polynomial 76,[212, 20, 29, 191, 158],⟨areaIndex (2,7,9),true,(67689/500000)⟩⟩, ⟨.polynomial 77,[64, 60, 195, 192, 152],⟨areaIndex (2,4,7),true,(17459/100000)⟩⟩,
    ⟨.polynomial 9,[3, 20, 197, 191, 35],⟨areaIndex (2,3,4),true,(74729/500000)⟩⟩, ⟨.polynomial 54,[65, 186, 192, 56, 150],⟨areaIndex (3,4,7),true,(94759/500000)⟩⟩,
    ⟨.polynomial 55,[209, 12, 7, 13, 157],⟨areaIndex (4,6,7),true,(58557/500000)⟩⟩, ⟨.polynomial 78,[2, 179, 27, 192, 153],⟨areaIndex (2,4,9),true,(63673/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(63673/500000)⟩, ⟨areaIndex (4,6,7),true,(58557/500000)⟩, ⟨areaIndex (3,4,7),true,(94759/500000)⟩,
    ⟨areaIndex (2,3,4),true,(74729/500000)⟩, ⟨areaIndex (2,4,7),true,(17459/100000)⟩, ⟨areaIndex (2,7,9),true,(67689/500000)⟩,
    ⟨areaIndex (2,7,8),true,(147827/1000000)⟩, ⟨areaIndex (2,3,1),true,(22853/200000)⟩, ⟨areaIndex (0,5,7),true,(63337/500000)⟩,
    ⟨areaIndex (0,4,7),true,(30097/200000)⟩, ⟨areaIndex (0,6,8),true,(48257/200000)⟩, ⟨areaIndex (0,1,8),true,(99097/500000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 57,[200, 21, 28, 187, 148],⟨areaIndex (2,4,5),true,(453329/1000000)⟩⟩, ⟨.polynomial 79,[196, 16, 155, 18, 149],⟨areaIndex (3,4,6),true,(247517/1000000)⟩⟩,
    ⟨.polynomial 59,[4, 182, 195, 16, 156],⟨areaIndex (4,7,9),true,(139483/1000000)⟩⟩, ⟨.polynomial 60,[36, 178, 32, 195, 105],⟨areaIndex (0,5,6),true,(107411/1000000)⟩⟩,
    ⟨.polynomial 80,[27, 179, 196, 182, 106],⟨areaIndex (5,1,6),true,(1473/15625)⟩⟩, ⟨.polynomial 61,[12, 25, 205, 194, 160],⟨areaIndex (2,1,7),true,(101277/1000000)⟩⟩,
    ⟨.polynomial 81,[196, 61, 195, 70, 45],⟨areaIndex (1,6,7),true,(1489/15625)⟩⟩, ⟨.polynomial 13,[193, 56, 191, 176, 25],⟨areaIndex (1,6,8),true,(81573/500000)⟩⟩,
    ⟨.polynomial 82,[28, 57, 140, 63, 156],⟨areaIndex (1,7,9),true,(29963/200000)⟩⟩, ⟨.polynomial 83,[7, 185, 201, 24, 46],⟨areaIndex (4,5,6),true,(11327/100000)⟩⟩,
    ⟨.polynomial 16,[225, 23, 216, 69, 153],⟨areaIndex (3,7,8),true,(73453/500000)⟩⟩, ⟨.polynomial 17,[226, 23, 216, 70, 154],⟨areaIndex (3,7,9),true,(33883/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(33883/250000)⟩, ⟨areaIndex (3,7,8),true,(73453/500000)⟩, ⟨areaIndex (4,5,6),true,(11327/100000)⟩,
    ⟨areaIndex (1,7,9),true,(29963/200000)⟩, ⟨areaIndex (1,6,8),true,(81573/500000)⟩, ⟨areaIndex (1,6,7),true,(1489/15625)⟩,
    ⟨areaIndex (2,1,7),true,(101277/1000000)⟩, ⟨areaIndex (5,1,6),true,(1473/15625)⟩, ⟨areaIndex (0,5,6),true,(107411/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(139483/1000000)⟩, ⟨areaIndex (3,4,6),true,(247517/1000000)⟩, ⟨areaIndex (2,4,5),true,(453329/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 19,[214, 24, 209, 0, 154],⟨areaIndex (3,5,7),true,(57703/500000)⟩⟩, ⟨.polynomial 20,[0, 4, 202, 25, 105],⟨areaIndex (5,1,7),true,(17311/125000)⟩⟩,
    ⟨.polynomial 23,[25, 28, 220, 198, 173],⟨areaIndex (1,7,8),true,(176913/1000000)⟩⟩, ⟨.polynomial 62,[45, 182, 25, 195, 34],⟨areaIndex (0,8,9),true,(137721/1000000)⟩⟩,
    ⟨.polynomial 24,[44, 8, 41, 31, 164],⟨areaIndex (2,6,8),true,(272187/1000000)⟩⟩, ⟨.polynomial 63,[45, 66, 42, 197, 165],⟨areaIndex (2,8,9),true,(59377/500000)⟩⟩,
    ⟨.polynomial 25,[42, 67, 40, 198, 166],⟨areaIndex (3,8,9),true,(111217/1000000)⟩⟩, ⟨.polynomial 26,[34, 4, 33, 11, 167],⟨areaIndex (6,7,8),true,(159819/1000000)⟩⟩,
    ⟨.polynomial 27,[204, 187, 200, 12, 39],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 84,[35, 0, 201, 6, 169],⟨areaIndex (7,8,9),true,(47287/500000)⟩⟩,
    ⟨.polynomial 64,[57, 189, 65, 4, 64],⟨areaIndex (2,6,9),true,(40873/200000)⟩⟩, ⟨.polynomial 28,[54, 203, 7, 216, 173],⟨areaIndex (0,4,9),true,(136179/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(136179/500000)⟩, ⟨areaIndex (2,6,9),true,(40873/200000)⟩, ⟨areaIndex (7,8,9),true,(47287/500000)⟩,
    ⟨areaIndex (1,8,9),true,(164343/1000000)⟩, ⟨areaIndex (6,7,8),true,(159819/1000000)⟩, ⟨areaIndex (3,8,9),true,(111217/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(59377/500000)⟩, ⟨areaIndex (2,6,8),true,(272187/1000000)⟩, ⟨areaIndex (0,8,9),true,(137721/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(176913/1000000)⟩, ⟨areaIndex (5,1,7),true,(17311/125000)⟩, ⟨areaIndex (3,5,7),true,(57703/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 65,[0, 191, 67, 204, 40],⟨areaIndex (0,8,9),true,(140389/1000000)⟩⟩, ⟨.polynomial 31,[157, 192, 205, 194, 65],⟨areaIndex (4,6,9),true,(94161/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[242, 237, 36, 173, 172, 171, 170],⟨areaIndex (0,6,9),true,(23021/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[59, 186, 174, 173, 172, 171],⟨areaIndex (0,8,9),false,(4851/20000)⟩⟩,
    ⟨.polynomial 36,[59, 3],⟨areaIndex (0,4,9),true,(136979/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[51, 177, 176, 175, 174, 173],⟨areaIndex (1,8,9),false,(45003/200000)⟩⟩,
    ⟨.polynomial 38,[178, 9],⟨areaIndex (3,1,8),false,(309847/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[219, 32, 11, 178, 177, 176, 175],⟨areaIndex (6,7,9),true,(117799/1000000)⟩⟩,
    ⟨.polynomial 67,[51, 199],⟨areaIndex (3,6,8),false,(467417/1000000)⟩⟩, ⟨.polynomial 85,[251, 42, 37],⟨areaIndex (0,2,4),true,(16723/40000)⟩⟩,
    ⟨.polynomial 39,[252, 240, 40],⟨areaIndex (0,2,8),true,(333827/1000000)⟩⟩, ⟨.polynomial 1,[253, 240, 40],⟨areaIndex (0,2,9),true,(160689/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(160689/500000)⟩, ⟨areaIndex (0,2,8),true,(333827/1000000)⟩, ⟨areaIndex (0,2,4),true,(16723/40000)⟩,
    ⟨areaIndex (3,6,8),false,(467417/1000000)⟩, ⟨areaIndex (6,7,9),true,(117799/1000000)⟩, ⟨areaIndex (3,1,8),false,(309847/500000)⟩,
    ⟨areaIndex (1,8,9),false,(45003/200000)⟩, ⟨areaIndex (0,4,9),true,(136979/500000)⟩, ⟨areaIndex (0,8,9),false,(4851/20000)⟩,
    ⟨areaIndex (0,6,9),true,(23021/125000)⟩, ⟨areaIndex (4,6,9),true,(94161/500000)⟩, ⟨areaIndex (0,8,9),true,(140389/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 68,[251, 45, 38],⟨areaIndex (0,3,4),true,(433003/1000000)⟩⟩, ⟨.polynomial 40,[252, 45, 24],⟨areaIndex (0,3,5),true,(8377/25000)⟩⟩,
    ⟨.polynomial 41,[253, 244, 27],⟨areaIndex (0,3,8),true,(166453/500000)⟩⟩, ⟨.polynomial 2,[254, 244, 27],⟨areaIndex (0,3,9),true,(80383/250000)⟩⟩,
    ⟨.polynomial 42,[11, 15, 220],⟨areaIndex (0,4,8),true,(507347/1000000)⟩⟩, ⟨.polynomial 43,[37, 14, 216],⟨areaIndex (0,5,9),true,(384579/1000000)⟩⟩,
    ⟨.polynomial 69,[42, 24, 222],⟨areaIndex (2,4,8),true,(3391/10000)⟩⟩, ⟨.polynomial 44,[241, 26, 219],⟨areaIndex (2,5,8),true,(458187/1000000)⟩⟩,
    ⟨.polynomial 70,[242, 21, 219],⟨areaIndex (2,5,9),true,(78073/200000)⟩⟩, ⟨.polynomial 71,[39, 51, 30],⟨areaIndex (2,1,8),true,(426017/1000000)⟩⟩,
    ⟨.polynomial 86,[44, 238, 36],⟨areaIndex (3,4,5),true,(453787/1000000)⟩⟩, ⟨.polynomial 72,[240, 28, 227],⟨areaIndex (3,4,8),true,(297217/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(297217/1000000)⟩, ⟨areaIndex (3,4,5),true,(453787/1000000)⟩, ⟨areaIndex (2,1,8),true,(426017/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(78073/200000)⟩, ⟨areaIndex (2,5,8),true,(458187/1000000)⟩, ⟨areaIndex (2,4,8),true,(3391/10000)⟩,
    ⟨areaIndex (0,5,9),true,(384579/1000000)⟩, ⟨areaIndex (0,4,8),true,(507347/1000000)⟩, ⟨areaIndex (0,3,9),true,(80383/250000)⟩,
    ⟨areaIndex (0,3,8),true,(166453/500000)⟩, ⟨areaIndex (0,3,5),true,(8377/25000)⟩, ⟨areaIndex (0,3,4),true,(433003/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 73,[35, 237, 34],⟨areaIndex (3,5,1),true,(173447/500000)⟩⟩, ⟨.polynomial 87,[238, 237, 42],⟨areaIndex (3,1,6),true,(17581/62500)⟩⟩,
    ⟨.polynomial 74,[239, 39, 35],⟨areaIndex (3,1,8),true,(416819/1000000)⟩⟩, ⟨.polynomial 74,[20, 240, 36],⟨areaIndex (3,7,8),false,(349781/1000000)⟩⟩,
    ⟨.polynomial 75,[238, 53, 45],⟨areaIndex (4,1,7),true,(30541/100000)⟩⟩, ⟨.polynomial 4,[201, 239, 45],⟨areaIndex (4,6,8),false,(19089/40000)⟩⟩,
    ⟨.polynomial 5,[202, 234, 33],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩, ⟨.polynomial 45,[0, 29, 224],⟨areaIndex (4,1,6),false,(97353/500000)⟩⟩,
    ⟨.polynomial 45,[1, 242, 225],⟨areaIndex (4,6,9),false,(72507/250000)⟩⟩, ⟨.polynomial 46,[31, 237, 224],⟨areaIndex (4,6,8),true,(187161/500000)⟩⟩,
    ⟨.polynomial 47,[55, 238, 36],⟨areaIndex (4,7,8),true,(327057/1000000)⟩⟩, ⟨.polynomial 88,[54, 234, 228],⟨areaIndex (5,1,9),true,(17517/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(17517/62500)⟩, ⟨areaIndex (4,7,8),true,(327057/1000000)⟩, ⟨areaIndex (4,6,8),true,(187161/500000)⟩,
    ⟨areaIndex (4,6,9),false,(72507/250000)⟩, ⟨areaIndex (4,1,6),false,(97353/500000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩,
    ⟨areaIndex (4,6,8),false,(19089/40000)⟩, ⟨areaIndex (4,1,7),true,(30541/100000)⟩, ⟨areaIndex (3,7,8),false,(349781/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(416819/1000000)⟩, ⟨areaIndex (3,1,6),true,(17581/62500)⟩, ⟨areaIndex (3,5,1),true,(173447/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 48,[237, 236, 40],⟨areaIndex (5,7,8),true,(345819/1000000)⟩⟩, ⟨.polynomial 49,[238, 236, 29],⟨areaIndex (5,7,9),true,(303799/1000000)⟩⟩,
    ⟨.polynomial 50,[282, 21, 27, 274, 227],⟨areaIndex (0,1,8),true,(103919/500000)⟩⟩, ⟨.polynomial 6,[282, 22, 28, 274, 228],⟨areaIndex (0,6,8),true,(127821/500000)⟩⟩,
    ⟨.polynomial 51,[27, 270, 279, 23, 225],⟨areaIndex (0,4,7),true,(158589/1000000)⟩⟩, ⟨.polynomial 52,[27, 270, 280, 23, 171],⟨areaIndex (0,5,7),true,(131289/1000000)⟩⟩,
    ⟨.polynomial 7,[287, 266, 286, 69, 231],⟨areaIndex (2,3,1),true,(14523/125000)⟩⟩, ⟨.polynomial 53,[285, 23, 32, 264, 231],⟨areaIndex (2,7,8),true,(158383/1000000)⟩⟩,
    ⟨.polynomial 76,[286, 23, 32, 265, 232],⟨areaIndex (2,7,9),true,(142331/1000000)⟩⟩, ⟨.polynomial 77,[68, 63, 269, 266, 226],⟨areaIndex (2,4,7),true,(44827/250000)⟩⟩,
    ⟨.polynomial 9,[3, 22, 271, 265, 39],⟨areaIndex (2,3,4),true,(1279/8000)⟩⟩, ⟨.polynomial 54,[24, 260, 266, 58, 224],⟨areaIndex (3,4,7),true,(198529/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(198529/1000000)⟩, ⟨areaIndex (2,3,4),true,(1279/8000)⟩, ⟨areaIndex (2,4,7),true,(44827/250000)⟩,
    ⟨areaIndex (2,7,9),true,(142331/1000000)⟩, ⟨areaIndex (2,7,8),true,(158383/1000000)⟩, ⟨areaIndex (2,3,1),true,(14523/125000)⟩,
    ⟨areaIndex (0,5,7),true,(131289/1000000)⟩, ⟨areaIndex (0,4,7),true,(158589/1000000)⟩, ⟨areaIndex (0,6,8),true,(127821/500000)⟩,
    ⟨areaIndex (0,1,8),true,(103919/500000)⟩, ⟨areaIndex (5,7,9),true,(303799/1000000)⟩, ⟨areaIndex (5,7,8),true,(345819/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 89,[38, 14, 283, 29, 231],⟨areaIndex (2,4,6),true,(129593/500000)⟩⟩, ⟨.polynomial 55,[284, 14, 8, 15, 232],⟨areaIndex (4,6,7),true,(61877/500000)⟩⟩,
    ⟨.polynomial 78,[3, 254, 31, 267, 228],⟨areaIndex (2,4,9),true,(34021/250000)⟩⟩, ⟨.polynomial 79,[270, 17, 229, 19, 223],⟨areaIndex (3,4,6),true,(65923/250000)⟩⟩,
    ⟨.polynomial 59,[4, 256, 269, 17, 230],⟨areaIndex (4,7,9),true,(143341/1000000)⟩⟩, ⟨.polynomial 60,[39, 252, 35, 269, 179],⟨areaIndex (0,5,6),true,(27831/250000)⟩⟩,
    ⟨.polynomial 80,[29, 253, 270, 18, 180],⟨areaIndex (5,1,6),true,(12127/125000)⟩⟩, ⟨.polynomial 61,[12, 26, 279, 268, 234],⟨areaIndex (2,1,7),true,(10361/100000)⟩⟩,
    ⟨.polynomial 81,[30, 65, 269, 72, 49],⟨areaIndex (1,6,7),true,(104789/1000000)⟩⟩, ⟨.polynomial 13,[267, 60, 265, 250, 26],⟨areaIndex (1,6,8),true,(167691/1000000)⟩⟩,
    ⟨.polynomial 83,[6, 258, 274, 24, 49],⟨areaIndex (4,5,6),true,(63471/500000)⟩⟩, ⟨.polynomial 16,[298, 22, 289, 70, 226],⟨areaIndex (3,7,8),true,(15371/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15371/100000)⟩, ⟨areaIndex (4,5,6),true,(63471/500000)⟩, ⟨areaIndex (1,6,8),true,(167691/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(104789/1000000)⟩, ⟨areaIndex (2,1,7),true,(10361/100000)⟩, ⟨areaIndex (5,1,6),true,(12127/125000)⟩,
    ⟨areaIndex (0,5,6),true,(27831/250000)⟩, ⟨areaIndex (4,7,9),true,(143341/1000000)⟩, ⟨areaIndex (3,4,6),true,(65923/250000)⟩,
    ⟨areaIndex (2,4,9),true,(34021/250000)⟩, ⟨areaIndex (4,6,7),true,(61877/500000)⟩, ⟨areaIndex (2,4,6),true,(129593/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 17,[299, 22, 289, 71, 227],⟨areaIndex (3,7,9),true,(69853/500000)⟩⟩, ⟨.polynomial 19,[287, 23, 282, 0, 227],⟨areaIndex (3,5,7),true,(118543/1000000)⟩⟩,
    ⟨.polynomial 90,[0, 71, 275, 25, 34],⟨areaIndex (5,1,7),true,(151903/1000000)⟩⟩, ⟨.polynomial 23,[24, 28, 293, 271, 246],⟨areaIndex (1,7,8),true,(22833/125000)⟩⟩,
    ⟨.polynomial 62,[47, 255, 24, 268, 34],⟨areaIndex (0,8,9),true,(9293/62500)⟩⟩, ⟨.polynomial 24,[46, 7, 43, 31, 237],⟨areaIndex (2,6,8),true,(147491/500000)⟩⟩,
    ⟨.polynomial 63,[47, 69, 44, 270, 238],⟨areaIndex (2,8,9),true,(130013/1000000)⟩⟩, ⟨.polynomial 25,[43, 70, 40, 271, 239],⟨areaIndex (3,8,9),true,(119461/1000000)⟩⟩,
    ⟨.polynomial 26,[34, 4, 33, 10, 240],⟨areaIndex (6,7,8),true,(84009/500000)⟩⟩, ⟨.polynomial 27,[277, 260, 273, 11, 39],⟨areaIndex (1,8,9),true,(167923/1000000)⟩⟩,
    ⟨.polynomial 84,[35, 0, 274, 6, 242],⟨areaIndex (7,8,9),true,(98051/1000000)⟩⟩, ⟨.polynomial 64,[59, 262, 68, 4, 67],⟨areaIndex (2,6,9),true,(221943/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(221943/1000000)⟩, ⟨areaIndex (7,8,9),true,(98051/1000000)⟩, ⟨areaIndex (1,8,9),true,(167923/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(84009/500000)⟩, ⟨areaIndex (3,8,9),true,(119461/1000000)⟩, ⟨areaIndex (2,8,9),true,(130013/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(147491/500000)⟩, ⟨areaIndex (0,8,9),true,(9293/62500)⟩, ⟨areaIndex (1,7,8),true,(22833/125000)⟩,
    ⟨areaIndex (5,1,7),true,(151903/1000000)⟩, ⟨areaIndex (3,5,7),true,(118543/1000000)⟩, ⟨areaIndex (3,7,9),true,(69853/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 28,[56, 276, 7, 289, 246],⟨areaIndex (0,4,9),true,(70533/250000)⟩⟩, ⟨.polynomial 65,[0, 264, 70, 277, 40],⟨areaIndex (0,8,9),true,(149523/1000000)⟩⟩,
    ⟨.polynomial 31,[230, 265, 278, 267, 68],⟨areaIndex (4,6,9),true,(48723/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[315, 310, 35, 246, 245, 244, 243],⟨areaIndex (0,6,9),true,(47021/250000)⟩⟩,
    ⟨.polynomial 91,[61, 2],⟨areaIndex (0,4,8),true,(264347/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[50, 249, 248, 247, 246, 245],⟨areaIndex (1,8,9),false,(219673/1000000)⟩⟩,
    ⟨.polynomial 38,[250, 8],⟨areaIndex (3,1,8),false,(606567/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[291, 29, 10, 250, 249, 248, 247],⟨areaIndex (6,7,9),true,(60923/500000)⟩⟩,
    ⟨.polynomial 67,[50, 271],⟨areaIndex (3,6,8),false,(727/1600)⟩⟩, ⟨.polynomial 85,[323, 40, 35],⟨areaIndex (0,2,4),true,(430897/1000000)⟩⟩,
    ⟨.polynomial 85,[271, 324, 41],⟨areaIndex (2,4,7),false,(423557/1000000)⟩⟩, ⟨.polynomial 39,[325, 313, 39],⟨areaIndex (0,2,8),true,(344383/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(344383/1000000)⟩, ⟨areaIndex (2,4,7),false,(423557/1000000)⟩, ⟨areaIndex (0,2,4),true,(430897/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(727/1600)⟩, ⟨areaIndex (6,7,9),true,(60923/500000)⟩, ⟨areaIndex (3,1,8),false,(606567/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(219673/1000000)⟩, ⟨areaIndex (0,4,8),true,(264347/500000)⟩, ⟨areaIndex (0,6,9),true,(47021/250000)⟩,
    ⟨areaIndex (4,6,9),true,(48723/250000)⟩, ⟨areaIndex (0,8,9),true,(149523/1000000)⟩, ⟨areaIndex (0,4,9),true,(70533/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 1,[326, 313, 39],⟨areaIndex (0,2,9),true,(328331/1000000)⟩⟩, ⟨.polynomial 68,[324, 44, 37],⟨areaIndex (0,3,4),true,(225059/500000)⟩⟩,
    ⟨.polynomial 40,[325, 44, 24],⟨areaIndex (0,3,5),true,(21427/62500)⟩⟩, ⟨.polynomial 41,[326, 317, 27],⟨areaIndex (0,3,8),true,(33971/100000)⟩⟩,
    ⟨.polynomial 92,[34, 48, 288],⟨areaIndex (0,5,8),true,(229983/500000)⟩⟩, ⟨.polynomial 43,[35, 13, 288],⟨areaIndex (0,5,9),true,(49051/125000)⟩⟩,
    ⟨.polynomial 93,[41, 312, 31],⟨areaIndex (2,4,5),true,(59891/125000)⟩⟩, ⟨.polynomial 69,[40, 24, 295],⟨areaIndex (2,4,8),true,(359097/1000000)⟩⟩,
    ⟨.polynomial 44,[314, 26, 292],⟨areaIndex (2,5,8),true,(240491/500000)⟩⟩, ⟨.polynomial 70,[315, 21, 292],⟨areaIndex (2,5,9),true,(407943/1000000)⟩⟩,
    ⟨.polynomial 71,[38, 50, 30],⟨areaIndex (2,1,8),true,(444657/1000000)⟩⟩, ⟨.polynomial 86,[43, 311, 36],⟨areaIndex (3,4,5),true,(241817/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(241817/500000)⟩, ⟨areaIndex (2,1,8),true,(444657/1000000)⟩, ⟨areaIndex (2,5,9),true,(407943/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(240491/500000)⟩, ⟨areaIndex (2,4,8),true,(359097/1000000)⟩, ⟨areaIndex (2,4,5),true,(59891/125000)⟩,
    ⟨areaIndex (0,5,9),true,(49051/125000)⟩, ⟨areaIndex (0,5,8),true,(229983/500000)⟩, ⟨areaIndex (0,3,8),true,(33971/100000)⟩,
    ⟨areaIndex (0,3,5),true,(21427/62500)⟩, ⟨areaIndex (0,3,4),true,(225059/500000)⟩, ⟨areaIndex (0,2,9),true,(328331/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 72,[313, 28, 300],⟨areaIndex (3,4,8),true,(305461/1000000)⟩⟩, ⟨.polynomial 73,[35, 310, 34],⟨areaIndex (3,5,1),true,(181723/500000)⟩⟩,
    ⟨.polynomial 87,[311, 310, 41],⟨areaIndex (3,1,6),true,(290789/1000000)⟩⟩, ⟨.polynomial 74,[312, 39, 35],⟨areaIndex (3,1,8),true,(214687/500000)⟩⟩,
    ⟨.polynomial 74,[21, 313, 36],⟨areaIndex (3,7,8),false,(330903/1000000)⟩⟩, ⟨.polynomial 74,[22, 314, 41],⟨areaIndex (1,7,8),false,(359857/1000000)⟩⟩,
    ⟨.polynomial 94,[43, 52, 303],⟨areaIndex (4,5,7),true,(21481/62500)⟩⟩, ⟨.polynomial 75,[313, 53, 46],⟨areaIndex (4,1,7),true,(321543/1000000)⟩⟩,
    ⟨.polynomial 4,[276, 314, 46],⟨areaIndex (4,6,8),false,(11817/25000)⟩⟩, ⟨.polynomial 5,[277, 309, 35],⟨areaIndex (4,1,9),false,(7382/15625)⟩⟩,
    ⟨.polynomial 45,[316, 31, 299],⟨areaIndex (4,1,9),true,(95223/250000)⟩⟩, ⟨.polynomial 46,[32, 311, 298],⟨areaIndex (4,6,8),true,(95223/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(95223/250000)⟩, ⟨areaIndex (4,1,9),true,(95223/250000)⟩, ⟨areaIndex (4,1,9),false,(7382/15625)⟩,
    ⟨areaIndex (4,6,8),false,(11817/25000)⟩, ⟨areaIndex (4,1,7),true,(321543/1000000)⟩, ⟨areaIndex (4,5,7),true,(21481/62500)⟩,
    ⟨areaIndex (1,7,8),false,(359857/1000000)⟩, ⟨areaIndex (3,7,8),false,(330903/1000000)⟩, ⟨areaIndex (3,1,8),true,(214687/500000)⟩,
    ⟨areaIndex (3,1,6),true,(290789/1000000)⟩, ⟨areaIndex (3,5,1),true,(181723/500000)⟩, ⟨areaIndex (3,4,8),true,(305461/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 47,[55, 312, 37],⟨areaIndex (4,7,8),true,(41799/125000)⟩⟩, ⟨.polynomial 88,[54, 308, 302],⟨areaIndex (5,1,9),true,(35377/125000)⟩⟩,
    ⟨.polynomial 48,[311, 310, 41],⟨areaIndex (5,7,8),true,(177009/500000)⟩⟩, ⟨.polynomial 49,[312, 310, 31],⟨areaIndex (5,7,9),true,(153923/500000)⟩⟩,
    ⟨.polynomial 95,[357, 348, 356, 26, 301],⟨areaIndex (0,3,1),true,(50217/500000)⟩⟩, ⟨.polynomial 50,[357, 36, 29, 349, 302],⟨areaIndex (0,1,8),true,(10757/50000)⟩⟩,
    ⟨.polynomial 6,[357, 37, 30, 349, 303],⟨areaIndex (0,6,8),true,(265917/1000000)⟩⟩, ⟨.polynomial 51,[29, 345, 354, 38, 300],⟨areaIndex (0,4,7),true,(41269/250000)⟩⟩,
    ⟨.polynomial 96,[29, 346, 355, 27, 301],⟨areaIndex (0,5,7),true,(135391/1000000)⟩⟩, ⟨.polynomial 7,[362, 341, 361, 70, 306],⟨areaIndex (2,3,1),true,(117619/1000000)⟩⟩,
    ⟨.polynomial 53,[360, 25, 34, 339, 306],⟨areaIndex (2,7,8),true,(165053/1000000)⟩⟩, ⟨.polynomial 76,[361, 25, 34, 340, 307],⟨areaIndex (2,7,9),true,(147237/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(147237/1000000)⟩, ⟨areaIndex (2,7,8),true,(165053/1000000)⟩, ⟨areaIndex (2,3,1),true,(117619/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(135391/1000000)⟩, ⟨areaIndex (0,4,7),true,(41269/250000)⟩, ⟨areaIndex (0,6,8),true,(265917/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(10757/50000)⟩, ⟨areaIndex (0,3,1),true,(50217/500000)⟩, ⟨areaIndex (5,7,9),true,(153923/500000)⟩,
    ⟨areaIndex (5,7,8),true,(177009/500000)⟩, ⟨areaIndex (5,1,9),true,(35377/125000)⟩, ⟨areaIndex (4,7,8),true,(41799/125000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 77,[29, 64, 344, 341, 301],⟨areaIndex (2,4,7),true,(46341/250000)⟩⟩, ⟨.polynomial 9,[3, 24, 346, 340, 42],⟨areaIndex (2,3,4),true,(165637/1000000)⟩⟩,
    ⟨.polynomial 54,[26, 335, 341, 60, 299],⟨areaIndex (3,4,7),true,(206569/1000000)⟩⟩, ⟨.polynomial 89,[41, 15, 358, 31, 306],⟨areaIndex (2,4,6),true,(68067/250000)⟩⟩,
    ⟨.polynomial 97,[38, 16, 359, 27, 307],⟨areaIndex (3,4,6),true,(68871/250000)⟩⟩, ⟨.polynomial 55,[360, 16, 9, 17, 308],⟨areaIndex (4,6,7),true,(2024/15625)⟩⟩,
    ⟨.polynomial 78,[4, 330, 34, 343, 304],⟨areaIndex (2,4,9),true,(143109/1000000)⟩⟩, ⟨.polynomial 59,[4, 331, 344, 18, 305],⟨areaIndex (4,7,9),true,(73767/500000)⟩⟩,
    ⟨.polynomial 60,[41, 327, 38, 344, 254],⟨areaIndex (0,5,6),true,(56867/500000)⟩⟩, ⟨.polynomial 80,[31, 328, 345, 19, 255],⟨areaIndex (5,1,6),true,(100001/1000000)⟩⟩,
    ⟨.polynomial 98,[17, 340, 366, 31, 309],⟨areaIndex (0,1,6),true,(5857/62500)⟩⟩, ⟨.polynomial 61,[13, 27, 355, 344, 310],⟨areaIndex (2,1,7),true,(106029/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(106029/1000000)⟩, ⟨areaIndex (0,1,6),true,(5857/62500)⟩, ⟨areaIndex (5,1,6),true,(100001/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(56867/500000)⟩, ⟨areaIndex (4,7,9),true,(73767/500000)⟩, ⟨areaIndex (2,4,9),true,(143109/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(2024/15625)⟩, ⟨areaIndex (3,4,6),true,(68871/250000)⟩, ⟨areaIndex (2,4,6),true,(68067/250000)⟩,
    ⟨areaIndex (3,4,7),true,(206569/1000000)⟩, ⟨areaIndex (2,3,4),true,(165637/1000000)⟩, ⟨areaIndex (2,4,7),true,(46341/250000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 81,[33, 68, 345, 74, 53],⟨areaIndex (1,6,7),true,(354/3125)⟩⟩, ⟨.polynomial 13,[343, 63, 341, 326, 27],⟨areaIndex (1,6,8),true,(169667/1000000)⟩⟩,
    ⟨.polynomial 83,[9, 334, 350, 26, 53],⟨areaIndex (4,5,6),true,(16793/125000)⟩⟩, ⟨.polynomial 16,[374, 24, 365, 73, 302],⟨areaIndex (3,7,8),true,(9843/62500)⟩⟩,
    ⟨.polynomial 17,[375, 24, 365, 74, 303],⟨areaIndex (3,7,9),true,(142101/1000000)⟩⟩, ⟨.polynomial 99,[368, 28, 367, 33, 35],⟨areaIndex (0,4,7),true,(169517/1000000)⟩⟩,
    ⟨.polynomial 100,[364, 35, 359, 15, 55],⟨areaIndex (3,5,7),true,(120821/1000000)⟩⟩, ⟨.polynomial 90,[0, 75, 352, 28, 38],⟨areaIndex (5,1,7),true,(166191/1000000)⟩⟩,
    ⟨.polynomial 22,[323, 61, 26, 43, 348],⟨areaIndex (0,3,8),false,(33711/62500)⟩⟩, ⟨.polynomial 23,[27, 32, 371, 349, 324],⟨areaIndex (1,7,8),true,(188131/1000000)⟩⟩,
    ⟨.polynomial 62,[65, 333, 27, 346, 37],⟨areaIndex (0,8,9),true,(7817/50000)⟩⟩, ⟨.polynomial 24,[51, 9, 48, 35, 315],⟨areaIndex (2,6,8),true,(15701/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(15701/50000)⟩, ⟨areaIndex (0,8,9),true,(7817/50000)⟩, ⟨areaIndex (1,7,8),true,(188131/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(33711/62500)⟩, ⟨areaIndex (5,1,7),true,(166191/1000000)⟩, ⟨areaIndex (3,5,7),true,(120821/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(169517/1000000)⟩, ⟨areaIndex (3,7,9),true,(142101/1000000)⟩, ⟨areaIndex (3,7,8),true,(9843/62500)⟩,
    ⟨areaIndex (4,5,6),true,(16793/125000)⟩, ⟨areaIndex (1,6,8),true,(169667/1000000)⟩, ⟨areaIndex (1,6,7),true,(354/3125)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 63,[52, 74, 49, 348, 316],⟨areaIndex (2,8,9),true,(138611/1000000)⟩⟩, ⟨.polynomial 101,[48, 11, 45, 37, 317],⟨areaIndex (3,6,8),true,(293673/1000000)⟩⟩,
    ⟨.polynomial 25,[49, 76, 46, 350, 318],⟨areaIndex (3,8,9),true,(15549/125000)⟩⟩, ⟨.polynomial 26,[39, 5, 38, 13, 319],⟨areaIndex (6,7,8),true,(5471/31250)⟩⟩,
    ⟨.polynomial 27,[356, 339, 352, 14, 43],⟨areaIndex (1,8,9),true,(84963/500000)⟩⟩, ⟨.polynomial 84,[40, 0, 353, 7, 321],⟨areaIndex (7,8,9),true,(101337/1000000)⟩⟩,
    ⟨.polynomial 31,[43, 341, 354, 343, 72],⟨areaIndex (4,6,9),true,(321/1600)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[391, 386, 36, 322, 321, 320, 319],⟨areaIndex (0,6,9),true,(95443/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,8, true⟩,[64, 335, 323, 322, 321, 320],⟨areaIndex (0,8,9),false,(237109/1000000)⟩⟩, ⟨.polynomial 91,[65, 10],⟨areaIndex (0,4,8),true,(273887/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[54, 326, 325, 324, 323, 322],⟨areaIndex (1,8,9),false,(216249/1000000)⟩⟩, ⟨.polynomial 38,[327, 6],⟨areaIndex (3,1,8),false,(599223/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,1,8),false,(599223/1000000)⟩, ⟨areaIndex (1,8,9),false,(216249/1000000)⟩, ⟨areaIndex (0,4,8),true,(273887/500000)⟩,
    ⟨areaIndex (0,8,9),false,(237109/1000000)⟩, ⟨areaIndex (0,6,9),true,(95443/500000)⟩, ⟨areaIndex (4,6,9),true,(321/1600)⟩,
    ⟨areaIndex (7,8,9),true,(101337/1000000)⟩, ⟨areaIndex (1,8,9),true,(84963/500000)⟩, ⟨areaIndex (6,7,8),true,(5471/31250)⟩,
    ⟨areaIndex (3,8,9),true,(15549/125000)⟩, ⟨areaIndex (3,6,8),true,(293673/1000000)⟩, ⟨areaIndex (2,8,9),true,(138611/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[368, 30, 8, 327, 326, 325, 324],⟨areaIndex (6,7,9),true,(125347/1000000)⟩⟩, ⟨.polynomial 67,[52, 348],⟨areaIndex (3,6,8),false,(1117/2500)⟩⟩,
    ⟨.polynomial 85,[400, 20, 37],⟨areaIndex (0,2,4),true,(447881/1000000)⟩⟩, ⟨.polynomial 85,[348, 401, 21],⟨areaIndex (2,4,7),false,(412629/1000000)⟩⟩,
    ⟨.polynomial 39,[402, 390, 41],⟨areaIndex (0,2,8),true,(351053/1000000)⟩⟩, ⟨.polynomial 1,[403, 390, 41],⟨areaIndex (0,2,9),true,(333237/1000000)⟩⟩,
    ⟨.polynomial 68,[401, 24, 39],⟨areaIndex (0,3,4),true,(234543/500000)⟩⟩, ⟨.polynomial 40,[402, 46, 24],⟨areaIndex (0,3,5),true,(87303/250000)⟩⟩,
    ⟨.polynomial 41,[403, 394, 28],⟨areaIndex (0,3,8),true,(5367/15625)⟩⟩, ⟨.polynomial 2,[404, 394, 28],⟨areaIndex (0,3,9),true,(328101/1000000)⟩⟩,
    ⟨.polynomial 102,[401, 35, 376],⟨areaIndex (0,4,1),true,(8741/31250)⟩⟩, ⟨.polynomial 92,[38, 52, 367],⟨areaIndex (0,5,8),true,(472651/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(472651/1000000)⟩, ⟨areaIndex (0,4,1),true,(8741/31250)⟩, ⟨areaIndex (0,3,9),true,(328101/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(5367/15625)⟩, ⟨areaIndex (0,3,5),true,(87303/250000)⟩, ⟨areaIndex (0,3,4),true,(234543/500000)⟩,
    ⟨areaIndex (0,2,9),true,(333237/1000000)⟩, ⟨areaIndex (0,2,8),true,(351053/1000000)⟩, ⟨areaIndex (2,4,7),false,(412629/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(447881/1000000)⟩, ⟨areaIndex (3,6,8),false,(1117/2500)⟩, ⟨areaIndex (6,7,9),true,(125347/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 93,[44, 390, 33],⟨areaIndex (2,4,5),true,(124903/250000)⟩⟩, ⟨.polynomial 69,[42, 24, 373],⟨areaIndex (2,4,8),true,(1171/3125)⟩⟩,
    ⟨.polynomial 44,[392, 26, 370],⟨areaIndex (2,5,8),true,(25001/50000)⟩⟩, ⟨.polynomial 103,[39, 391, 38],⟨areaIndex (2,1,6),true,(312309/1000000)⟩⟩,
    ⟨.polynomial 71,[40, 53, 30],⟨areaIndex (2,1,8),true,(459213/1000000)⟩⟩, ⟨.polynomial 86,[48, 389, 38],⟨areaIndex (3,4,5),true,(125707/250000)⟩⟩,
    ⟨.polynomial 72,[391, 27, 378],⟨areaIndex (3,4,8),true,(38799/125000)⟩⟩, ⟨.polynomial 73,[36, 388, 35],⟨areaIndex (3,5,1),true,(95003/250000)⟩⟩,
    ⟨.polynomial 104,[392, 30, 376],⟨areaIndex (3,5,8),true,(479673/1000000)⟩⟩, ⟨.polynomial 87,[390, 389, 44],⟨areaIndex (3,1,6),true,(3741/12500)⟩⟩,
    ⟨.polynomial 74,[391, 42, 36],⟨areaIndex (3,1,8),true,(438619/1000000)⟩⟩, ⟨.polynomial 74,[23, 392, 37],⟨areaIndex (3,7,8),false,(79523/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(79523/250000)⟩, ⟨areaIndex (3,1,8),true,(438619/1000000)⟩, ⟨areaIndex (3,1,6),true,(3741/12500)⟩,
    ⟨areaIndex (3,5,8),true,(479673/1000000)⟩, ⟨areaIndex (3,5,1),true,(95003/250000)⟩, ⟨areaIndex (3,4,8),true,(38799/125000)⟩,
    ⟨areaIndex (3,4,5),true,(125707/250000)⟩, ⟨areaIndex (2,1,8),true,(459213/1000000)⟩, ⟨areaIndex (2,1,6),true,(312309/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(25001/50000)⟩, ⟨areaIndex (2,4,8),true,(1171/3125)⟩, ⟨areaIndex (2,4,5),true,(124903/250000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 74,[24, 393, 44],⟨areaIndex (1,7,8),false,(69747/200000)⟩⟩, ⟨.polynomial 94,[46, 55, 382],⟨areaIndex (4,5,7),true,(4461/12500)⟩⟩,
    ⟨.polynomial 75,[392, 56, 49],⟨areaIndex (4,1,7),true,(41977/125000)⟩⟩, ⟨.polynomial 4,[355, 393, 49],⟨areaIndex (4,6,8),false,(29419/62500)⟩⟩,
    ⟨.polynomial 5,[356, 388, 35],⟨areaIndex (4,1,9),false,(94089/200000)⟩⟩, ⟨.polynomial 45,[395, 34, 378],⟨areaIndex (4,1,9),true,(3093/8000)⟩⟩,
    ⟨.polynomial 46,[35, 390, 377],⟨areaIndex (4,6,8),true,(3093/8000)⟩⟩, ⟨.polynomial 47,[59, 391, 37],⟨areaIndex (4,7,8),true,(341871/1000000)⟩⟩,
    ⟨.polynomial 88,[58, 387, 381],⟨areaIndex (5,1,9),true,(286001/1000000)⟩⟩, ⟨.polynomial 48,[390, 389, 41],⟨areaIndex (5,7,8),true,(22567/62500)⟩⟩,
    ⟨.polynomial 49,[391, 389, 33],⟨areaIndex (5,7,9),true,(311347/1000000)⟩⟩, ⟨.polynomial 50,[435, 37, 30, 24, 380],⟨areaIndex (0,1,8),true,(44179/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(44179/200000)⟩, ⟨areaIndex (5,7,9),true,(311347/1000000)⟩, ⟨areaIndex (5,7,8),true,(22567/62500)⟩,
    ⟨areaIndex (5,1,9),true,(286001/1000000)⟩, ⟨areaIndex (4,7,8),true,(341871/1000000)⟩, ⟨areaIndex (4,6,8),true,(3093/8000)⟩,
    ⟨areaIndex (4,1,9),true,(3093/8000)⟩, ⟨areaIndex (4,1,9),false,(94089/200000)⟩, ⟨areaIndex (4,6,8),false,(29419/62500)⟩,
    ⟨areaIndex (4,1,7),true,(41977/125000)⟩, ⟨areaIndex (4,5,7),true,(4461/12500)⟩, ⟨areaIndex (1,7,8),false,(69747/200000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 6,[435, 38, 31, 427, 381],⟨areaIndex (0,6,8),true,(274721/1000000)⟩⟩, ⟨.polynomial 51,[30, 423, 432, 39, 52],⟨areaIndex (0,4,7),true,(5479/31250)⟩⟩,
    ⟨.polynomial 96,[30, 424, 433, 26, 53],⟨areaIndex (0,5,7),true,(70853/500000)⟩⟩, ⟨.polynomial 105,[435, 425, 434, 2, 54],⟨areaIndex (0,6,7),true,(95473/1000000)⟩⟩,
    ⟨.polynomial 7,[441, 420, 440, 74, 385],⟨areaIndex (2,3,1),true,(118413/1000000)⟩⟩, ⟨.polynomial 53,[439, 26, 36, 418, 385],⟨areaIndex (2,7,8),true,(85097/500000)⟩⟩,
    ⟨.polynomial 77,[29, 66, 422, 419, 379],⟨areaIndex (2,4,7),true,(190771/1000000)⟩⟩, ⟨.polynomial 9,[2, 24, 424, 418, 43],⟨areaIndex (2,3,4),true,(84523/500000)⟩⟩,
    ⟨.polynomial 106,[426, 23, 425, 61, 20],⟨areaIndex (2,3,5),true,(35113/200000)⟩⟩, ⟨.polynomial 54,[27, 414, 420, 62, 378],⟨areaIndex (3,4,7),true,(212033/1000000)⟩⟩,
    ⟨.polynomial 89,[43, 15, 437, 32, 385],⟨areaIndex (2,4,6),true,(286727/1000000)⟩⟩, ⟨.polynomial 97,[40, 16, 438, 28, 386],⟨areaIndex (3,4,6),true,(289781/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(289781/1000000)⟩, ⟨areaIndex (2,4,6),true,(286727/1000000)⟩, ⟨areaIndex (3,4,7),true,(212033/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(35113/200000)⟩, ⟨areaIndex (2,3,4),true,(84523/500000)⟩, ⟨areaIndex (2,4,7),true,(190771/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(85097/500000)⟩, ⟨areaIndex (2,3,1),true,(118413/1000000)⟩, ⟨areaIndex (0,6,7),true,(95473/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(70853/500000)⟩, ⟨areaIndex (0,4,7),true,(5479/31250)⟩, ⟨areaIndex (0,6,8),true,(274721/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 55,[439, 16, 10, 17, 387],⟨areaIndex (4,6,7),true,(137263/1000000)⟩⟩, ⟨.polynomial 78,[5, 409, 35, 422, 383],⟨areaIndex (2,4,9),true,(148299/1000000)⟩⟩,
    ⟨.polynomial 59,[4, 410, 423, 18, 384],⟨areaIndex (4,7,9),true,(18883/125000)⟩⟩, ⟨.polynomial 107,[43, 428, 12, 6, 395],⟨areaIndex (3,5,7),true,(12333/100000)⟩⟩,
    ⟨.polynomial 80,[32, 407, 424, 19, 334],⟨areaIndex (5,1,6),true,(4121/40000)⟩⟩, ⟨.polynomial 108,[453, 419, 42, 37, 391],⟨areaIndex (0,1,6),true,(4847/50000)⟩⟩,
    ⟨.polynomial 109,[13, 68, 37, 423, 54],⟨areaIndex (2,1,7),true,(108447/1000000)⟩⟩, ⟨.polynomial 81,[33, 69, 424, 77, 55],⟨areaIndex (1,6,7),true,(120293/1000000)⟩⟩,
    ⟨.polynomial 13,[422, 63, 420, 405, 27],⟨areaIndex (1,6,8),true,(34157/200000)⟩⟩, ⟨.polynomial 82,[30, 64, 27, 71, 385],⟨areaIndex (1,7,9),true,(17699/100000)⟩⟩,
    ⟨.polynomial 83,[10, 414, 430, 27, 56],⟨areaIndex (4,5,6),true,(140791/1000000)⟩⟩, ⟨.polynomial 16,[454, 25, 445, 7, 382],⟨areaIndex (3,7,8),true,(80717/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(80717/500000)⟩, ⟨areaIndex (4,5,6),true,(140791/1000000)⟩, ⟨areaIndex (1,7,9),true,(17699/100000)⟩,
    ⟨areaIndex (1,6,8),true,(34157/200000)⟩, ⟨areaIndex (1,6,7),true,(120293/1000000)⟩, ⟨areaIndex (2,1,7),true,(108447/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(4847/50000)⟩, ⟨areaIndex (5,1,6),true,(4121/40000)⟩, ⟨areaIndex (3,5,7),true,(12333/100000)⟩,
    ⟨areaIndex (4,7,9),true,(18883/125000)⟩, ⟨areaIndex (2,4,9),true,(148299/1000000)⟩, ⟨areaIndex (4,6,7),true,(137263/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 17,[455, 25, 445, 8, 383],⟨areaIndex (3,7,9),true,(144863/1000000)⟩⟩, ⟨.polynomial 99,[448, 29, 447, 34, 36],⟨areaIndex (0,4,7),true,(45181/250000)⟩⟩,
    ⟨.polynomial 100,[444, 36, 439, 16, 58],⟨areaIndex (3,5,7),true,(128223/1000000)⟩⟩, ⟨.polynomial 90,[0, 77, 432, 29, 39],⟨areaIndex (5,1,7),true,(181401/1000000)⟩⟩,
    ⟨.polynomial 22,[403, 64, 28, 45, 428],⟨areaIndex (0,3,8),false,(527597/1000000)⟩⟩, ⟨.polynomial 23,[29, 33, 451, 429, 404],⟨areaIndex (1,7,8),true,(193061/1000000)⟩⟩,
    ⟨.polynomial 62,[68, 413, 29, 426, 38],⟨areaIndex (0,8,9),true,(32501/200000)⟩⟩, ⟨.polynomial 24,[53, 10, 50, 36, 395],⟨areaIndex (2,6,8),true,(65871/200000)⟩⟩,
    ⟨.polynomial 63,[54, 75, 51, 428, 396],⟨areaIndex (2,8,9),true,(72529/500000)⟩⟩, ⟨.polynomial 101,[50, 12, 46, 38, 397],⟨areaIndex (3,6,8),true,(151759/500000)⟩⟩,
    ⟨.polynomial 25,[51, 77, 47, 430, 398],⟨areaIndex (3,8,9),true,(127541/1000000)⟩⟩, ⟨.polynomial 26,[40, 5, 39, 14, 399],⟨areaIndex (6,7,8),true,(181393/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(181393/1000000)⟩, ⟨areaIndex (3,8,9),true,(127541/1000000)⟩, ⟨areaIndex (3,6,8),true,(151759/500000)⟩,
    ⟨areaIndex (2,8,9),true,(72529/500000)⟩, ⟨areaIndex (2,6,8),true,(65871/200000)⟩, ⟨areaIndex (0,8,9),true,(32501/200000)⟩,
    ⟨areaIndex (1,7,8),true,(193061/1000000)⟩, ⟨areaIndex (0,3,8),false,(527597/1000000)⟩, ⟨areaIndex (5,1,7),true,(181401/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(128223/1000000)⟩, ⟨areaIndex (0,4,7),true,(45181/250000)⟩, ⟨areaIndex (3,7,9),true,(144863/1000000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 27,[436, 419, 432, 15, 44],⟨areaIndex (1,8,9),true,(170861/1000000)⟩⟩, ⟨.polynomial 84,[41, 0, 433, 7, 401],⟨areaIndex (7,8,9),true,(104131/1000000)⟩⟩,
    ⟨.polynomial 64,[68, 421, 78, 5, 77],⟨areaIndex (2,6,9),true,(247483/1000000)⟩⟩, ⟨.polynomial 110,[65, 422, 79, 4, 78],⟨areaIndex (3,6,9),true,(115683/500000)⟩⟩,
    ⟨.polynomial 31,[46, 423, 436, 425, 77],⟨areaIndex (4,6,9),true,(206267/1000000)⟩⟩, ⟨.polynomial 91,[68, 10],⟨areaIndex (0,4,8),true,(563603/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[55, 406, 405, 404, 403, 402],⟨areaIndex (1,8,9),false,(213727/1000000)⟩⟩, ⟨.polynomial 38,[407, 6],⟨areaIndex (3,1,8),false,(119159/200000)⟩⟩,
    ⟨.polynomial 67,[52, 427],⟨areaIndex (3,6,8),false,(443507/1000000)⟩⟩, ⟨.polynomial 85,[479, 19, 38],⟨areaIndex (0,2,4),true,(92899/200000)⟩⟩,
    ⟨.polynomial 85,[427, 480, 20],⟨areaIndex (2,4,7),false,(200711/500000)⟩⟩, ⟨.polynomial 111,[481, 43, 459],⟨areaIndex (0,2,6),true,(281473/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(281473/1000000)⟩, ⟨areaIndex (2,4,7),false,(200711/500000)⟩, ⟨areaIndex (0,2,4),true,(92899/200000)⟩,
    ⟨areaIndex (3,6,8),false,(443507/1000000)⟩, ⟨areaIndex (3,1,8),false,(119159/200000)⟩, ⟨areaIndex (1,8,9),false,(213727/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(563603/1000000)⟩, ⟨areaIndex (4,6,9),true,(206267/1000000)⟩, ⟨areaIndex (3,6,9),true,(115683/500000)⟩,
    ⟨areaIndex (2,6,9),true,(247483/1000000)⟩, ⟨areaIndex (7,8,9),true,(104131/1000000)⟩, ⟨areaIndex (1,8,9),true,(170861/1000000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 39,[482, 470, 42],⟨areaIndex (0,2,8),true,(178097/500000)⟩⟩, ⟨.polynomial 68,[480, 23, 39],⟨areaIndex (0,3,4),true,(485757/1000000)⟩⟩,
    ⟨.polynomial 112,[481, 46, 454],⟨areaIndex (0,3,6),true,(281473/1000000)⟩⟩, ⟨.polynomial 41,[482, 473, 27],⟨areaIndex (0,3,8),true,(173717/500000)⟩⟩,
    ⟨.polynomial 102,[479, 34, 454],⟨areaIndex (0,4,1),true,(14147/50000)⟩⟩, ⟨.polynomial 93,[42, 467, 30],⟨areaIndex (2,4,5),true,(260259/500000)⟩⟩,
    ⟨.polynomial 69,[40, 21, 450],⟨areaIndex (2,4,8),true,(386357/1000000)⟩⟩, ⟨.polynomial 44,[469, 23, 447],⟨areaIndex (2,5,8),true,(103071/200000)⟩⟩,
    ⟨.polynomial 70,[470, 17, 447],⟨areaIndex (2,5,9),true,(433483/1000000)⟩⟩, ⟨.polynomial 103,[38, 469, 37],⟨areaIndex (2,1,6),true,(16087/50000)⟩⟩,
    ⟨.polynomial 71,[39, 52, 28],⟨areaIndex (2,1,8),true,(235851/500000)⟩⟩, ⟨.polynomial 86,[47, 467, 36],⟨areaIndex (3,4,5),true,(130893/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(130893/250000)⟩, ⟨areaIndex (2,1,8),true,(235851/500000)⟩, ⟨areaIndex (2,1,6),true,(16087/50000)⟩,
    ⟨areaIndex (2,5,9),true,(433483/1000000)⟩, ⟨areaIndex (2,5,8),true,(103071/200000)⟩, ⟨areaIndex (2,4,8),true,(386357/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(260259/500000)⟩, ⟨areaIndex (0,4,1),true,(14147/50000)⟩, ⟨areaIndex (0,3,8),true,(173717/500000)⟩,
    ⟨areaIndex (0,3,6),true,(281473/1000000)⟩, ⟨areaIndex (0,3,4),true,(485757/1000000)⟩, ⟨areaIndex (0,2,8),true,(178097/500000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 72,[469, 25, 456],⟨areaIndex (3,4,8),true,(313541/1000000)⟩⟩, ⟨.polynomial 73,[34, 466, 33],⟨areaIndex (3,5,1),true,(6291/15625)⟩⟩,
    ⟨.polynomial 104,[470, 28, 454],⟨areaIndex (3,5,8),true,(244759/500000)⟩⟩, ⟨.polynomial 113,[471, 23, 454],⟨areaIndex (3,5,9),true,(208683/500000)⟩⟩,
    ⟨.polynomial 87,[469, 468, 44],⟨areaIndex (3,1,6),true,(306293/1000000)⟩⟩, ⟨.polynomial 74,[470, 41, 35],⟨areaIndex (3,1,8),true,(89499/200000)⟩⟩,
    ⟨.polynomial 74,[22, 471, 36],⟨areaIndex (3,7,8),false,(154867/500000)⟩⟩, ⟨.polynomial 74,[23, 472, 43],⟨areaIndex (1,7,8),false,(341361/1000000)⟩⟩,
    ⟨.polynomial 114,[473, 43, 46],⟨areaIndex (3,1,9),true,(414853/1000000)⟩⟩, ⟨.polynomial 94,[46, 56, 462],⟨areaIndex (4,5,7),true,(185527/500000)⟩⟩,
    ⟨.polynomial 75,[472, 57, 50],⟨areaIndex (4,1,7),true,(87639/250000)⟩⟩, ⟨.polynomial 4,[435, 473, 50],⟨areaIndex (4,6,8),false,(234793/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(234793/500000)⟩, ⟨areaIndex (4,1,7),true,(87639/250000)⟩, ⟨areaIndex (4,5,7),true,(185527/500000)⟩,
    ⟨areaIndex (3,1,9),true,(414853/1000000)⟩, ⟨areaIndex (1,7,8),false,(341361/1000000)⟩, ⟨areaIndex (3,7,8),false,(154867/500000)⟩,
    ⟨areaIndex (3,1,8),true,(89499/200000)⟩, ⟨areaIndex (3,1,6),true,(306293/1000000)⟩, ⟨areaIndex (3,5,9),true,(208683/500000)⟩,
    ⟨areaIndex (3,5,8),true,(244759/500000)⟩, ⟨areaIndex (3,5,1),true,(6291/15625)⟩, ⟨areaIndex (3,4,8),true,(313541/1000000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 5,[436, 468, 35],⟨areaIndex (4,1,9),false,(46951/100000)⟩⟩, ⟨.polynomial 45,[475, 32, 458],⟨areaIndex (4,1,9),true,(392267/1000000)⟩⟩,
    ⟨.polynomial 46,[33, 470, 457],⟨areaIndex (4,6,8),true,(392267/1000000)⟩⟩, ⟨.polynomial 47,[60, 471, 37],⟨areaIndex (4,7,8),true,(69639/200000)⟩⟩,
    ⟨.polynomial 115,[59, 468, 55],⟨areaIndex (5,1,8),true,(36681/100000)⟩⟩, ⟨.polynomial 88,[60, 468, 462],⟨areaIndex (5,1,9),true,(11561/40000)⟩⟩,
    ⟨.polynomial 48,[471, 470, 42],⟨areaIndex (5,7,8),true,(367393/1000000)⟩⟩, ⟨.polynomial 50,[515, 37, 30, 26, 460],⟨areaIndex (0,1,8),true,(56727/250000)⟩⟩,
    ⟨.polynomial 6,[32, 38, 31, 507, 461],⟨areaIndex (0,6,8),true,(56807/200000)⟩⟩, ⟨.polynomial 51,[31, 503, 512, 39, 52],⟨areaIndex (0,4,7),true,(184971/1000000)⟩⟩,
    ⟨.polynomial 105,[31, 504, 513, 1, 53],⟨areaIndex (0,6,7),true,(49841/500000)⟩⟩, ⟨.polynomial 7,[520, 499, 519, 75, 464],⟨areaIndex (2,3,1),true,(59441/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(59441/500000)⟩, ⟨areaIndex (0,6,7),true,(49841/500000)⟩, ⟨areaIndex (0,4,7),true,(184971/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(56807/200000)⟩, ⟨areaIndex (0,1,8),true,(56727/250000)⟩, ⟨areaIndex (5,7,8),true,(367393/1000000)⟩,
    ⟨areaIndex (5,1,9),true,(11561/40000)⟩, ⟨areaIndex (5,1,8),true,(36681/100000)⟩, ⟨areaIndex (4,7,8),true,(69639/200000)⟩,
    ⟨areaIndex (4,6,8),true,(392267/1000000)⟩, ⟨areaIndex (4,1,9),true,(392267/1000000)⟩, ⟨areaIndex (4,1,9),false,(46951/100000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 116,[38, 497, 518, 30, 464],⟨areaIndex (2,4,7),true,(196979/1000000)⟩⟩, ⟨.polynomial 53,[519, 29, 36, 498, 465],⟨areaIndex (2,7,8),true,(174289/1000000)⟩⟩,
    ⟨.polynomial 9,[2, 25, 503, 497, 42],⟨areaIndex (2,3,4),true,(170891/1000000)⟩⟩, ⟨.polynomial 106,[505, 24, 504, 60, 20],⟨areaIndex (2,3,5),true,(185481/1000000)⟩⟩,
    ⟨.polynomial 54,[28, 493, 499, 61, 457],⟨areaIndex (3,4,7),true,(13969/62500)⟩⟩, ⟨.polynomial 117,[62, 23, 26, 494, 458],⟨areaIndex (3,7,8),true,(41763/250000)⟩⟩,
    ⟨.polynomial 118,[63, 21, 26, 495, 459],⟨areaIndex (3,7,9),true,(37341/250000)⟩⟩, ⟨.polynomial 89,[45, 16, 518, 36, 466],⟨areaIndex (2,4,6),true,(60137/200000)⟩⟩,
    ⟨.polynomial 97,[42, 17, 519, 31, 467],⟨areaIndex (3,4,6),true,(302847/1000000)⟩⟩, ⟨.polynomial 55,[520, 17, 11, 18, 468],⟨areaIndex (4,6,7),true,(36163/250000)⟩⟩,
    ⟨.polynomial 78,[7, 490, 39, 503, 464],⟨areaIndex (2,4,9),true,(18997/125000)⟩⟩, ⟨.polynomial 59,[6, 491, 504, 19, 465],⟨areaIndex (4,7,9),true,(155917/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(155917/1000000)⟩, ⟨areaIndex (2,4,9),true,(18997/125000)⟩, ⟨areaIndex (4,6,7),true,(36163/250000)⟩,
    ⟨areaIndex (3,4,6),true,(302847/1000000)⟩, ⟨areaIndex (2,4,6),true,(60137/200000)⟩, ⟨areaIndex (3,7,9),true,(37341/250000)⟩,
    ⟨areaIndex (3,7,8),true,(41763/250000)⟩, ⟨areaIndex (3,4,7),true,(13969/62500)⟩, ⟨areaIndex (2,3,5),true,(185481/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(170891/1000000)⟩, ⟨areaIndex (2,7,8),true,(174289/1000000)⟩, ⟨areaIndex (2,4,7),true,(196979/1000000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 119,[8, 487, 39, 504, 414],⟨areaIndex (2,5,6),true,(95747/1000000)⟩⟩, ⟨.polynomial 80,[35, 488, 505, 19, 415],⟨areaIndex (5,1,6),true,(106991/1000000)⟩⟩,
    ⟨.polynomial 108,[534, 500, 45, 40, 472],⟨areaIndex (0,1,6),true,(25163/250000)⟩⟩, ⟨.polynomial 109,[15, 69, 40, 504, 55],⟨areaIndex (2,1,7),true,(14019/125000)⟩⟩,
    ⟨.polynomial 120,[38, 70, 505, 23, 56],⟨areaIndex (5,1,7),true,(93861/500000)⟩⟩, ⟨.polynomial 81,[36, 71, 506, 80, 57],⟨areaIndex (1,6,7),true,(125909/1000000)⟩⟩,
    ⟨.polynomial 13,[504, 65, 502, 487, 29],⟨areaIndex (1,6,8),true,(17131/100000)⟩⟩, ⟨.polynomial 82,[32, 66, 29, 73, 467],⟨areaIndex (1,7,9),true,(184937/1000000)⟩⟩,
    ⟨.polynomial 121,[53, 496, 23, 512, 59],⟨areaIndex (0,5,6),true,(59291/500000)⟩⟩, ⟨.polynomial 83,[12, 497, 513, 30, 60],⟨areaIndex (4,5,6),true,(911/6250)⟩⟩,
    ⟨.polynomial 99,[529, 30, 528, 35, 38],⟨areaIndex (0,4,7),true,(95183/500000)⟩⟩, ⟨.polynomial 122,[530, 28, 529, 6, 39],⟨areaIndex (0,5,7),true,(75617/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75617/500000)⟩, ⟨areaIndex (0,4,7),true,(95183/500000)⟩, ⟨areaIndex (4,5,6),true,(911/6250)⟩,
    ⟨areaIndex (0,5,6),true,(59291/500000)⟩, ⟨areaIndex (1,7,9),true,(184937/1000000)⟩, ⟨areaIndex (1,6,8),true,(17131/100000)⟩,
    ⟨areaIndex (1,6,7),true,(125909/1000000)⟩, ⟨areaIndex (5,1,7),true,(93861/500000)⟩, ⟨areaIndex (2,1,7),true,(14019/125000)⟩,
    ⟨areaIndex (0,1,6),true,(25163/250000)⟩, ⟨areaIndex (5,1,6),true,(106991/1000000)⟩, ⟨areaIndex (2,5,6),true,(95747/1000000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 100,[526, 38, 521, 19, 61],⟨areaIndex (3,5,7),true,(27549/200000)⟩⟩, ⟨.polynomial 90,[0, 79, 514, 30, 42],⟨areaIndex (5,1,7),true,(19617/100000)⟩⟩,
    ⟨.polynomial 123,[61, 35, 29, 55, 485],⟨areaIndex (2,6,8),true,(42983/125000)⟩⟩, ⟨.polynomial 22,[486, 67, 31, 50, 511],⟨areaIndex (0,3,8),false,(260147/500000)⟩⟩,
    ⟨.polynomial 23,[32, 36, 534, 512, 487],⟨areaIndex (1,7,8),true,(197873/1000000)⟩⟩, ⟨.polynomial 62,[71, 496, 32, 509, 41],⟨areaIndex (0,8,9),true,(167871/1000000)⟩⟩,
    ⟨.polynomial 63,[59, 77, 55, 510, 478],⟨areaIndex (2,8,9),true,(14983/100000)⟩⟩, ⟨.polynomial 101,[54, 12, 49, 40, 479],⟨areaIndex (3,6,8),true,(156299/500000)⟩⟩,
    ⟨.polynomial 25,[55, 79, 50, 512, 480],⟨areaIndex (3,8,9),true,(32449/250000)⟩⟩, ⟨.polynomial 26,[42, 4, 41, 14, 481],⟨areaIndex (6,7,8),true,(93587/500000)⟩⟩,
    ⟨.polynomial 27,[518, 501, 514, 15, 46],⟨areaIndex (1,8,9),true,(171371/1000000)⟩⟩, ⟨.polynomial 84,[43, 0, 515, 6, 483],⟨areaIndex (7,8,9),true,(106457/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(106457/1000000)⟩, ⟨areaIndex (1,8,9),true,(171371/1000000)⟩, ⟨areaIndex (6,7,8),true,(93587/500000)⟩,
    ⟨areaIndex (3,8,9),true,(32449/250000)⟩, ⟨areaIndex (3,6,8),true,(156299/500000)⟩, ⟨areaIndex (2,8,9),true,(14983/100000)⟩,
    ⟨areaIndex (0,8,9),true,(167871/1000000)⟩, ⟨areaIndex (1,7,8),true,(197873/1000000)⟩, ⟨areaIndex (0,3,8),false,(260147/500000)⟩,
    ⟨areaIndex (2,6,8),true,(42983/125000)⟩, ⟨areaIndex (5,1,7),true,(19617/100000)⟩, ⟨areaIndex (3,5,7),true,(27549/200000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 124,[51, 503, 3, 505, 77],⟨areaIndex (3,6,9),true,(47399/200000)⟩⟩, ⟨.polynomial 31,[47, 504, 517, 506, 78],⟨areaIndex (4,6,9),true,(52789/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[71, 549, 41, 485, 484, 483, 482],⟨areaIndex (0,6,9),true,(98251/500000)⟩⟩, ⟨.polynomial 91,[71, 9],⟨areaIndex (0,4,8),true,(36111/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[58, 488, 487, 486, 485, 484],⟨areaIndex (1,8,9),false,(211307/1000000)⟩⟩, ⟨.polynomial 38,[489, 6],⟨areaIndex (3,1,8),false,(23757/40000)⟩⟩,
    ⟨.polynomial 67,[54, 509],⟨areaIndex (3,6,8),false,(110411/250000)⟩⟩, ⟨.polynomial 85,[561, 20, 42],⟨areaIndex (0,2,4),true,(96069/200000)⟩⟩,
    ⟨.polynomial 85,[509, 562, 21],⟨areaIndex (2,4,7),false,(19589/50000)⟩⟩, ⟨.polynomial 111,[563, 46, 541],⟨areaIndex (0,2,6),true,(142841/500000)⟩⟩,
    ⟨.polynomial 39,[564, 552, 44],⟨areaIndex (0,2,8),true,(360289/1000000)⟩⟩, ⟨.polynomial 68,[562, 24, 42],⟨areaIndex (0,3,4),true,(50687/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(50687/100000)⟩, ⟨areaIndex (0,2,8),true,(360289/1000000)⟩, ⟨areaIndex (0,2,6),true,(142841/500000)⟩,
    ⟨areaIndex (2,4,7),false,(19589/50000)⟩, ⟨areaIndex (0,2,4),true,(96069/200000)⟩, ⟨areaIndex (3,6,8),false,(110411/250000)⟩,
    ⟨areaIndex (3,1,8),false,(23757/40000)⟩, ⟨areaIndex (1,8,9),false,(211307/1000000)⟩, ⟨areaIndex (0,4,8),true,(36111/62500)⟩,
    ⟨areaIndex (0,6,9),true,(98251/500000)⟩, ⟨areaIndex (4,6,9),true,(52789/250000)⟩, ⟨areaIndex (3,6,9),true,(47399/200000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 40,[563, 24, 23],⟨areaIndex (0,3,5),true,(381979/1000000)⟩⟩, ⟨.polynomial 112,[564, 50, 537],⟨areaIndex (0,3,6),true,(142841/500000)⟩⟩,
    ⟨.polynomial 41,[565, 556, 44],⟨areaIndex (0,3,8),true,(88263/250000)⟩⟩, ⟨.polynomial 102,[562, 36, 537],⟨areaIndex (0,4,1),true,(71663/250000)⟩⟩,
    ⟨.polynomial 43,[31, 13, 527],⟨areaIndex (0,5,9),true,(102021/250000)⟩⟩, ⟨.polynomial 93,[45, 40, 31],⟨areaIndex (2,4,5),true,(33887/62500)⟩⟩,
    ⟨.polynomial 125,[46, 80, 540],⟨areaIndex (2,4,1),true,(28617/40000)⟩⟩, ⟨.polynomial 69,[44, 24, 535],⟨areaIndex (2,4,8),true,(197403/500000)⟩⟩,
    ⟨.polynomial 44,[43, 29, 532],⟨areaIndex (2,5,8),true,(532611/1000000)⟩⟩, ⟨.polynomial 103,[41, 553, 39],⟨areaIndex (2,1,6),true,(331061/1000000)⟩⟩,
    ⟨.polynomial 71,[42, 56, 29],⟨areaIndex (2,1,8),true,(242157/500000)⟩⟩, ⟨.polynomial 86,[50, 551, 37],⟨areaIndex (3,4,5),true,(541607/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(541607/1000000)⟩, ⟨areaIndex (2,1,8),true,(242157/500000)⟩, ⟨areaIndex (2,1,6),true,(331061/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(532611/1000000)⟩, ⟨areaIndex (2,4,8),true,(197403/500000)⟩, ⟨areaIndex (2,4,1),true,(28617/40000)⟩,
    ⟨areaIndex (2,4,5),true,(33887/62500)⟩, ⟨areaIndex (0,5,9),true,(102021/250000)⟩, ⟨areaIndex (0,4,1),true,(71663/250000)⟩,
    ⟨areaIndex (0,3,8),true,(88263/250000)⟩, ⟨areaIndex (0,3,6),true,(142841/500000)⟩, ⟨areaIndex (0,3,5),true,(381979/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 126,[51, 79, 546],⟨areaIndex (3,4,1),true,(35107/50000)⟩⟩, ⟨.polynomial 72,[554, 28, 541],⟨areaIndex (3,4,8),true,(78949/250000)⟩⟩,
    ⟨.polynomial 73,[37, 551, 36],⟨areaIndex (3,5,1),true,(85383/200000)⟩⟩, ⟨.polynomial 104,[555, 31, 539],⟨areaIndex (3,5,8),true,(249299/500000)⟩⟩,
    ⟨.polynomial 113,[556, 27, 539],⟨areaIndex (3,5,9),true,(84599/200000)⟩⟩, ⟨.polynomial 87,[554, 553, 47],⟨areaIndex (3,1,6),true,(311909/1000000)⟩⟩,
    ⟨.polynomial 74,[555, 60, 37],⟨areaIndex (3,1,8),true,(18317/40000)⟩⟩, ⟨.polynomial 74,[25, 556, 38],⟨areaIndex (3,7,8),false,(75763/250000)⟩⟩,
    ⟨.polynomial 74,[26, 557, 62],⟨areaIndex (1,7,8),false,(333873/1000000)⟩⟩, ⟨.polynomial 114,[558, 62, 49],⟨areaIndex (3,1,9),true,(427301/1000000)⟩⟩,
    ⟨.polynomial 94,[48, 60, 547],⟨areaIndex (4,5,7),true,(95853/250000)⟩⟩, ⟨.polynomial 75,[557, 61, 53],⟨areaIndex (4,1,7),true,(363561/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(363561/1000000)⟩, ⟨areaIndex (4,5,7),true,(95853/250000)⟩, ⟨areaIndex (3,1,9),true,(427301/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(333873/1000000)⟩, ⟨areaIndex (3,7,8),false,(75763/250000)⟩, ⟨areaIndex (3,1,8),true,(18317/40000)⟩,
    ⟨areaIndex (3,1,6),true,(311909/1000000)⟩, ⟨areaIndex (3,5,9),true,(84599/200000)⟩, ⟨areaIndex (3,5,8),true,(249299/500000)⟩,
    ⟨areaIndex (3,5,1),true,(85383/200000)⟩, ⟨areaIndex (3,4,8),true,(78949/250000)⟩, ⟨areaIndex (3,4,1),true,(35107/50000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 4,[520, 558, 53],⟨areaIndex (4,6,8),false,(469061/1000000)⟩⟩, ⟨.polynomial 5,[521, 553, 38],⟨areaIndex (4,1,9),false,(469/1000)⟩⟩,
    ⟨.polynomial 45,[560, 36, 543],⟨areaIndex (4,1,9),true,(99289/250000)⟩⟩, ⟨.polynomial 46,[37, 555, 542],⟨areaIndex (4,6,8),true,(99289/250000)⟩⟩,
    ⟨.polynomial 47,[64, 556, 40],⟨areaIndex (4,7,8),true,(177687/500000)⟩⟩, ⟨.polynomial 115,[63, 553, 58],⟨areaIndex (5,1,8),true,(371301/1000000)⟩⟩,
    ⟨.polynomial 88,[64, 553, 547],⟨areaIndex (5,1,9),true,(292991/1000000)⟩⟩, ⟨.polynomial 48,[556, 555, 45],⟨areaIndex (5,7,8),true,(186587/500000)⟩⟩,
    ⟨.polynomial 50,[600, 40, 33, 28, 545],⟨areaIndex (0,1,8),true,(116279/500000)⟩⟩, ⟨.polynomial 6,[35, 41, 34, 592, 546],⟨areaIndex (0,6,8),true,(294109/1000000)⟩⟩,
    ⟨.polynomial 51,[34, 588, 597, 42, 54],⟨areaIndex (0,4,7),true,(1551/8000)⟩⟩, ⟨.polynomial 105,[33, 589, 598, 1, 55],⟨areaIndex (0,6,7),true,(51817/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(51817/500000)⟩, ⟨areaIndex (0,4,7),true,(1551/8000)⟩, ⟨areaIndex (0,6,8),true,(294109/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(116279/500000)⟩, ⟨areaIndex (5,7,8),true,(186587/500000)⟩, ⟨areaIndex (5,1,9),true,(292991/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(371301/1000000)⟩, ⟨areaIndex (4,7,8),true,(177687/500000)⟩, ⟨areaIndex (4,6,8),true,(99289/250000)⟩,
    ⟨areaIndex (4,1,9),true,(99289/250000)⟩, ⟨areaIndex (4,1,9),false,(469/1000)⟩, ⟨areaIndex (4,6,8),false,(469061/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 7,[605, 29, 604, 81, 549],⟨areaIndex (2,3,1),true,(15261/125000)⟩⟩, ⟨.polynomial 53,[603, 28, 38, 582, 549],⟨areaIndex (2,7,8),true,(89279/500000)⟩⟩,
    ⟨.polynomial 77,[32, 70, 31, 583, 543],⟨areaIndex (2,4,7),true,(51681/250000)⟩⟩, ⟨.polynomial 9,[2, 25, 588, 26, 45],⟨areaIndex (2,3,4),true,(8743/50000)⟩⟩,
    ⟨.polynomial 54,[28, 577, 27, 63, 541],⟨areaIndex (3,4,7),true,(9551/40000)⟩⟩, ⟨.polynomial 117,[64, 22, 25, 578, 542],⟨areaIndex (3,7,8),true,(22209/125000)⟩⟩,
    ⟨.polynomial 118,[65, 20, 25, 579, 543],⟨areaIndex (3,7,9),true,(15941/100000)⟩⟩, ⟨.polynomial 89,[47, 15, 602, 35, 550],⟨areaIndex (2,4,6),true,(39197/125000)⟩⟩,
    ⟨.polynomial 97,[44, 16, 603, 30, 551],⟨areaIndex (3,4,6),true,(19873/62500)⟩⟩, ⟨.polynomial 55,[604, 16, 10, 17, 552],⟨areaIndex (4,6,7),true,(151693/1000000)⟩⟩,
    ⟨.polynomial 78,[6, 574, 38, 587, 548],⟨areaIndex (2,4,9),true,(155363/1000000)⟩⟩, ⟨.polynomial 59,[6, 575, 588, 18, 549],⟨areaIndex (4,7,9),true,(4051/25000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(4051/25000)⟩, ⟨areaIndex (2,4,9),true,(155363/1000000)⟩, ⟨areaIndex (4,6,7),true,(151693/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(19873/62500)⟩, ⟨areaIndex (2,4,6),true,(39197/125000)⟩, ⟨areaIndex (3,7,9),true,(15941/100000)⟩,
    ⟨areaIndex (3,7,8),true,(22209/125000)⟩, ⟨areaIndex (3,4,7),true,(9551/40000)⟩, ⟨areaIndex (2,3,4),true,(8743/50000)⟩,
    ⟨areaIndex (2,4,7),true,(51681/250000)⟩, ⟨areaIndex (2,7,8),true,(89279/500000)⟩, ⟨areaIndex (2,3,1),true,(15261/125000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 60,[47, 571, 43, 588, 498],⟨areaIndex (0,5,6),true,(24443/200000)⟩⟩, ⟨.polynomial 80,[34, 572, 589, 18, 499],⟨areaIndex (5,1,6),true,(55681/500000)⟩⟩,
    ⟨.polynomial 108,[618, 584, 46, 40, 556],⟨areaIndex (0,1,6),true,(26139/250000)⟩⟩, ⟨.polynomial 109,[14, 70, 40, 588, 57],⟨areaIndex (2,1,7),true,(116511/1000000)⟩⟩,
    ⟨.polynomial 120,[37, 71, 589, 22, 58],⟨areaIndex (5,1,7),true,(50093/250000)⟩⟩, ⟨.polynomial 13,[587, 66, 585, 570, 27],⟨areaIndex (1,6,8),true,(85799/500000)⟩⟩,
    ⟨.polynomial 82,[30, 67, 27, 73, 550],⟨areaIndex (1,7,9),true,(192113/1000000)⟩⟩, ⟨.polynomial 83,[10, 579, 595, 27, 60],⟨areaIndex (4,5,6),true,(37647/250000)⟩⟩,
    ⟨.polynomial 99,[611, 27, 610, 32, 35],⟨areaIndex (0,4,7),true,(100129/500000)⟩⟩, ⟨.polynomial 122,[612, 25, 611, 4, 36],⟨areaIndex (0,5,7),true,(1997/12500)⟩⟩,
    ⟨.polynomial 100,[608, 35, 603, 17, 61],⟨areaIndex (3,5,7),true,(147693/1000000)⟩⟩, ⟨.polynomial 127,[7, 13, 603, 35, 62],⟨areaIndex (1,6,7),true,(131413/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(131413/1000000)⟩, ⟨areaIndex (3,5,7),true,(147693/1000000)⟩, ⟨areaIndex (0,5,7),true,(1997/12500)⟩,
    ⟨areaIndex (0,4,7),true,(100129/500000)⟩, ⟨areaIndex (4,5,6),true,(37647/250000)⟩, ⟨areaIndex (1,7,9),true,(192113/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(85799/500000)⟩, ⟨areaIndex (5,1,7),true,(50093/250000)⟩, ⟨areaIndex (2,1,7),true,(116511/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(26139/250000)⟩, ⟨areaIndex (5,1,6),true,(55681/500000)⟩, ⟨areaIndex (0,5,6),true,(24443/200000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 90,[1, 79, 597, 28, 40],⟨areaIndex (5,1,7),true,(26369/125000)⟩⟩, ⟨.polynomial 123,[62, 33, 27, 53, 568],⟨areaIndex (2,6,8),true,(357297/1000000)⟩⟩,
    ⟨.polynomial 22,[569, 68, 29, 48, 594],⟨areaIndex (0,3,8),false,(515031/1000000)⟩⟩, ⟨.polynomial 23,[30, 34, 617, 595, 570],⟨areaIndex (1,7,8),true,(101443/500000)⟩⟩,
    ⟨.polynomial 128,[30, 35, 618, 36, 571],⟨areaIndex (6,7,8),true,(194983/1000000)⟩⟩, ⟨.polynomial 62,[73, 580, 31, 593, 40],⟨areaIndex (0,8,9),true,(172867/1000000)⟩⟩,
    ⟨.polynomial 63,[58, 79, 55, 594, 562],⟨areaIndex (2,8,9),true,(153673/1000000)⟩⟩, ⟨.polynomial 101,[53, 13, 48, 39, 563],⟨areaIndex (3,6,8),true,(8047/25000)⟩⟩,
    ⟨.polynomial 25,[54, 81, 49, 596, 564],⟨areaIndex (3,8,9),true,(16483/125000)⟩⟩, ⟨.polynomial 27,[601, 584, 597, 15, 44],⟨areaIndex (1,8,9),true,(8581/50000)⟩⟩,
    ⟨.polynomial 129,[41, 585, 598, 5, 45],⟨areaIndex (7,8,9),true,(54559/500000)⟩⟩, ⟨.polynomial 124,[49, 586, 2, 588, 78],⟨areaIndex (3,6,9),true,(123049/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(123049/500000)⟩, ⟨areaIndex (7,8,9),true,(54559/500000)⟩, ⟨areaIndex (1,8,9),true,(8581/50000)⟩,
    ⟨areaIndex (3,8,9),true,(16483/125000)⟩, ⟨areaIndex (3,6,8),true,(8047/25000)⟩, ⟨areaIndex (2,8,9),true,(153673/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(172867/1000000)⟩, ⟨areaIndex (6,7,8),true,(194983/1000000)⟩, ⟨areaIndex (1,7,8),true,(101443/500000)⟩,
    ⟨areaIndex (0,3,8),false,(515031/1000000)⟩, ⟨areaIndex (2,6,8),true,(357297/1000000)⟩, ⟨areaIndex (5,1,7),true,(26369/125000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 31,[45, 587, 600, 589, 79],⟨areaIndex (4,6,9),true,(107863/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[71, 632, 39, 568, 567, 566, 565],⟨areaIndex (0,6,9),true,(200397/1000000)⟩⟩,
    ⟨.polynomial 91,[71, 8],⟨areaIndex (0,4,8),true,(296069/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[56, 571, 570, 569, 568, 567],⟨areaIndex (1,8,9),false,(104231/500000)⟩⟩,
    ⟨.polynomial 38,[572, 6],⟨areaIndex (3,1,8),false,(148253/250000)⟩⟩, ⟨.polynomial 67,[52, 592],⟨areaIndex (3,6,8),false,(440769/1000000)⟩⟩,
    ⟨.polynomial 85,[644, 21, 39],⟨areaIndex (0,2,4),true,(249991/500000)⟩⟩, ⟨.polynomial 85,[592, 645, 22],⟨areaIndex (2,4,7),false,(5967/15625)⟩⟩,
    ⟨.polynomial 111,[646, 44, 624],⟨areaIndex (0,2,6),true,(144817/500000)⟩⟩, ⟨.polynomial 39,[647, 635, 43],⟨areaIndex (0,2,8),true,(182279/500000)⟩⟩,
    ⟨.polynomial 68,[645, 25, 41],⟨areaIndex (0,3,4),true,(532033/1000000)⟩⟩, ⟨.polynomial 40,[646, 25, 24],⟨areaIndex (0,3,5),true,(400453/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(400453/1000000)⟩, ⟨areaIndex (0,3,4),true,(532033/1000000)⟩, ⟨areaIndex (0,2,8),true,(182279/500000)⟩,
    ⟨areaIndex (0,2,6),true,(144817/500000)⟩, ⟨areaIndex (2,4,7),false,(5967/15625)⟩, ⟨areaIndex (0,2,4),true,(249991/500000)⟩,
    ⟨areaIndex (3,6,8),false,(440769/1000000)⟩, ⟨areaIndex (3,1,8),false,(148253/250000)⟩, ⟨areaIndex (1,8,9),false,(104231/500000)⟩,
    ⟨areaIndex (0,4,8),true,(296069/500000)⟩, ⟨areaIndex (0,6,9),true,(200397/1000000)⟩, ⟨areaIndex (4,6,9),true,(107863/500000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 112,[647, 48, 620],⟨areaIndex (0,3,6),true,(144817/500000)⟩⟩, ⟨.polynomial 41,[648, 639, 43],⟨areaIndex (0,3,8),true,(45459/125000)⟩⟩,
    ⟨.polynomial 102,[645, 35, 620],⟨areaIndex (0,4,1),true,(72639/250000)⟩⟩, ⟨.polynomial 43,[38, 13, 610],⟨areaIndex (0,5,9),true,(103903/250000)⟩⟩,
    ⟨.polynomial 125,[44, 78, 622],⟨areaIndex (2,4,1),true,(737637/1000000)⟩⟩, ⟨.polynomial 69,[42, 22, 617],⟨areaIndex (2,4,8),true,(100509/250000)⟩⟩,
    ⟨.polynomial 103,[38, 634, 30],⟨areaIndex (2,1,6),true,(85231/250000)⟩⟩, ⟨.polynomial 86,[46, 631, 35],⟨areaIndex (3,4,5),true,(140389/250000)⟩⟩,
    ⟨.polynomial 126,[47, 74, 626],⟨areaIndex (3,4,1),true,(722877/1000000)⟩⟩, ⟨.polynomial 72,[634, 24, 621],⟨areaIndex (3,4,8),true,(39733/125000)⟩⟩,
    ⟨.polynomial 73,[35, 631, 33],⟨areaIndex (3,5,1),true,(90329/200000)⟩⟩, ⟨.polynomial 104,[635, 27, 619],⟨areaIndex (3,5,8),true,(12697/25000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12697/25000)⟩, ⟨areaIndex (3,5,1),true,(90329/200000)⟩, ⟨areaIndex (3,4,8),true,(39733/125000)⟩,
    ⟨areaIndex (3,4,1),true,(722877/1000000)⟩, ⟨areaIndex (3,4,5),true,(140389/250000)⟩, ⟨areaIndex (2,1,6),true,(85231/250000)⟩,
    ⟨areaIndex (2,4,8),true,(100509/250000)⟩, ⟨areaIndex (2,4,1),true,(737637/1000000)⟩, ⟨areaIndex (0,5,9),true,(103903/250000)⟩,
    ⟨areaIndex (0,4,1),true,(72639/250000)⟩, ⟨areaIndex (0,3,8),true,(45459/125000)⟩, ⟨areaIndex (0,3,6),true,(144817/500000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 113,[636, 24, 619],⟨areaIndex (3,5,9),true,(216049/500000)⟩⟩, ⟨.polynomial 87,[634, 633, 37],⟨areaIndex (3,1,6),true,(317413/1000000)⟩⟩,
    ⟨.polynomial 74,[635, 56, 34],⟨areaIndex (3,1,8),true,(236779/500000)⟩⟩, ⟨.polynomial 74,[22, 636, 35],⟨areaIndex (3,7,8),false,(148563/500000)⟩⟩,
    ⟨.polynomial 74,[23, 637, 58],⟨areaIndex (1,7,8),false,(16117/50000)⟩⟩, ⟨.polynomial 114,[638, 58, 46],⟨areaIndex (3,1,9),true,(444523/1000000)⟩⟩,
    ⟨.polynomial 94,[46, 56, 627],⟨areaIndex (4,5,7),true,(395281/1000000)⟩⟩, ⟨.polynomial 75,[637, 57, 43],⟨areaIndex (4,1,7),true,(188053/500000)⟩⟩,
    ⟨.polynomial 4,[600, 638, 50],⟨areaIndex (4,6,8),false,(468773/1000000)⟩⟩, ⟨.polynomial 5,[601, 633, 35],⟨areaIndex (4,1,9),false,(468751/1000000)⟩⟩,
    ⟨.polynomial 45,[640, 33, 623],⟨areaIndex (4,1,9),true,(200863/500000)⟩⟩, ⟨.polynomial 46,[34, 635, 622],⟨areaIndex (4,6,8),true,(200863/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(200863/500000)⟩, ⟨areaIndex (4,1,9),true,(200863/500000)⟩, ⟨areaIndex (4,1,9),false,(468751/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(468773/1000000)⟩, ⟨areaIndex (4,1,7),true,(188053/500000)⟩, ⟨areaIndex (4,5,7),true,(395281/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(444523/1000000)⟩, ⟨areaIndex (1,7,8),false,(16117/50000)⟩, ⟨areaIndex (3,7,8),false,(148563/500000)⟩,
    ⟨areaIndex (3,1,8),true,(236779/500000)⟩, ⟨areaIndex (3,1,6),true,(317413/1000000)⟩, ⟨areaIndex (3,5,9),true,(216049/500000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 47,[60, 636, 37],⟨areaIndex (4,7,8),true,(182079/500000)⟩⟩, ⟨.polynomial 115,[59, 633, 55],⟨areaIndex (5,1,8),true,(9399/25000)⟩⟩,
    ⟨.polynomial 48,[635, 634, 45],⟨areaIndex (5,7,8),true,(380983/1000000)⟩⟩, ⟨.polynomial 50,[679, 36, 29, 24, 624],⟨areaIndex (0,1,8),true,(238457/1000000)⟩⟩,
    ⟨.polynomial 6,[31, 37, 30, 671, 625],⟨areaIndex (0,6,8),true,(304241/1000000)⟩⟩, ⟨.polynomial 51,[30, 667, 676, 38, 50],⟨areaIndex (0,4,7),true,(202993/1000000)⟩⟩,
    ⟨.polynomial 105,[29, 668, 677, 1, 51],⟨areaIndex (0,6,7),true,(26809/250000)⟩⟩, ⟨.polynomial 7,[684, 26, 683, 75, 628],⟨areaIndex (2,3,1),true,(62847/500000)⟩⟩,
    ⟨.polynomial 9,[0, 22, 665, 23, 39],⟨areaIndex (2,3,4),true,(9037/50000)⟩⟩, ⟨.polynomial 130,[667, 49, 666, 653, 17],⟨areaIndex (2,3,6),true,(2029/15625)⟩⟩,
    ⟨.polynomial 54,[26, 655, 25, 59, 619],⟨areaIndex (3,4,7),true,(129049/500000)⟩⟩, ⟨.polynomial 117,[60, 20, 23, 656, 620],⟨areaIndex (3,7,8),true,(190217/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(190217/1000000)⟩, ⟨areaIndex (3,4,7),true,(129049/500000)⟩, ⟨areaIndex (2,3,6),true,(2029/15625)⟩,
    ⟨areaIndex (2,3,4),true,(9037/50000)⟩, ⟨areaIndex (2,3,1),true,(62847/500000)⟩, ⟨areaIndex (0,6,7),true,(26809/250000)⟩,
    ⟨areaIndex (0,4,7),true,(202993/1000000)⟩, ⟨areaIndex (0,6,8),true,(304241/1000000)⟩, ⟨areaIndex (0,1,8),true,(238457/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(380983/1000000)⟩, ⟨areaIndex (5,1,8),true,(9399/25000)⟩, ⟨areaIndex (4,7,8),true,(182079/500000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 117,[621, 20, 24, 657, 21],⟨areaIndex (3,5,7),false,(286759/1000000)⟩⟩, ⟨.polynomial 118,[62, 19, 24, 658, 622],⟨areaIndex (3,7,9),true,(34363/200000)⟩⟩,
    ⟨.polynomial 89,[43, 14, 681, 32, 629],⟨areaIndex (2,4,6),true,(164201/500000)⟩⟩, ⟨.polynomial 97,[40, 15, 682, 29, 630],⟨areaIndex (3,4,6),true,(1048/3125)⟩⟩,
    ⟨.polynomial 55,[683, 15, 10, 16, 631],⟨areaIndex (4,6,7),true,(159089/1000000)⟩⟩, ⟨.polynomial 60,[41, 648, 37, 665, 575],⟨areaIndex (0,5,6),true,(126237/1000000)⟩⟩,
    ⟨.polynomial 108,[694, 660, 39, 35, 632],⟨areaIndex (0,1,6),true,(21751/200000)⟩⟩, ⟨.polynomial 120,[32, 63, 664, 17, 50],⟨areaIndex (5,1,7),true,(5337/25000)⟩⟩,
    ⟨.polynomial 13,[662, 58, 660, 645, 22],⟨areaIndex (1,6,8),true,(85869/500000)⟩⟩, ⟨.polynomial 82,[25, 59, 22, 65, 625],⟨areaIndex (1,7,9),true,(199151/1000000)⟩⟩,
    ⟨.polynomial 131,[12, 654, 68, 670, 52],⟨areaIndex (2,5,6),true,(51393/500000)⟩⟩, ⟨.polynomial 83,[7, 655, 671, 23, 53],⟨areaIndex (4,5,6),true,(155521/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(155521/1000000)⟩, ⟨areaIndex (2,5,6),true,(51393/500000)⟩, ⟨areaIndex (1,7,9),true,(199151/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(85869/500000)⟩, ⟨areaIndex (5,1,7),true,(5337/25000)⟩, ⟨areaIndex (0,1,6),true,(21751/200000)⟩,
    ⟨areaIndex (0,5,6),true,(126237/1000000)⟩, ⟨areaIndex (4,6,7),true,(159089/1000000)⟩, ⟨areaIndex (3,4,6),true,(1048/3125)⟩,
    ⟨areaIndex (2,4,6),true,(164201/500000)⟩, ⟨areaIndex (3,7,9),true,(34363/200000)⟩, ⟨areaIndex (3,5,7),false,(286759/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 99,[687, 23, 686, 28, 31],⟨areaIndex (0,4,7),true,(213577/1000000)⟩⟩, ⟨.polynomial 122,[688, 22, 687, 5, 32],⟨areaIndex (0,5,7),true,(171511/1000000)⟩⟩,
    ⟨.polynomial 100,[684, 31, 679, 15, 54],⟨areaIndex (3,5,7),true,(31823/200000)⟩⟩, ⟨.polynomial 132,[685, 10, 679, 16, 55],⟨areaIndex (3,6,7),true,(25399/250000)⟩⟩,
    ⟨.polynomial 133,[686, 25, 681, 16, 15],⟨areaIndex (2,7,8),true,(5789/31250)⟩⟩, ⟨.polynomial 134,[687, 73, 0, 674, 37],⟨areaIndex (2,1,7),true,(24297/200000)⟩⟩,
    ⟨.polynomial 127,[0, 13, 682, 34, 58],⟨areaIndex (1,6,7),true,(711/5000)⟩⟩, ⟨.polynomial 90,[4, 75, 676, 28, 39],⟨areaIndex (5,1,7),true,(45579/200000)⟩⟩,
    ⟨.polynomial 123,[58, 32, 27, 50, 647],⟨areaIndex (2,6,8),true,(92619/250000)⟩⟩, ⟨.polynomial 22,[648, 64, 29, 47, 673],⟨areaIndex (0,3,8),false,(255341/500000)⟩⟩,
    ⟨.polynomial 135,[56, 34, 29, 48, 649],⟨areaIndex (3,6,8),true,(167343/500000)⟩⟩, ⟨.polynomial 23,[31, 34, 697, 675, 650],⟨areaIndex (1,7,8),true,(208663/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(208663/1000000)⟩, ⟨areaIndex (3,6,8),true,(167343/500000)⟩, ⟨areaIndex (0,3,8),false,(255341/500000)⟩,
    ⟨areaIndex (2,6,8),true,(92619/250000)⟩, ⟨areaIndex (5,1,7),true,(45579/200000)⟩, ⟨areaIndex (1,6,7),true,(711/5000)⟩,
    ⟨areaIndex (2,1,7),true,(24297/200000)⟩, ⟨areaIndex (2,7,8),true,(5789/31250)⟩, ⟨areaIndex (3,6,7),true,(25399/250000)⟩,
    ⟨areaIndex (3,5,7),true,(31823/200000)⟩, ⟨areaIndex (0,5,7),true,(171511/1000000)⟩, ⟨areaIndex (0,4,7),true,(213577/1000000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 128,[31, 35, 698, 36, 651],⟨areaIndex (6,7,8),true,(25527/125000)⟩⟩, ⟨.polynomial 62,[70, 660, 32, 673, 40],⟨areaIndex (0,8,9),true,(22229/125000)⟩⟩,
    ⟨.polynomial 25,[52, 76, 47, 674, 642],⟨areaIndex (3,8,9),true,(134437/1000000)⟩⟩, ⟨.polynomial 27,[679, 662, 675, 18, 42],⟨areaIndex (1,8,9),true,(171753/1000000)⟩⟩,
    ⟨.polynomial 129,[39, 663, 676, 3, 43],⟨areaIndex (7,8,9),true,(112759/1000000)⟩⟩, ⟨.polynomial 30,[690, 0, 27, 677, 647],⟨areaIndex (4,7,9),true,(21343/125000)⟩⟩,
    ⟨.polynomial 124,[48, 665, 3, 667, 74],⟨areaIndex (3,6,9),true,(16143/62500)⟩⟩, ⟨.polynomial 31,[44, 666, 679, 668, 75],⟨areaIndex (4,6,9),true,(220709/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[67, 711, 39, 647, 646, 645, 644],⟨areaIndex (0,6,9),true,(102119/500000)⟩⟩, ⟨.polynomial 91,[67, 7],⟨areaIndex (0,4,8),true,(609433/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,1, false⟩,[657, 77, 649, 648, 647, 646],⟨areaIndex (3,1,9),false,(600551/1000000)⟩⟩, ⟨.polynomial 38,[651, 7],⟨areaIndex (3,1,8),false,(148131/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,1,8),false,(148131/250000)⟩, ⟨areaIndex (3,1,9),false,(600551/1000000)⟩, ⟨areaIndex (0,4,8),true,(609433/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(102119/500000)⟩, ⟨areaIndex (4,6,9),true,(220709/1000000)⟩, ⟨areaIndex (3,6,9),true,(16143/62500)⟩,
    ⟨areaIndex (4,7,9),true,(21343/125000)⟩, ⟨areaIndex (7,8,9),true,(112759/1000000)⟩, ⟨areaIndex (1,8,9),true,(171753/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(134437/1000000)⟩, ⟨areaIndex (0,8,9),true,(22229/125000)⟩, ⟨areaIndex (6,7,8),true,(25527/125000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 67,[51, 671],⟨areaIndex (3,6,8),false,(440289/1000000)⟩⟩, ⟨.polynomial 85,[670, 723, 24],⟨areaIndex (2,4,7),false,(368569/1000000)⟩⟩,
    ⟨.polynomial 111,[724, 43, 702],⟨areaIndex (0,2,6),true,(73309/250000)⟩⟩, ⟨.polynomial 39,[725, 713, 22],⟨areaIndex (0,2,8),true,(23203/62500)⟩⟩,
    ⟨.polynomial 68,[723, 27, 41],⟨areaIndex (0,3,4),true,(22587/40000)⟩⟩, ⟨.polynomial 40,[724, 27, 26],⟨areaIndex (0,3,5),true,(211813/500000)⟩⟩,
    ⟨.polynomial 41,[725, 716, 42],⟨areaIndex (0,3,8),true,(376217/1000000)⟩⟩, ⟨.polynomial 102,[722, 36, 697],⟨areaIndex (0,4,1),true,(58951/200000)⟩⟩,
    ⟨.polynomial 43,[38, 11, 687],⟨areaIndex (0,5,9),true,(16939/40000)⟩⟩, ⟨.polynomial 125,[42, 74, 699],⟨areaIndex (2,4,1),true,(381163/500000)⟩⟩,
    ⟨.polynomial 44,[35, 25, 690],⟨areaIndex (2,5,8),true,(283131/500000)⟩⟩, ⟨.polynomial 103,[29, 711, 28],⟨areaIndex (2,1,6),true,(71337/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,1,6),true,(71337/200000)⟩, ⟨areaIndex (2,5,8),true,(283131/500000)⟩, ⟨areaIndex (2,4,1),true,(381163/500000)⟩,
    ⟨areaIndex (0,5,9),true,(16939/40000)⟩, ⟨areaIndex (0,4,1),true,(58951/200000)⟩, ⟨areaIndex (0,3,8),true,(376217/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(211813/500000)⟩, ⟨areaIndex (0,3,4),true,(22587/40000)⟩, ⟨areaIndex (0,2,8),true,(23203/62500)⟩,
    ⟨areaIndex (0,2,6),true,(73309/250000)⟩, ⟨areaIndex (2,4,7),false,(368569/1000000)⟩, ⟨areaIndex (3,6,8),false,(440289/1000000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 71,[30, 31, 24],⟨areaIndex (2,1,8),true,(128849/250000)⟩⟩, ⟨.polynomial 86,[45, 709, 37],⟨areaIndex (3,4,5),true,(583881/1000000)⟩⟩,
    ⟨.polynomial 126,[46, 72, 704],⟨areaIndex (3,4,1),true,(745773/1000000)⟩⟩, ⟨.polynomial 72,[712, 24, 699],⟨areaIndex (3,4,8),true,(320437/1000000)⟩⟩,
    ⟨.polynomial 73,[37, 709, 32],⟨areaIndex (3,5,1),true,(48001/100000)⟩⟩, ⟨.polynomial 73,[674, 38, 710],⟨areaIndex (5,1,7),false,(72777/200000)⟩⟩,
    ⟨.polynomial 104,[714, 31, 698],⟨areaIndex (3,5,8),true,(260343/500000)⟩⟩, ⟨.polynomial 113,[715, 24, 698],⟨areaIndex (3,5,9),true,(6942/15625)⟩⟩,
    ⟨.polynomial 87,[713, 40, 37],⟨areaIndex (3,1,6),true,(84199/250000)⟩⟩, ⟨.polynomial 74,[714, 57, 33],⟨areaIndex (3,1,8),true,(12297/25000)⟩⟩,
    ⟨.polynomial 74,[22, 715, 34],⟨areaIndex (3,7,8),false,(290861/1000000)⟩⟩, ⟨.polynomial 74,[23, 716, 59],⟨areaIndex (1,7,8),false,(309307/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(309307/1000000)⟩, ⟨areaIndex (3,7,8),false,(290861/1000000)⟩, ⟨areaIndex (3,1,8),true,(12297/25000)⟩,
    ⟨areaIndex (3,1,6),true,(84199/250000)⟩, ⟨areaIndex (3,5,9),true,(6942/15625)⟩, ⟨areaIndex (3,5,8),true,(260343/500000)⟩,
    ⟨areaIndex (5,1,7),false,(72777/200000)⟩, ⟨areaIndex (3,5,1),true,(48001/100000)⟩, ⟨areaIndex (3,4,8),true,(320437/1000000)⟩,
    ⟨areaIndex (3,4,1),true,(745773/1000000)⟩, ⟨areaIndex (3,4,5),true,(583881/1000000)⟩, ⟨areaIndex (2,1,8),true,(128849/250000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
  decide +kernel

def areaSteps56 : List Step :=
  [⟨.polynomial 114,[717, 58, 50],⟨areaIndex (3,1,9),true,(231983/500000)⟩⟩, ⟨.polynomial 94,[49, 56, 706],⟨areaIndex (4,5,7),true,(40761/100000)⟩⟩,
    ⟨.polynomial 75,[716, 57, 43],⟨areaIndex (4,1,7),true,(394289/1000000)⟩⟩, ⟨.polynomial 4,[679, 717, 54],⟨areaIndex (4,6,8),false,(468633/1000000)⟩⟩,
    ⟨.polynomial 46,[32, 712, 699],⟨areaIndex (4,6,8),true,(406709/1000000)⟩⟩, ⟨.polynomial 47,[35, 713, 36],⟨areaIndex (4,7,8),true,(376503/1000000)⟩⟩,
    ⟨.polynomial 48,[711, 710, 41],⟨areaIndex (5,7,8),true,(48777/125000)⟩⟩, ⟨.polynomial 95,[756, 23, 755, 26, 700],⟨areaIndex (0,3,1),true,(7399/62500)⟩⟩,
    ⟨.polynomial 50,[756, 34, 28, 24, 701],⟨areaIndex (0,1,8),true,(246027/1000000)⟩⟩, ⟨.polynomial 6,[30, 35, 29, 748, 702],⟨areaIndex (0,6,8),true,(315833/1000000)⟩⟩,
    ⟨.polynomial 51,[29, 744, 753, 36, 48],⟨areaIndex (0,4,7),true,(26727/125000)⟩⟩, ⟨.polynomial 7,[760, 25, 759, 74, 704],⟨areaIndex (2,3,1),true,(25981/200000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(25981/200000)⟩, ⟨areaIndex (0,4,7),true,(26727/125000)⟩, ⟨areaIndex (0,6,8),true,(315833/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(246027/1000000)⟩, ⟨areaIndex (0,3,1),true,(7399/62500)⟩, ⟨areaIndex (5,7,8),true,(48777/125000)⟩,
    ⟨areaIndex (4,7,8),true,(376503/1000000)⟩, ⟨areaIndex (4,6,8),true,(406709/1000000)⟩, ⟨areaIndex (4,6,8),false,(468633/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(394289/1000000)⟩, ⟨areaIndex (4,5,7),true,(40761/100000)⟩, ⟨areaIndex (3,1,9),true,(231983/500000)⟩] ++ state55

theorem areaSteps56_checked : replay facts clauses state55 areaSteps56 = some state56 := by
  decide +kernel

def areaSteps57 : List Step :=
  [⟨.polynomial 136,[737, 23, 25, 54, 697],⟨areaIndex (2,7,8),true,(189487/1000000)⟩⟩, ⟨.polynomial 137,[5, 73, 30, 730, 37],⟨areaIndex (0,3,7),true,(48527/500000)⟩⟩,
    ⟨.polynomial 54,[24, 731, 23, 59, 695],⟨areaIndex (3,4,7),true,(140393/500000)⟩⟩, ⟨.polynomial 117,[60, 17, 20, 732, 696],⟨areaIndex (3,7,8),true,(6427/31250)⟩⟩,
    ⟨.polynomial 117,[697, 17, 21, 733, 18],⟨areaIndex (3,5,7),false,(26581/100000)⟩⟩, ⟨.polynomial 118,[62, 16, 21, 734, 698],⟨areaIndex (3,7,9),true,(4673/25000)⟩⟩,
    ⟨.polynomial 97,[37, 13, 757, 26, 705],⟨areaIndex (3,4,6),true,(89411/250000)⟩⟩, ⟨.polynomial 55,[758, 13, 8, 14, 706],⟨areaIndex (4,6,7),true,(84067/500000)⟩⟩,
    ⟨.polynomial 60,[38, 723, 35, 740, 650],⟨areaIndex (0,5,6),true,(65519/500000)⟩⟩, ⟨.polynomial 108,[769, 735, 37, 33, 707],⟨areaIndex (0,1,6),true,(114891/1000000)⟩⟩,
    ⟨.polynomial 109,[10, 58, 33, 739, 46],⟨areaIndex (2,1,7),true,(126641/1000000)⟩⟩, ⟨.polynomial 138,[30, 735, 25, 738, 706],⟨areaIndex (5,1,8),true,(6132/15625)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(6132/15625)⟩, ⟨areaIndex (2,1,7),true,(126641/1000000)⟩, ⟨areaIndex (0,1,6),true,(114891/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(65519/500000)⟩, ⟨areaIndex (4,6,7),true,(84067/500000)⟩, ⟨areaIndex (3,4,6),true,(89411/250000)⟩,
    ⟨areaIndex (3,7,9),true,(4673/25000)⟩, ⟨areaIndex (3,5,7),false,(26581/100000)⟩, ⟨areaIndex (3,7,8),true,(6427/31250)⟩,
    ⟨areaIndex (3,4,7),true,(140393/500000)⟩, ⟨areaIndex (0,3,7),true,(48527/500000)⟩, ⟨areaIndex (2,7,8),true,(189487/1000000)⟩] ++ state56

theorem areaSteps57_checked : replay facts clauses state56 areaSteps57 = some state57 := by
  decide +kernel

def areaSteps58 : List Step :=
  [⟨.polynomial 120,[31, 60, 741, 0, 48],⟨areaIndex (5,1,7),true,(230637/1000000)⟩⟩, ⟨.polynomial 139,[28, 57, 27, 722, 50],⟨areaIndex (1,6,8),true,(43123/250000)⟩⟩,
    ⟨.polynomial 83,[7, 730, 746, 21, 49],⟨areaIndex (4,5,6),true,(3229/20000)⟩⟩, ⟨.polynomial 140,[762, 14, 761, 4, 27],⟨areaIndex (0,2,7),true,(1901/20000)⟩⟩,
    ⟨.polynomial 99,[763, 22, 762, 25, 28],⟨areaIndex (0,4,7),true,(46351/200000)⟩⟩, ⟨.polynomial 122,[764, 22, 763, 4, 29],⟨areaIndex (0,5,7),true,(186673/1000000)⟩⟩,
    ⟨.polynomial 100,[760, 28, 755, 15, 52],⟨areaIndex (3,5,7),true,(173701/1000000)⟩⟩, ⟨.polynomial 133,[761, 24, 756, 15, 14],⟨areaIndex (2,7,8),true,(104241/500000)⟩⟩,
    ⟨.polynomial 134,[762, 68, 0, 749, 33],⟨areaIndex (2,1,7),true,(66689/500000)⟩⟩, ⟨.polynomial 141,[758, 30, 0, 31, 39],⟨areaIndex (2,4,7),true,(10007/40000)⟩⟩,
    ⟨.polynomial 127,[1, 14, 758, 31, 56],⟨areaIndex (1,6,7),true,(80167/500000)⟩⟩, ⟨.polynomial 142,[4, 32, 752, 33, 41],⟨areaIndex (3,4,7),true,(292389/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(292389/1000000)⟩, ⟨areaIndex (1,6,7),true,(80167/500000)⟩, ⟨areaIndex (2,4,7),true,(10007/40000)⟩,
    ⟨areaIndex (2,1,7),true,(66689/500000)⟩, ⟨areaIndex (2,7,8),true,(104241/500000)⟩, ⟨areaIndex (3,5,7),true,(173701/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(186673/1000000)⟩, ⟨areaIndex (0,4,7),true,(46351/200000)⟩, ⟨areaIndex (0,2,7),true,(1901/20000)⟩,
    ⟨areaIndex (4,5,6),true,(3229/20000)⟩, ⟨areaIndex (1,6,8),true,(43123/250000)⟩, ⟨areaIndex (5,1,7),true,(230637/1000000)⟩] ++ state57

theorem areaSteps58_checked : replay facts clauses state57 areaSteps58 = some state58 := by
  decide +kernel

def areaSteps59 : List Step :=
  [⟨.polynomial 22,[723, 60, 27, 44, 748],⟨areaIndex (0,3,8),false,(505793/1000000)⟩⟩, ⟨.polynomial 135,[54, 32, 27, 45, 724],⟨areaIndex (3,6,8),true,(21901/62500)⟩⟩,
    ⟨.polynomial 23,[29, 32, 772, 750, 725],⟨areaIndex (1,7,8),true,(216649/1000000)⟩⟩, ⟨.polynomial 128,[29, 33, 773, 34, 726],⟨areaIndex (6,7,8),true,(13503/62500)⟩⟩,
    ⟨.polynomial 62,[66, 735, 30, 748, 36],⟨areaIndex (0,8,9),true,(91809/500000)⟩⟩, ⟨.polynomial 27,[753, 736, 749, 15, 37],⟨areaIndex (1,8,9),true,(85977/500000)⟩⟩,
    ⟨.polynomial 129,[36, 737, 750, 2, 38],⟨areaIndex (7,8,9),true,(117591/1000000)⟩⟩, ⟨.polynomial 30,[764, 0, 25, 751, 721],⟨areaIndex (4,7,9),true,(91353/500000)⟩⟩,
    ⟨.polynomial 91,[61, 3],⟨areaIndex (0,4,8),true,(629689/1000000)⟩⟩, ⟨.polynomial 38,[721, 3],⟨areaIndex (3,1,8),false,(591787/1000000)⟩⟩,
    ⟨.polynomial 85,[739, 18, 12],⟨areaIndex (0,4,7),false,(329921/1000000)⟩⟩, ⟨.polynomial 0,[19, 17, 772],⟨areaIndex (0,2,5),true,(374723/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(374723/1000000)⟩, ⟨areaIndex (0,4,7),false,(329921/1000000)⟩, ⟨areaIndex (3,1,8),false,(591787/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(629689/1000000)⟩, ⟨areaIndex (4,7,9),true,(91353/500000)⟩, ⟨areaIndex (7,8,9),true,(117591/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(85977/500000)⟩, ⟨areaIndex (0,8,9),true,(91809/500000)⟩, ⟨areaIndex (6,7,8),true,(13503/62500)⟩,
    ⟨areaIndex (1,7,8),true,(216649/1000000)⟩, ⟨areaIndex (3,6,8),true,(21901/62500)⟩, ⟨areaIndex (0,3,8),false,(505793/1000000)⟩] ++ state58

theorem areaSteps59_checked : replay facts clauses state58 areaSteps59 = some state59 := by
  decide +kernel

def areaSteps60 : List Step :=
  [⟨.polynomial 39,[20, 782, 16],⟨areaIndex (0,2,8),true,(99133/250000)⟩⟩, ⟨.polynomial 68,[35, 20, 13],⟨areaIndex (0,3,4),true,(310599/500000)⟩⟩,
    ⟨.polynomial 40,[36, 20, 19],⟨areaIndex (0,3,5),true,(114357/250000)⟩⟩, ⟨.polynomial 41,[37, 785, 35],⟨areaIndex (0,3,8),true,(197859/500000)⟩⟩,
    ⟨.polynomial 143,[791, 31, 25],⟨areaIndex (0,4,5),true,(24093/62500)⟩⟩, ⟨.polynomial 102,[792, 31, 767],⟨areaIndex (0,4,1),true,(300891/1000000)⟩⟩,
    ⟨.polynomial 73,[735, 23, 771],⟨areaIndex (5,1,7),false,(349299/1000000)⟩⟩, ⟨.polynomial 104,[775, 17, 759],⟨areaIndex (3,5,8),true,(16763/31250)⟩⟩,
    ⟨.polynomial 74,[773, 40, 17],⟨areaIndex (3,1,8),true,(515313/1000000)⟩⟩, ⟨.polynomial 74,[11, 774, 18],⟨areaIndex (3,7,8),false,(141069/500000)⟩⟩,
    ⟨.polynomial 74,[12, 775, 42],⟨areaIndex (1,7,8),false,(293123/1000000)⟩⟩, ⟨.polynomial 94,[32, 39, 764],⟨areaIndex (4,5,7),true,(52823/125000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(52823/125000)⟩, ⟨areaIndex (1,7,8),false,(293123/1000000)⟩, ⟨areaIndex (3,7,8),false,(141069/500000)⟩,
    ⟨areaIndex (3,1,8),true,(515313/1000000)⟩, ⟨areaIndex (3,5,8),true,(16763/31250)⟩, ⟨areaIndex (5,1,7),false,(349299/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(300891/1000000)⟩, ⟨areaIndex (0,4,5),true,(24093/62500)⟩, ⟨areaIndex (0,3,8),true,(197859/500000)⟩,
    ⟨areaIndex (0,3,5),true,(114357/250000)⟩, ⟨areaIndex (0,3,4),true,(310599/500000)⟩, ⟨areaIndex (0,2,8),true,(99133/250000)⟩] ++ state59

theorem areaSteps60_checked : replay facts clauses state59 areaSteps60 = some state60 := by
  decide +kernel

def areaSteps61 : List Step :=
  [⟨.polynomial 75,[774, 40, 25],⟨areaIndex (4,1,7),true,(105367/250000)⟩⟩, ⟨.polynomial 47,[17, 769, 18],⟨areaIndex (4,7,8),true,(393297/1000000)⟩⟩,
    ⟨.polynomial 48,[767, 766, 22],⟨areaIndex (5,7,8),true,(6282/15625)⟩⟩, ⟨.polynomial 95,[812, 9, 811, 13, 756],⟨areaIndex (0,3,1),true,(25403/200000)⟩⟩,
    ⟨.polynomial 144,[16, 19, 15, 11, 757],⟨areaIndex (0,5,8),true,(575901/1000000)⟩⟩, ⟨.polynomial 96,[14, 799, 51, 0, 28],⟨areaIndex (0,5,7),true,(194613/1000000)⟩⟩,
    ⟨.polynomial 137,[2, 50, 14, 783, 20],⟨areaIndex (0,3,7),true,(106329/1000000)⟩⟩, ⟨.polynomial 117,[36, 10, 11, 784, 748],⟨areaIndex (3,7,8),true,(226293/1000000)⟩⟩,
    ⟨.polynomial 117,[749, 10, 12, 785, 11],⟨areaIndex (3,5,7),false,(240457/1000000)⟩⟩, ⟨.polynomial 145,[2, 794, 3, 799, 0],⟨areaIndex (0,2,7),true,(116393/1000000)⟩⟩,
    ⟨.polynomial 99,[805, 8, 804, 9, 11],⟨areaIndex (0,4,7),true,(129251/500000)⟩⟩, ⟨.polynomial 99,[806, 9, 805, 10, 24],⟨areaIndex (1,7,8),true,(22967/100000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(22967/100000)⟩, ⟨areaIndex (0,4,7),true,(129251/500000)⟩, ⟨areaIndex (0,2,7),true,(116393/1000000)⟩,
    ⟨areaIndex (3,5,7),false,(240457/1000000)⟩, ⟨areaIndex (3,7,8),true,(226293/1000000)⟩, ⟨areaIndex (0,3,7),true,(106329/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(194613/1000000)⟩, ⟨areaIndex (0,5,8),true,(575901/1000000)⟩, ⟨areaIndex (0,3,1),true,(25403/200000)⟩,
    ⟨areaIndex (5,7,8),true,(6282/15625)⟩, ⟨areaIndex (4,7,8),true,(393297/1000000)⟩, ⟨areaIndex (4,1,7),true,(105367/250000)⟩] ++ state60

theorem areaSteps61_checked : replay facts clauses state60 areaSteps61 = some state61 := by
  decide +kernel

def areaSteps62 : List Step :=
  [⟨.polynomial 133,[802, 9, 797, 4, 3],⟨areaIndex (2,7,8),true,(243019/1000000)⟩⟩, ⟨.polynomial 134,[803, 1, 0, 790, 15],⟨areaIndex (2,1,7),true,(15581/100000)⟩⟩,
    ⟨.polynomial 141,[799, 13, 0, 14, 19],⟨areaIndex (2,4,7),true,(150357/500000)⟩⟩, ⟨.polynomial 85,[5, 4, 0],⟨areaIndex (0,2,4),true,(675609/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(675609/1000000)⟩, ⟨areaIndex (2,4,7),true,(150357/500000)⟩, ⟨areaIndex (2,1,7),true,(15581/100000)⟩,
    ⟨areaIndex (2,7,8),true,(243019/1000000)⟩] ++ state61

theorem areaSteps62_checked : replay facts clauses state61 areaSteps62 = some state62 := by
  decide +kernel

theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hx := p.domain.area_vars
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
  exact false_of_endpoints (l := 0) (u := 769)
    (index := areaIndex (0,2,4)) (low := (675609/1000000)) (high := (43477363/64397000)) hb62
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppppmmpppmpmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
