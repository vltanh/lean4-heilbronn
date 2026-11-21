module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rppmppppmpmppmm

/-! Scalar-area row `rppmppppmpmppmm` of the six-contact IIRR proof. -/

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


namespace rppmppppmpmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,1,9),false,(32733382129/63136492375)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩,
    ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,8),false,(33716509393/51230000000)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩,
    ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩,
    ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(279/1000)⟩,
    ⟨areaIndex (5,1,6),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(347/500)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,1,9),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,1,9) true ((32733382129/63136492375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC039 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,8) true ((33716509393/51230000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC005 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,9) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,5) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (4,5,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (4,1,8) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (4,1,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (4,1,9) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (5,1,9) 6)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,2,3,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨1,3,4,6,9⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨1,4,5,7,8⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨1,4,6,8,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨6,0,2,5,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨6,0,3,5,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨8,0,2,4,1⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨8,0,3,4,1⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨8,0,4,1,6⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,0,4,1,7⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨8,2,4,6,9⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨8,4,1,6,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,0,4,5,8⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause29 : Clause := [(rel29.index facts true).getD []]

def rel30 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.quad (0,3,8,9) [7] true)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,6) [7, 9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,4,7) [9] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,9,5) [7] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.quad (3,8,9,6) [7] false)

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

def terms37 : SignedPoly := [(3,[(2,9,3)]), (5,[(2,9,4)]), (3,[(2,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms38 : SignedPoly := [(3,[(5,9,3)]), (5,[(5,9,4)]), (3,[(5,9,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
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
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms39 : SignedPoly := [(3,[(1,8,3)]), (5,[(1,8,4)]), (-11,[(1,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply signed_clause hs terms39 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).2
  change 11*sarea (W 1) (W 8) (W 9) ≤ max (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + max (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + max (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms40 : SignedPoly := [(3,[(6,9,3)]), (5,[(6,9,4)]), (3,[(6,9,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply signed_clause hs terms40 _ (by decide +kernel)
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
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel41 : Relation := (.fan (0,3,9) 7)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (0,4,5) 6)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (0,4,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,4,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (3,4,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (3,5,1) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (4,6,8) 9)

def clause47 : Clause := [(rel47.index facts true).getD []]

def rel48 : Relation := (.fan (4,7,8) 9)

def clause48 : Clause := [(rel48.index facts true).getD []]

def rel49 : Relation := (.fan (5,1,8) 6)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.plucker ⟨4,2,3,1,7⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨4,2,3,1,9⟩)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.plucker ⟨4,2,5,1,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨4,3,7,8,9⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨4,5,1,6,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨5,0,2,4,6⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨1,2,4,6,9⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨1,4,7,8,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨1,5,6,7,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨6,0,2,5,1⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨6,0,3,4,5⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨6,3,4,1,9⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨7,0,2,3,5⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨8,0,4,6,9⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨8,4,5,1,7⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨8,4,1,6,7⟩)

def clause68 : Clause := [(rel68.index facts true).getD []]

def rel69 : Relation := (.plucker ⟨9,4,5,1,8⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨9,5,1,7,8⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def terms71 : SignedPoly := [(3,[(6,8,3)]), (5,[(6,8,4)]), (-11,[(6,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply signed_clause hs terms71 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 6) (W 8)).2
  change 11*sarea (W 6) (W 8) (W 9) ≤ max (3*sarea (W 6) (W 8) (W 3)) (5*sarea (W 6) (W 8) (W 3)) + max (3*sarea (W 6) (W 8) (W 4)) (5*sarea (W 6) (W 8) (W 4)) + max (3*sarea (W 6) (W 8) (W 8)) (5*sarea (W 6) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 6) (W 8) (W 3) ≤ 3*sarea (W 6) (W 8) (W 3) := by
    have hd : sarea (W 6) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (6,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 6) (W 8) (W 4) ≤ 5*sarea (W 6) (W 8) (W 4) := by
    have hd : 0 < sarea (W 6) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (6,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel72 : Relation := (.fan (0,5,9) 6)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (2,5,9) 7)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (2,1,9) 7)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (2,6,8) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (3,4,1) 6)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.fan (3,4,6) 7)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.fan (3,1,8) 7)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.fan (3,6,8) 7)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.fan (3,6,9) 7)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.fan (5,1,7) 6)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨3,4,1,6,7⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨4,3,1,6,8⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨5,0,2,6,9⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨1,0,3,4,8⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨6,4,7,8,9⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨7,2,3,5,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨7,2,6,8,9⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def rel92 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.plucker ⟨8,3,4,6,9⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨8,4,5,1,6⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.fan (0,5,8) 6)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.fan (2,4,6) 7)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.fan (2,5,8) 7)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.fan (2,6,9) 7)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.fan (4,1,7) 6)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨3,2,4,7,8⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨3,4,6,7,8⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨4,2,5,6,8⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨5,0,2,6,8⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨6,2,4,1,9⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def rel105 : Relation := (.plucker ⟨7,2,3,4,8⟩)

def clause105 : Clause := [(rel105.index facts true).getD []]

def rel106 : Relation := (.plucker ⟨7,2,3,6,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.fan (2,4,1) 6)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.plucker ⟨6,3,1,7,8⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨8,3,4,5,6⟩)

def clause109 : Clause := [(rel109.index facts true).getD []]

def terms110 : SignedPoly := [(3,[(5,8,3)]), (5,[(5,8,4)]), (-11,[(5,8,9)])]

def clause110 : Clause := [(terms110.index facts).getD []]

theorem clause110_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause110).Holds (areaVars W) := by
  apply signed_clause hs terms110 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).2
  change 11*sarea (W 5) (W 8) (W 9) ≤ max (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + max (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + max (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hhC, max_eq_right hhE] at hb
  norm_num [terms110,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel111 : Relation := (.plucker ⟨4,2,3,6,7⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 true (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,3,8,9) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [7, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,5) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    clause38_holds p hs,
    clause39_holds p hs,
    clause40_holds p hs,
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 true (by decide) (by decide +kernel),
    equation_clause hs rel48 true (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 true (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    clause71_holds p hs,
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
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
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    clause110_holds p hs,
    equation_clause hs rel111 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[19, 69, 52],⟨areaIndex (0,2,6),false,(17441/62500)⟩⟩, ⟨.polynomial 1,[8, 32, 28],⟨areaIndex (4,5,9),false,(23607/50000)⟩⟩,
    ⟨.polynomial 2,[8, 37, 28],⟨areaIndex (4,6,8),false,(547371/1000000)⟩⟩, ⟨.polynomial 3,[9, 34, 26],⟨areaIndex (4,1,9),false,(547371/1000000)⟩⟩,
    ⟨.polynomial 4,[0, 39, 29],⟨areaIndex (4,6,9),false,(361371/1000000)⟩⟩, ⟨.polynomial 5,[9, 35, 30],⟨areaIndex (5,6,9),false,(66491/200000)⟩⟩,
    ⟨.polynomial 6,[83, 62, 82, 66, 26],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 7,[83, 60, 81, 63, 27],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩,
    ⟨.polynomial 8,[1, 53, 66, 54, 18],⟨areaIndex (2,3,4),true,(1851/15625)⟩⟩, ⟨.polynomial 9,[0, 43, 65, 54, 21],⟨areaIndex (2,4,8),true,(71431/250000)⟩⟩,
    ⟨.polynomial 10,[86, 44, 81, 2, 24],⟨areaIndex (0,1,8),true,(156791/1000000)⟩⟩, ⟨.polynomial 11,[57, 36, 52, 46, 7],⟨areaIndex (3,1,6),true,(33063/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(33063/200000)⟩, ⟨areaIndex (0,1,8),true,(156791/1000000)⟩, ⟨areaIndex (2,4,8),true,(71431/250000)⟩,
    ⟨areaIndex (2,3,4),true,(1851/15625)⟩, ⟨areaIndex (2,1,8),true,(325223/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(66491/200000)⟩, ⟨areaIndex (4,6,9),false,(361371/1000000)⟩, ⟨areaIndex (4,1,9),false,(547371/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(547371/1000000)⟩, ⟨areaIndex (4,5,9),false,(23607/50000)⟩, ⟨areaIndex (0,2,6),false,(17441/62500)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[48, 36, 46, 41, 17],⟨areaIndex (4,1,7),true,(85587/250000)⟩⟩, ⟨.polynomial 13,[48, 36, 47, 38, 9],⟨areaIndex (1,6,8),true,(133713/1000000)⟩⟩,
    ⟨.polynomial 14,[84, 66, 83, 69, 13],⟨areaIndex (4,5,6),true,(4959/40000)⟩⟩, ⟨.polynomial 15,[84, 65, 80, 67, 14],⟨areaIndex (5,6,8),true,(4959/40000)⟩⟩,
    ⟨.polynomial 16,[85, 65, 80, 68, 15],⟨areaIndex (5,6,9),true,(4959/40000)⟩⟩, ⟨.polynomial 17,[86, 56, 81, 60, 11],⟨areaIndex (0,3,6),true,(52031/500000)⟩⟩,
    ⟨.polynomial 18,[92, 52, 7, 8, 34],⟨areaIndex (2,1,8),true,(6573/20000)⟩⟩, ⟨.polynomial 19,[92, 53, 8, 64, 35],⟨areaIndex (3,1,8),true,(327197/1000000)⟩⟩,
    ⟨.polynomial 20,[93, 51, 81, 65, 29],⟨areaIndex (0,4,8),true,(837/2500)⟩⟩, ⟨.polynomial 21,[0, 7, 10, 54, 27],⟨areaIndex (0,6,8),true,(120691/1000000)⟩⟩,
    ⟨.polynomial 22,[11, 54, 85, 56, 38],⟨areaIndex (1,7,8),true,(29853/200000)⟩⟩, ⟨.polynomial 23,[13, 45, 73, 54, 20],⟨areaIndex (2,8,9),true,(23987/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(23987/250000)⟩, ⟨areaIndex (1,7,8),true,(29853/200000)⟩, ⟨areaIndex (0,6,8),true,(120691/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(837/2500)⟩, ⟨areaIndex (3,1,8),true,(327197/1000000)⟩, ⟨areaIndex (2,1,8),true,(6573/20000)⟩,
    ⟨areaIndex (0,3,6),true,(52031/500000)⟩, ⟨areaIndex (5,6,9),true,(4959/40000)⟩, ⟨areaIndex (5,6,8),true,(4959/40000)⟩,
    ⟨areaIndex (4,5,6),true,(4959/40000)⟩, ⟨areaIndex (1,6,8),true,(133713/1000000)⟩, ⟨areaIndex (4,1,7),true,(85587/250000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[58, 46, 55, 10, 21],⟨areaIndex (1,8,9),true,(14063/100000)⟩⟩, ⟨.polynomial 25,[97, 56, 86, 69, 34],⟨areaIndex (0,4,9),true,(279/1250)⟩⟩,
    ⟨.polynomial 26,[0, 53, 93, 57, 24],⟨areaIndex (0,8,9),true,(98921/1000000)⟩⟩, ⟨.polynomial 27,[84, 58, 3, 71, 36],⟨areaIndex (2,4,9),true,(14171/125000)⟩⟩,
    ⟨.polynomial 28,[0, 50, 77, 59, 23],⟨areaIndex (2,8,9),true,(100977/1000000)⟩⟩, ⟨.polynomial 29,[73, 51, 68, 60, 24],⟨areaIndex (3,8,9),true,(19147/200000)⟩⟩,
    ⟨.polynomial 30,[74, 51, 67, 61, 39],⟨areaIndex (4,7,9),true,(279/2500)⟩⟩, ⟨.polynomial 31,[40],⟨areaIndex (0,3,9),true,(147/500)⟩⟩,
    ⟨.polynomial 32,[43],⟨areaIndex (3,4,6),true,(403/1000)⟩⟩, ⟨.polynomial 33,[44],⟨areaIndex (3,4,7),true,(27/250)⟩⟩,
    ⟨.polynomial 34,[43],⟨areaIndex (3,5,9),true,(147/500)⟩⟩, ⟨.polynomial 35,[44],⟨areaIndex (3,6,9),true,(147/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(147/500)⟩, ⟨areaIndex (3,5,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(27/250)⟩,
    ⟨areaIndex (3,4,6),true,(403/1000)⟩, ⟨areaIndex (0,3,9),true,(147/500)⟩, ⟨areaIndex (4,7,9),true,(279/2500)⟩,
    ⟨areaIndex (3,8,9),true,(19147/200000)⟩, ⟨areaIndex (2,8,9),true,(100977/1000000)⟩, ⟨areaIndex (2,4,9),true,(14171/125000)⟩,
    ⟨areaIndex (0,8,9),true,(98921/1000000)⟩, ⟨areaIndex (0,4,9),true,(279/1250)⟩, ⟨areaIndex (1,8,9),true,(14063/100000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,3, true⟩,[54, 53, 39, 38, 37, 36],⟨areaIndex (0,3,9),false,(31861/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[19, 107, 15, 40, 39, 38, 37],⟨areaIndex (0,6,9),true,(103569/1000000)⟩⟩,
    ⟨.polynomial 36,[6, 11],⟨areaIndex (0,4,9),true,(29469/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[32, 95, 20, 42, 41, 40, 39],⟨areaIndex (2,1,9),true,(16409/50000)⟩⟩,
    ⟨.polynomial 37,[97, 11],⟨areaIndex (2,4,9),true,(58193/500000)⟩⟩, ⟨.polynomial 38,[6, 68],⟨areaIndex (4,5,9),true,(1161/5000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, true⟩,[22, 48, 45, 44, 43, 42],⟨areaIndex (1,8,9),false,(48823/200000)⟩⟩, ⟨.polynomial 39,[49, 18],⟨areaIndex (3,1,8),false,(353321/500000)⟩⟩,
    ⟨.polynomial 40,[8, 66],⟨areaIndex (4,6,9),true,(1161/5000)⟩⟩, ⟨.polynomial 41,[8, 107, 82],⟨areaIndex (0,3,7),false,(5059/15625)⟩⟩,
    ⟨.polynomial 42,[116, 115, 31],⟨areaIndex (0,4,5),true,(12399/40000)⟩⟩, ⟨.polynomial 43,[8, 20, 78],⟨areaIndex (0,4,8),true,(427673/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(427673/1000000)⟩, ⟨areaIndex (0,4,5),true,(12399/40000)⟩, ⟨areaIndex (0,3,7),false,(5059/15625)⟩,
    ⟨areaIndex (4,6,9),true,(1161/5000)⟩, ⟨areaIndex (3,1,8),false,(353321/500000)⟩, ⟨areaIndex (1,8,9),false,(48823/200000)⟩,
    ⟨areaIndex (4,5,9),true,(1161/5000)⟩, ⟨areaIndex (2,4,9),true,(58193/500000)⟩, ⟨areaIndex (2,1,9),true,(16409/50000)⟩,
    ⟨areaIndex (0,4,9),true,(29469/125000)⟩, ⟨areaIndex (0,6,9),true,(103569/1000000)⟩, ⟨areaIndex (0,3,9),false,(31861/62500)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 44,[7, 19, 79],⟨areaIndex (2,4,8),true,(310363/1000000)⟩⟩, ⟨.polynomial 45,[93, 19, 80],⟨areaIndex (3,4,8),true,(56347/200000)⟩⟩,
    ⟨.polynomial 46,[93, 38, 80],⟨areaIndex (3,5,1),true,(70263/200000)⟩⟩, ⟨.polynomial 1,[9, 82, 78],⟨areaIndex (4,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 2,[58, 87, 38],⟨areaIndex (4,6,8),false,(253329/500000)⟩⟩, ⟨.polynomial 3,[59, 84, 28],⟨areaIndex (4,1,9),false,(499741/1000000)⟩⟩,
    ⟨.polynomial 4,[89, 9, 79],⟨areaIndex (4,1,9),true,(2091/5000)⟩⟩, ⟨.polynomial 4,[1, 10, 80],⟨areaIndex (4,1,6),false,(174541/1000000)⟩⟩,
    ⟨.polynomial 4,[2, 91, 81],⟨areaIndex (4,6,9),false,(313741/1000000)⟩⟩, ⟨.polynomial 47,[12, 88, 79],⟨areaIndex (4,6,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 48,[27, 89, 79],⟨areaIndex (4,7,8),true,(186/625)⟩⟩, ⟨.polynomial 49,[89, 43, 45],⟨areaIndex (5,1,8),true,(10959/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(10959/31250)⟩, ⟨areaIndex (4,7,8),true,(186/625)⟩, ⟨areaIndex (4,6,8),true,(2091/5000)⟩,
    ⟨areaIndex (4,6,9),false,(313741/1000000)⟩, ⟨areaIndex (4,1,6),false,(174541/1000000)⟩, ⟨areaIndex (4,1,9),true,(2091/5000)⟩,
    ⟨areaIndex (4,1,9),false,(499741/1000000)⟩, ⟨areaIndex (4,6,8),false,(253329/500000)⟩, ⟨areaIndex (4,5,8),true,(2091/5000)⟩,
    ⟨areaIndex (3,5,1),true,(70263/200000)⟩, ⟨areaIndex (3,4,8),true,(56347/200000)⟩, ⟨areaIndex (2,4,8),true,(310363/1000000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 5,[90, 43, 85],⟨areaIndex (5,1,9),true,(12399/40000)⟩⟩, ⟨.polynomial 50,[137, 13, 135, 132, 81],⟨areaIndex (0,1,8),true,(87103/500000)⟩⟩,
    ⟨.polynomial 6,[139, 118, 138, 53, 82],⟨areaIndex (2,3,1),true,(22383/200000)⟩⟩, ⟨.polynomial 8,[0, 13, 121, 109, 19],⟨areaIndex (2,3,4),true,(33989/250000)⟩⟩,
    ⟨.polynomial 51,[110, 106, 30, 13, 77],⟨areaIndex (3,1,7),true,(23523/200000)⟩⟩, ⟨.polynomial 52,[1, 52, 119, 111, 79],⟨areaIndex (3,4,7),true,(14021/125000)⟩⟩,
    ⟨.polynomial 53,[2, 11, 122, 110, 78],⟨areaIndex (2,4,9),true,(125749/1000000)⟩⟩, ⟨.polynomial 54,[123, 15, 18, 103, 73],⟨areaIndex (2,4,5),true,(217553/500000)⟩⟩,
    ⟨.polynomial 55,[2, 99, 112, 9, 79],⟨areaIndex (4,7,9),true,(55877/500000)⟩⟩, ⟨.polynomial 56,[77, 16, 76, 13, 103],⟨areaIndex (4,5,6),false,(3303/10000)⟩⟩,
    ⟨.polynomial 57,[23, 122, 139, 2, 89],⟨areaIndex (4,5,6),true,(74499/500000)⟩⟩, ⟨.polynomial 58,[8, 58, 127, 6, 83],⟨areaIndex (2,1,7),true,(31059/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(31059/250000)⟩, ⟨areaIndex (4,5,6),true,(74499/500000)⟩, ⟨areaIndex (4,5,6),false,(3303/10000)⟩,
    ⟨areaIndex (4,7,9),true,(55877/500000)⟩, ⟨areaIndex (2,4,5),true,(217553/500000)⟩, ⟨areaIndex (2,4,9),true,(125749/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(14021/125000)⟩, ⟨areaIndex (3,1,7),true,(23523/200000)⟩, ⟨areaIndex (2,3,4),true,(33989/250000)⟩,
    ⟨areaIndex (2,3,1),true,(22383/200000)⟩, ⟨areaIndex (0,1,8),true,(87103/500000)⟩, ⟨areaIndex (5,1,9),true,(12399/40000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 59,[128, 97, 32, 107, 18],⟨areaIndex (2,1,6),true,(11889/62500)⟩⟩, ⟨.polynomial 12,[109, 50, 107, 102, 78],⟨areaIndex (4,1,7),true,(87801/250000)⟩⟩,
    ⟨.polynomial 13,[109, 49, 108, 99, 20],⟨areaIndex (1,6,8),true,(155321/1000000)⟩⟩, ⟨.polynomial 60,[1, 50, 20, 52, 81],⟨areaIndex (1,7,9),true,(152463/1000000)⟩⟩,
    ⟨.polynomial 61,[106, 53, 105, 1, 81],⟨areaIndex (1,6,7),true,(96837/1000000)⟩⟩, ⟨.polynomial 62,[146, 4, 143, 129, 76],⟨areaIndex (5,1,6),true,(94389/1000000)⟩⟩,
    ⟨.polynomial 16,[147, 127, 40, 130, 77],⟨areaIndex (5,6,9),true,(127497/1000000)⟩⟩, ⟨.polynomial 63,[149, 122, 148, 46, 9],⟨areaIndex (0,3,6),true,(69827/500000)⟩⟩,
    ⟨.polynomial 64,[47, 105, 44, 115, 23],⟨areaIndex (3,1,6),true,(103303/500000)⟩⟩, ⟨.polynomial 65,[156, 123, 149, 140, 35],⟨areaIndex (2,5,7),true,(106851/1000000)⟩⟩,
    ⟨.polynomial 21,[34, 7, 20, 24, 88],⟨areaIndex (0,6,8),true,(47479/250000)⟩⟩, ⟨.polynomial 22,[21, 24, 146, 117, 99],⟨areaIndex (1,7,8),true,(40107/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(40107/250000)⟩, ⟨areaIndex (0,6,8),true,(47479/250000)⟩, ⟨areaIndex (2,5,7),true,(106851/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(103303/500000)⟩, ⟨areaIndex (0,3,6),true,(69827/500000)⟩, ⟨areaIndex (5,6,9),true,(127497/1000000)⟩,
    ⟨areaIndex (5,1,6),true,(94389/1000000)⟩, ⟨areaIndex (1,6,7),true,(96837/1000000)⟩, ⟨areaIndex (1,7,9),true,(152463/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(155321/1000000)⟩, ⟨areaIndex (4,1,7),true,(87801/250000)⟩, ⟨areaIndex (2,1,6),true,(11889/62500)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 66,[36, 106, 1, 115, 31],⟨areaIndex (0,8,9),true,(56681/500000)⟩⟩, ⟨.polynomial 67,[33, 1, 26, 25, 91],⟨areaIndex (5,7,8),true,(233791/1000000)⟩⟩,
    ⟨.polynomial 68,[28, 2, 27, 11, 92],⟨areaIndex (6,7,8),true,(154511/1000000)⟩⟩, ⟨.polynomial 24,[121, 109, 118, 12, 34],⟨areaIndex (1,8,9),true,(155897/1000000)⟩⟩,
    ⟨.polynomial 25,[56, 119, 3, 132, 97],⟨areaIndex (0,4,9),true,(244417/1000000)⟩⟩, ⟨.polynomial 28,[22, 111, 138, 120, 32],⟨areaIndex (2,8,9),true,(14997/125000)⟩⟩,
    ⟨.polynomial 29,[134, 112, 54, 121, 33],⟨areaIndex (3,8,9),true,(22943/200000)⟩⟩, ⟨.polynomial 29,[100, 34, 135, 113, 122],⟨areaIndex (3,6,9),false,(214951/500000)⟩⟩,
    ⟨.polynomial 69,[37, 119, 123, 31, 49],⟨areaIndex (4,5,9),true,(277411/1000000)⟩⟩, ⟨.polynomial 70,[32, 114, 120, 17, 50],⟨areaIndex (5,7,9),true,(88087/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[14, 164, 11, 97, 96, 95, 94],⟨areaIndex (0,6,9),true,(26431/200000)⟩⟩, ⟨.polynomial 37,[152, 5],⟨areaIndex (2,4,9),true,(25557/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(25557/200000)⟩, ⟨areaIndex (0,6,9),true,(26431/200000)⟩, ⟨areaIndex (5,7,9),true,(88087/500000)⟩,
    ⟨areaIndex (4,5,9),true,(277411/1000000)⟩, ⟨areaIndex (3,6,9),false,(214951/500000)⟩, ⟨areaIndex (3,8,9),true,(22943/200000)⟩,
    ⟨areaIndex (2,8,9),true,(14997/125000)⟩, ⟨areaIndex (0,4,9),true,(244417/1000000)⟩, ⟨areaIndex (1,8,9),true,(155897/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(154511/1000000)⟩, ⟨areaIndex (5,7,8),true,(233791/1000000)⟩, ⟨areaIndex (0,8,9),true,(56681/500000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 39,[102, 8],⟨areaIndex (3,1,8),false,(650663/1000000)⟩⟩, ⟨.polynomial 71,[44, 119],⟨areaIndex (3,6,8),false,(50343/100000)⟩⟩,
    ⟨.polynomial 42,[168, 167, 27],⟨areaIndex (0,4,5),true,(167499/500000)⟩⟩, ⟨.polynomial 43,[10, 14, 130],⟨areaIndex (0,4,8),true,(450779/1000000)⟩⟩,
    ⟨.polynomial 72,[169, 5, 21],⟨areaIndex (0,5,9),true,(88163/250000)⟩⟩, ⟨.polynomial 44,[5, 11, 132],⟨areaIndex (2,4,8),true,(340761/1000000)⟩⟩,
    ⟨.polynomial 73,[20, 149, 8],⟨areaIndex (2,5,9),true,(15041/40000)⟩⟩, ⟨.polynomial 74,[31, 150, 27],⟨areaIndex (2,1,9),true,(369699/1000000)⟩⟩,
    ⟨.polynomial 75,[155, 152, 17],⟨areaIndex (2,6,8),true,(340511/1000000)⟩⟩, ⟨.polynomial 76,[72, 24, 140],⟨areaIndex (3,4,1),true,(351303/500000)⟩⟩,
    ⟨.polynomial 76,[118, 25, 141],⟨areaIndex (3,4,6),false,(332899/500000)⟩⟩, ⟨.polynomial 77,[0, 41, 147],⟨areaIndex (4,6,7),false,(46063/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,7),false,(46063/100000)⟩, ⟨areaIndex (3,4,6),false,(332899/500000)⟩, ⟨areaIndex (3,4,1),true,(351303/500000)⟩,
    ⟨areaIndex (2,6,8),true,(340511/1000000)⟩, ⟨areaIndex (2,1,9),true,(369699/1000000)⟩, ⟨areaIndex (2,5,9),true,(15041/40000)⟩,
    ⟨areaIndex (2,4,8),true,(340761/1000000)⟩, ⟨areaIndex (0,5,9),true,(88163/250000)⟩, ⟨areaIndex (0,4,8),true,(450779/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(167499/500000)⟩, ⟨areaIndex (3,6,8),false,(50343/100000)⟩, ⟨areaIndex (3,1,8),false,(650663/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 45,[152, 17, 139],⟨areaIndex (3,4,8),true,(60143/200000)⟩⟩, ⟨.polynomial 78,[44, 147, 25],⟨areaIndex (3,1,8),true,(371043/1000000)⟩⟩,
    ⟨.polynomial 79,[150, 148, 23],⟨areaIndex (3,6,8),true,(340511/1000000)⟩⟩, ⟨.polynomial 79,[13, 151, 24],⟨areaIndex (3,7,8),false,(255919/1000000)⟩⟩,
    ⟨.polynomial 80,[20, 152, 149],⟨areaIndex (6,7,9),false,(121951/500000)⟩⟩, ⟨.polynomial 1,[20, 144, 140],⟨areaIndex (4,5,8),true,(463411/1000000)⟩⟩,
    ⟨.polynomial 2,[120, 149, 39],⟨areaIndex (4,6,8),false,(9701/20000)⟩⟩, ⟨.polynomial 3,[121, 146, 27],⟨areaIndex (4,1,9),false,(242237/500000)⟩⟩,
    ⟨.polynomial 3,[122, 61, 147],⟨areaIndex (1,8,9),false,(222171/1000000)⟩⟩, ⟨.polynomial 4,[1, 152, 142],⟨areaIndex (4,6,9),false,(149237/500000)⟩⟩,
    ⟨.polynomial 48,[49, 149, 139],⟨areaIndex (4,7,8),true,(148877/500000)⟩⟩, ⟨.polynomial 81,[41, 147, 42],⟨areaIndex (5,1,7),true,(142113/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,1,7),true,(142113/500000)⟩, ⟨areaIndex (4,7,8),true,(148877/500000)⟩, ⟨areaIndex (4,6,9),false,(149237/500000)⟩,
    ⟨areaIndex (1,8,9),false,(222171/1000000)⟩, ⟨areaIndex (4,1,9),false,(242237/500000)⟩, ⟨areaIndex (4,6,8),false,(9701/20000)⟩,
    ⟨areaIndex (4,5,8),true,(463411/1000000)⟩, ⟨areaIndex (6,7,9),false,(121951/500000)⟩, ⟨areaIndex (3,7,8),false,(255919/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(340511/1000000)⟩, ⟨areaIndex (3,1,8),true,(371043/1000000)⟩, ⟨areaIndex (3,4,8),true,(60143/200000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 5,[42, 41, 145],⟨areaIndex (5,1,9),true,(157443/500000)⟩⟩, ⟨.polynomial 6,[198, 177, 197, 57, 141],⟨areaIndex (2,3,1),true,(28581/250000)⟩⟩,
    ⟨.polynomial 8,[0, 13, 180, 16, 25],⟨areaIndex (2,3,4),true,(153261/1000000)⟩⟩, ⟨.polynomial 82,[17, 163, 57, 42, 16],⟨areaIndex (3,1,7),true,(33237/250000)⟩⟩,
    ⟨.polynomial 52,[1, 50, 178, 18, 138],⟨areaIndex (3,4,7),true,(15041/125000)⟩⟩, ⟨.polynomial 83,[2, 156, 23, 169, 136],⟨areaIndex (2,4,9),true,(134733/1000000)⟩⟩,
    ⟨.polynomial 54,[182, 12, 24, 162, 132],⟨areaIndex (2,4,5),true,(96349/200000)⟩⟩, ⟨.polynomial 84,[139, 12, 18, 162, 161],⟨areaIndex (3,4,6),false,(317221/500000)⟩⟩,
    ⟨.polynomial 55,[3, 159, 172, 9, 139],⟨areaIndex (4,7,9),true,(57011/500000)⟩⟩, ⟨.polynomial 57,[30, 181, 198, 2, 148],⟨areaIndex (4,5,6),true,(163329/1000000)⟩⟩,
    ⟨.polynomial 85,[199, 27, 29, 182, 149],⟨areaIndex (5,6,9),true,(72859/500000)⟩⟩, ⟨.polynomial 86,[207, 25, 202, 9, 145],⟨areaIndex (0,3,1),true,(19637/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(19637/200000)⟩, ⟨areaIndex (5,6,9),true,(72859/500000)⟩, ⟨areaIndex (4,5,6),true,(163329/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(57011/500000)⟩, ⟨areaIndex (3,4,6),false,(317221/500000)⟩, ⟨areaIndex (2,4,5),true,(96349/200000)⟩,
    ⟨areaIndex (2,4,9),true,(134733/1000000)⟩, ⟨areaIndex (3,4,7),true,(15041/125000)⟩, ⟨areaIndex (3,1,7),true,(33237/250000)⟩,
    ⟨areaIndex (2,3,4),true,(153261/1000000)⟩, ⟨areaIndex (2,3,1),true,(28581/250000)⟩, ⟨areaIndex (5,1,9),true,(157443/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 87,[0, 166, 203, 22, 144],⟨areaIndex (0,1,8),true,(177813/1000000)⟩⟩, ⟨.polynomial 59,[189, 158, 29, 168, 17],⟨areaIndex (2,1,6),true,(51047/250000)⟩⟩,
    ⟨.polynomial 13,[169, 46, 168, 159, 18],⟨areaIndex (1,6,8),true,(81573/500000)⟩⟩, ⟨.polynomial 61,[57, 51, 15, 0, 140],⟨areaIndex (1,6,7),true,(10411/100000)⟩⟩,
    ⟨.polynomial 62,[205, 2, 202, 188, 135],⟨areaIndex (5,1,6),true,(49521/500000)⟩⟩, ⟨.polynomial 15,[206, 32, 54, 189, 136],⟨areaIndex (5,6,8),true,(176773/1000000)⟩⟩,
    ⟨.polynomial 64,[105, 163, 102, 173, 20],⟨areaIndex (3,1,6),true,(108587/500000)⟩⟩, ⟨.polynomial 88,[106, 52, 179, 81, 41],⟨areaIndex (4,6,7),true,(100471/500000)⟩⟩,
    ⟨.polynomial 89,[0, 162, 95, 53, 25],⟨areaIndex (6,7,9),true,(112493/1000000)⟩⟩, ⟨.polynomial 90,[200, 55, 189, 183, 29],⟨areaIndex (2,5,7),true,(59377/500000)⟩⟩,
    ⟨.polynomial 91,[193, 163, 189, 55, 29],⟨areaIndex (2,7,8),true,(11797/125000)⟩⟩, ⟨.polynomial 92,[18, 56, 183, 24, 35],⟨areaIndex (3,7,8),true,(100477/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100477/1000000)⟩, ⟨areaIndex (2,7,8),true,(11797/125000)⟩, ⟨areaIndex (2,5,7),true,(59377/500000)⟩,
    ⟨areaIndex (6,7,9),true,(112493/1000000)⟩, ⟨areaIndex (4,6,7),true,(100471/500000)⟩, ⟨areaIndex (3,1,6),true,(108587/500000)⟩,
    ⟨areaIndex (5,6,8),true,(176773/1000000)⟩, ⟨areaIndex (5,1,6),true,(49521/500000)⟩, ⟨areaIndex (1,6,7),true,(10411/100000)⟩,
    ⟨areaIndex (1,6,8),true,(81573/500000)⟩, ⟨areaIndex (2,1,6),true,(51047/250000)⟩, ⟨areaIndex (0,1,8),true,(177813/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 21,[44, 9, 11, 86, 150],⟨areaIndex (0,6,8),true,(201677/1000000)⟩⟩, ⟨.polynomial 22,[12, 26, 208, 179, 161],⟨areaIndex (1,7,8),true,(80973/500000)⟩⟩,
    ⟨.polynomial 66,[46, 168, 1, 177, 31],⟨areaIndex (0,8,9),true,(125097/1000000)⟩⟩, ⟨.polynomial 23,[45, 169, 42, 178, 32],⟨areaIndex (2,8,9),true,(65311/500000)⟩⟩,
    ⟨.polynomial 93,[39, 170, 37, 179, 33],⟨areaIndex (3,8,9),true,(1921/15625)⟩⟩, ⟨.polynomial 94,[35, 14, 183, 11, 34],⟨areaIndex (5,1,8),true,(408791/1000000)⟩⟩,
    ⟨.polynomial 67,[36, 4, 31, 0, 156],⟨areaIndex (5,7,8),true,(16769/62500)⟩⟩, ⟨.polynomial 68,[93, 5, 32, 16, 157],⟨areaIndex (6,7,8),true,(158587/1000000)⟩⟩,
    ⟨.polynomial 24,[186, 174, 183, 17, 37],⟨areaIndex (1,8,9),true,(164343/1000000)⟩⟩, ⟨.polynomial 25,[121, 184, 6, 197, 162],⟨areaIndex (0,4,9),true,(125729/500000)⟩⟩,
    ⟨.polynomial 69,[99, 181, 185, 33, 37],⟨areaIndex (4,5,9),true,(306867/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[214, 209, 12, 158, 157, 156, 155],⟨areaIndex (2,7,9),true,(747/8000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(747/8000)⟩, ⟨areaIndex (4,5,9),true,(306867/1000000)⟩, ⟨areaIndex (0,4,9),true,(125729/500000)⟩,
    ⟨areaIndex (1,8,9),true,(164343/1000000)⟩, ⟨areaIndex (6,7,8),true,(158587/1000000)⟩, ⟨areaIndex (5,7,8),true,(16769/62500)⟩,
    ⟨areaIndex (5,1,8),true,(408791/1000000)⟩, ⟨areaIndex (3,8,9),true,(1921/15625)⟩, ⟨areaIndex (2,8,9),true,(65311/500000)⟩,
    ⟨areaIndex (0,8,9),true,(125097/1000000)⟩, ⟨areaIndex (1,7,8),true,(80973/500000)⟩, ⟨areaIndex (0,6,8),true,(201677/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 71,[41, 178],⟨areaIndex (3,6,8),false,(467417/1000000)⟩⟩, ⟨.polynomial 42,[227, 226, 27],⟨areaIndex (0,4,5),true,(349329/1000000)⟩⟩,
    ⟨.polynomial 43,[4, 11, 189],⟨areaIndex (0,4,8),true,(93911/200000)⟩⟩, ⟨.polynomial 95,[228, 14, 21],⟨areaIndex (0,5,8),true,(9429/20000)⟩⟩,
    ⟨.polynomial 96,[214, 211, 20],⟨areaIndex (2,4,6),true,(193471/500000)⟩⟩, ⟨.polynomial 44,[35, 13, 192],⟨areaIndex (2,4,8),true,(71671/200000)⟩⟩,
    ⟨.polynomial 97,[20, 19, 11],⟨areaIndex (2,5,8),true,(240717/500000)⟩⟩, ⟨.polynomial 98,[214, 7, 22],⟨areaIndex (2,6,9),true,(74717/250000)⟩⟩,
    ⟨.polynomial 76,[131, 25, 199],⟨areaIndex (3,4,1),true,(356587/500000)⟩⟩, ⟨.polynomial 77,[40, 205, 25],⟨areaIndex (3,4,6),true,(41427/100000)⟩⟩,
    ⟨.polynomial 77,[38, 41, 206],⟨areaIndex (4,6,7),false,(210557/500000)⟩⟩, ⟨.polynomial 45,[211, 18, 198],⟨areaIndex (3,4,8),true,(19309/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19309/62500)⟩, ⟨areaIndex (4,6,7),false,(210557/500000)⟩, ⟨areaIndex (3,4,6),true,(41427/100000)⟩,
    ⟨areaIndex (3,4,1),true,(356587/500000)⟩, ⟨areaIndex (2,6,9),true,(74717/250000)⟩, ⟨areaIndex (2,5,8),true,(240717/500000)⟩,
    ⟨areaIndex (2,4,8),true,(71671/200000)⟩, ⟨areaIndex (2,4,6),true,(193471/500000)⟩, ⟨areaIndex (0,5,8),true,(9429/20000)⟩,
    ⟨areaIndex (0,4,8),true,(93911/200000)⟩, ⟨areaIndex (0,4,5),true,(349329/1000000)⟩, ⟨areaIndex (3,6,8),false,(467417/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 78,[44, 24, 22],⟨areaIndex (3,1,8),true,(395371/1000000)⟩⟩, ⟨.polynomial 79,[209, 25, 17],⟨areaIndex (3,6,8),true,(5501/15625)⟩⟩,
    ⟨.polynomial 79,[13, 210, 18],⟨areaIndex (3,7,8),false,(21583/100000)⟩⟩, ⟨.polynomial 80,[211, 208, 30],⟨areaIndex (3,6,9),true,(298493/1000000)⟩⟩,
    ⟨.polynomial 1,[17, 203, 199],⟨areaIndex (4,5,8),true,(492867/1000000)⟩⟩, ⟨.polynomial 99,[208, 33, 37],⟨areaIndex (4,1,7),true,(99513/250000)⟩⟩,
    ⟨.polynomial 2,[180, 209, 39],⟨areaIndex (4,6,8),false,(19089/40000)⟩⟩, ⟨.polynomial 3,[181, 206, 22],⟨areaIndex (4,1,9),false,(119007/250000)⟩⟩,
    ⟨.polynomial 4,[0, 211, 201],⟨areaIndex (4,6,9),false,(72507/250000)⟩⟩, ⟨.polynomial 48,[48, 208, 198],⟨areaIndex (4,7,8),true,(150011/500000)⟩⟩,
    ⟨.polynomial 81,[41, 206, 42],⟨areaIndex (5,1,7),true,(37019/125000)⟩⟩, ⟨.polynomial 5,[42, 48, 204],⟨areaIndex (5,1,9),true,(2111/6250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,1,9),true,(2111/6250)⟩, ⟨areaIndex (5,1,7),true,(37019/125000)⟩, ⟨areaIndex (4,7,8),true,(150011/500000)⟩,
    ⟨areaIndex (4,6,9),false,(72507/250000)⟩, ⟨areaIndex (4,1,9),false,(119007/250000)⟩, ⟨areaIndex (4,6,8),false,(19089/40000)⟩,
    ⟨areaIndex (4,1,7),true,(99513/250000)⟩, ⟨areaIndex (4,5,8),true,(492867/1000000)⟩, ⟨areaIndex (3,6,9),true,(298493/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(21583/100000)⟩, ⟨areaIndex (3,6,8),true,(5501/15625)⟩, ⟨areaIndex (3,1,8),true,(395371/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 6,[257, 236, 256, 57, 200],⟨areaIndex (2,3,1),true,(29177/250000)⟩⟩, ⟨.polynomial 100,[240, 13, 239, 56, 10],⟨areaIndex (2,3,4),true,(184971/1000000)⟩⟩,
    ⟨.polynomial 82,[17, 222, 57, 43, 54],⟨areaIndex (3,1,7),true,(14573/100000)⟩⟩, ⟨.polynomial 101,[58, 13, 15, 223, 55],⟨areaIndex (3,7,8),true,(112059/1000000)⟩⟩,
    ⟨.polynomial 101,[56, 13, 16, 224, 14],⟨areaIndex (3,4,7),false,(30733/100000)⟩⟩, ⟨.polynomial 52,[3, 11, 239, 20, 199],⟨areaIndex (3,4,7),true,(35329/250000)⟩⟩,
    ⟨.polynomial 83,[4, 217, 24, 230, 197],⟨areaIndex (2,4,9),true,(148179/1000000)⟩⟩, ⟨.polynomial 102,[26, 14, 25, 57, 12],⟨areaIndex (2,4,5),true,(52227/100000)⟩⟩,
    ⟨.polynomial 84,[200, 13, 20, 223, 222],⟨areaIndex (3,4,6),false,(124491/200000)⟩⟩, ⟨.polynomial 55,[3, 220, 233, 11, 200],⟨areaIndex (4,7,9),true,(30091/250000)⟩⟩,
    ⟨.polynomial 57,[32, 242, 259, 2, 209],⟨areaIndex (4,5,6),true,(174299/1000000)⟩⟩, ⟨.polynomial 103,[260, 28, 31, 243, 210],⟨areaIndex (5,6,8),true,(95277/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(95277/500000)⟩, ⟨areaIndex (4,5,6),true,(174299/1000000)⟩, ⟨areaIndex (4,7,9),true,(30091/250000)⟩,
    ⟨areaIndex (3,4,6),false,(124491/200000)⟩, ⟨areaIndex (2,4,5),true,(52227/100000)⟩, ⟨areaIndex (2,4,9),true,(148179/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(35329/250000)⟩, ⟨areaIndex (3,4,7),false,(30733/100000)⟩, ⟨areaIndex (3,7,8),true,(112059/1000000)⟩,
    ⟨areaIndex (3,1,7),true,(14573/100000)⟩, ⟨areaIndex (2,3,4),true,(184971/1000000)⟩, ⟨areaIndex (2,3,1),true,(29177/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 86,[268, 27, 263, 11, 206],⟨areaIndex (0,3,1),true,(99849/1000000)⟩⟩, ⟨.polynomial 87,[0, 227, 264, 24, 205],⟨areaIndex (0,1,8),true,(186039/1000000)⟩⟩,
    ⟨.polynomial 13,[229, 41, 228, 219, 18],⟨areaIndex (1,6,8),true,(167691/1000000)⟩⟩, ⟨.polynomial 61,[58, 49, 16, 0, 200],⟨areaIndex (1,6,7),true,(111199/1000000)⟩⟩,
    ⟨.polynomial 104,[35, 221, 32, 231, 19],⟨areaIndex (2,1,6),true,(21991/100000)⟩⟩, ⟨.polynomial 64,[31, 222, 25, 232, 20],⟨areaIndex (3,1,6),true,(228553/1000000)⟩⟩,
    ⟨.polynomial 88,[32, 46, 238, 140, 41],⟨areaIndex (4,6,7),true,(111881/500000)⟩⟩, ⟨.polynomial 89,[0, 221, 154, 47, 24],⟨areaIndex (6,7,9),true,(1887/15625)⟩⟩,
    ⟨.polynomial 105,[259, 22, 254, 16, 15],⟨areaIndex (2,7,8),true,(62349/500000)⟩⟩, ⟨.polynomial 90,[260, 50, 0, 243, 30],⟨areaIndex (2,5,7),true,(84671/500000)⟩⟩,
    ⟨.polynomial 106,[261, 50, 1, 242, 31],⟨areaIndex (2,6,7),true,(61033/500000)⟩⟩, ⟨.polynomial 92,[17, 51, 243, 25, 36],⟨areaIndex (3,7,8),true,(4779/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4779/40000)⟩, ⟨areaIndex (2,6,7),true,(61033/500000)⟩, ⟨areaIndex (2,5,7),true,(84671/500000)⟩,
    ⟨areaIndex (2,7,8),true,(62349/500000)⟩, ⟨areaIndex (6,7,9),true,(1887/15625)⟩, ⟨areaIndex (4,6,7),true,(111881/500000)⟩,
    ⟨areaIndex (3,1,6),true,(228553/1000000)⟩, ⟨areaIndex (2,1,6),true,(21991/100000)⟩, ⟨areaIndex (1,6,7),true,(111199/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(167691/1000000)⟩, ⟨areaIndex (0,1,8),true,(186039/1000000)⟩, ⟨areaIndex (0,3,1),true,(99849/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 92,[18, 52, 244, 26, 33],⟨areaIndex (4,6,7),true,(233113/1000000)⟩⟩, ⟨.polynomial 21,[46, 10, 11, 147, 211],⟨areaIndex (0,6,8),true,(42691/200000)⟩⟩,
    ⟨.polynomial 22,[12, 28, 269, 240, 222],⟨areaIndex (1,7,8),true,(10369/62500)⟩⟩, ⟨.polynomial 93,[39, 229, 37, 238, 32],⟨areaIndex (3,8,9),true,(25763/200000)⟩⟩,
    ⟨.polynomial 94,[35, 13, 242, 16, 33],⟨areaIndex (5,1,8),true,(225149/500000)⟩⟩, ⟨.polynomial 67,[36, 2, 31, 0, 215],⟨areaIndex (5,7,8),true,(295713/1000000)⟩⟩,
    ⟨.polynomial 68,[152, 3, 32, 15, 216],⟨areaIndex (6,7,8),true,(20401/125000)⟩⟩, ⟨.polynomial 24,[245, 233, 242, 16, 36],⟨areaIndex (1,8,9),true,(167923/1000000)⟩⟩,
    ⟨.polynomial 28,[25, 234, 48, 243, 35],⟨areaIndex (2,8,9),true,(143349/1000000)⟩⟩, ⟨.polynomial 29,[257, 235, 41, 244, 222],⟨areaIndex (4,6,9),true,(46979/200000)⟩⟩,
    ⟨.polynomial 69,[159, 241, 245, 34, 97],⟨areaIndex (4,5,9),true,(158221/500000)⟩⟩, ⟨.polynomial 71,[40, 237],⟨areaIndex (3,6,8),false,(727/1600)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(727/1600)⟩, ⟨areaIndex (4,5,9),true,(158221/500000)⟩, ⟨areaIndex (4,6,9),true,(46979/200000)⟩,
    ⟨areaIndex (2,8,9),true,(143349/1000000)⟩, ⟨areaIndex (1,8,9),true,(167923/1000000)⟩, ⟨areaIndex (6,7,8),true,(20401/125000)⟩,
    ⟨areaIndex (5,7,8),true,(295713/1000000)⟩, ⟨areaIndex (5,1,8),true,(225149/500000)⟩, ⟨areaIndex (3,8,9),true,(25763/200000)⟩,
    ⟨areaIndex (1,7,8),true,(10369/62500)⟩, ⟨areaIndex (0,6,8),true,(42691/200000)⟩, ⟨areaIndex (4,6,7),true,(233113/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 42,[286, 285, 25],⟨areaIndex (0,4,5),true,(360299/1000000)⟩⟩, ⟨.polynomial 95,[286, 11, 25],⟨areaIndex (0,5,8),true,(497009/1000000)⟩⟩,
    ⟨.polynomial 107,[57, 21, 253],⟨areaIndex (2,4,1),true,(174963/250000)⟩⟩, ⟨.polynomial 96,[273, 16, 14],⟨areaIndex (2,4,6),true,(448179/1000000)⟩⟩,
    ⟨.polynomial 44,[33, 7, 251],⟨areaIndex (2,4,8),true,(24033/62500)⟩⟩, ⟨.polynomial 97,[19, 20, 11],⟨areaIndex (2,5,8),true,(589753/1000000)⟩⟩,
    ⟨.polynomial 76,[56, 24, 257],⟨areaIndex (3,4,1),true,(735823/1000000)⟩⟩, ⟨.polynomial 77,[37, 263, 18],⟨areaIndex (3,4,6),true,(467429/1000000)⟩⟩,
    ⟨.polynomial 77,[35, 38, 264],⟨areaIndex (4,6,7),false,(388139/1000000)⟩⟩, ⟨.polynomial 45,[269, 17, 256],⟨areaIndex (3,4,8),true,(62963/200000)⟩⟩,
    ⟨.polynomial 78,[43, 22, 19],⟨areaIndex (3,1,8),true,(431109/1000000)⟩⟩, ⟨.polynomial 79,[267, 23, 16],⟨areaIndex (3,6,8),true,(375683/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(375683/1000000)⟩, ⟨areaIndex (3,1,8),true,(431109/1000000)⟩, ⟨areaIndex (3,4,8),true,(62963/200000)⟩,
    ⟨areaIndex (4,6,7),false,(388139/1000000)⟩, ⟨areaIndex (3,4,6),true,(467429/1000000)⟩, ⟨areaIndex (3,4,1),true,(735823/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(589753/1000000)⟩, ⟨areaIndex (2,4,8),true,(24033/62500)⟩, ⟨areaIndex (2,4,6),true,(448179/1000000)⟩,
    ⟨areaIndex (2,4,1),true,(174963/250000)⟩, ⟨areaIndex (0,5,8),true,(497009/1000000)⟩, ⟨areaIndex (0,4,5),true,(360299/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 79,[12, 268, 17],⟨areaIndex (3,7,8),false,(198167/1000000)⟩⟩, ⟨.polynomial 80,[269, 266, 29],⟨areaIndex (3,6,9),true,(19173/62500)⟩⟩,
    ⟨.polynomial 1,[15, 261, 257],⟨areaIndex (4,5,8),true,(251221/500000)⟩⟩, ⟨.polynomial 99,[266, 26, 35],⟨areaIndex (4,1,7),true,(6833/15625)⟩⟩,
    ⟨.polynomial 2,[238, 267, 37],⟨areaIndex (4,6,8),false,(11817/25000)⟩⟩, ⟨.polynomial 3,[239, 264, 21],⟨areaIndex (4,1,9),false,(7382/15625)⟩⟩,
    ⟨.polynomial 4,[0, 269, 259],⟨areaIndex (4,6,9),false,(17903/62500)⟩⟩, ⟨.polynomial 47,[21, 266, 257],⟨areaIndex (4,6,8),true,(84179/200000)⟩⟩,
    ⟨.polynomial 48,[46, 267, 257],⟨areaIndex (4,7,8),true,(76591/250000)⟩⟩, ⟨.polynomial 6,[314, 18, 313, 55, 257],⟨areaIndex (2,3,1),true,(60941/500000)⟩⟩,
    ⟨.polynomial 100,[297, 12, 296, 52, 9],⟨areaIndex (2,3,4),true,(107031/500000)⟩⟩, ⟨.polynomial 52,[0, 7, 293, 16, 253],⟨areaIndex (3,4,7),true,(163621/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(163621/1000000)⟩, ⟨areaIndex (2,3,4),true,(107031/500000)⟩, ⟨areaIndex (2,3,1),true,(60941/500000)⟩,
    ⟨areaIndex (4,7,8),true,(76591/250000)⟩, ⟨areaIndex (4,6,8),true,(84179/200000)⟩, ⟨areaIndex (4,6,9),false,(17903/62500)⟩,
    ⟨areaIndex (4,1,9),false,(7382/15625)⟩, ⟨areaIndex (4,6,8),false,(11817/25000)⟩, ⟨areaIndex (4,1,7),true,(6833/15625)⟩,
    ⟨areaIndex (4,5,8),true,(251221/500000)⟩, ⟨areaIndex (3,6,9),true,(19173/62500)⟩, ⟨areaIndex (3,7,8),false,(198167/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 102,[20, 9, 19, 49, 7],⟨areaIndex (2,4,5),true,(618191/1000000)⟩⟩, ⟨.polynomial 84,[17, 275, 15, 276, 8],⟨areaIndex (3,4,1),true,(74823/100000)⟩⟩,
    ⟨.polynomial 84,[254, 9, 16, 277, 276],⟨areaIndex (3,4,6),false,(123069/200000)⟩⟩, ⟨.polynomial 57,[26, 295, 312, 2, 262],⟨areaIndex (4,5,6),true,(97837/500000)⟩⟩,
    ⟨.polynomial 103,[313, 22, 26, 296, 263],⟨areaIndex (5,6,8),true,(108663/500000)⟩⟩, ⟨.polynomial 86,[321, 3, 316, 7, 259],⟨areaIndex (0,3,1),true,(104599/1000000)⟩⟩,
    ⟨.polynomial 87,[0, 280, 317, 19, 258],⟨areaIndex (0,1,8),true,(99891/500000)⟩⟩, ⟨.polynomial 13,[282, 35, 281, 272, 13],⟨areaIndex (1,6,8),true,(169667/1000000)⟩⟩,
    ⟨.polynomial 64,[24, 273, 18, 283, 13],⟨areaIndex (3,1,6),true,(50271/200000)⟩⟩, ⟨.polynomial 108,[0, 38, 289, 1, 33],⟨areaIndex (1,6,7),true,(125011/1000000)⟩⟩,
    ⟨.polynomial 92,[10, 39, 290, 13, 25],⟨areaIndex (3,7,8),true,(142207/1000000)⟩⟩, ⟨.polynomial 92,[11, 40, 291, 14, 22],⟨areaIndex (4,6,7),true,(278533/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(278533/1000000)⟩, ⟨areaIndex (3,7,8),true,(142207/1000000)⟩, ⟨areaIndex (1,6,7),true,(125011/1000000)⟩,
    ⟨areaIndex (3,1,6),true,(50271/200000)⟩, ⟨areaIndex (1,6,8),true,(169667/1000000)⟩, ⟨areaIndex (0,1,8),true,(99891/500000)⟩,
    ⟨areaIndex (0,3,1),true,(104599/1000000)⟩, ⟨areaIndex (5,6,8),true,(108663/500000)⟩, ⟨areaIndex (4,5,6),true,(97837/500000)⟩,
    ⟨areaIndex (3,4,6),false,(123069/200000)⟩, ⟨areaIndex (3,4,1),true,(74823/100000)⟩, ⟨areaIndex (2,4,5),true,(618191/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 22,[5, 15, 315, 286, 268],⟨areaIndex (1,7,8),true,(86667/500000)⟩⟩, ⟨.polynomial 109,[27, 8, 25, 22, 20],⟨areaIndex (3,5,8),true,(544081/1000000)⟩⟩,
    ⟨.polynomial 93,[28, 276, 26, 285, 21],⟨areaIndex (3,8,9),true,(27171/200000)⟩⟩, ⟨.polynomial 68,[19, 2, 18, 7, 261],⟨areaIndex (6,7,8),true,(170357/1000000)⟩⟩,
    ⟨.polynomial 110,[2, 283],⟨areaIndex (4,5,8),true,(66381/125000)⟩⟩, ⟨.polynomial 71,[24, 279],⟨areaIndex (3,6,8),false,(1117/2500)⟩⟩,
    ⟨.polynomial 42,[328, 327, 14],⟨areaIndex (0,4,5),true,(190837/500000)⟩⟩, ⟨.polynomial 76,[35, 10, 294],⟨areaIndex (3,4,1),true,(101473/125000)⟩⟩,
    ⟨.polynomial 77,[20, 300, 8],⟨areaIndex (3,4,6),true,(267577/500000)⟩⟩, ⟨.polynomial 45,[305, 6, 292],⟨areaIndex (3,4,8),true,(64371/200000)⟩⟩,
    ⟨.polynomial 79,[302, 11, 6],⟨areaIndex (3,6,8),true,(101391/250000)⟩⟩, ⟨.polynomial 79,[5, 303, 7],⟨areaIndex (3,7,8),false,(183443/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(183443/1000000)⟩, ⟨areaIndex (3,6,8),true,(101391/250000)⟩, ⟨areaIndex (3,4,8),true,(64371/200000)⟩,
    ⟨areaIndex (3,4,6),true,(267577/500000)⟩, ⟨areaIndex (3,4,1),true,(101473/125000)⟩, ⟨areaIndex (0,4,5),true,(190837/500000)⟩,
    ⟨areaIndex (3,6,8),false,(1117/2500)⟩, ⟨areaIndex (4,5,8),true,(66381/125000)⟩, ⟨areaIndex (6,7,8),true,(170357/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(27171/200000)⟩, ⟨areaIndex (3,5,8),true,(544081/1000000)⟩, ⟨areaIndex (1,7,8),true,(86667/500000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 99,[299, 12, 14],⟨areaIndex (4,1,7),true,(15517/31250)⟩⟩, ⟨.polynomial 2,[271, 300, 17],⟨areaIndex (4,6,8),false,(29419/62500)⟩⟩,
    ⟨.polynomial 100,[325, 4, 324, 26, 2],⟨areaIndex (2,3,4),true,(246121/1000000)⟩⟩, ⟨.polynomial 101,[24, 3, 5, 307, 4],⟨areaIndex (3,4,7),false,(102263/500000)⟩⟩,
    ⟨.polynomial 52,[1, 3, 322, 8, 0],⟨areaIndex (2,4,1),true,(966653/1000000)⟩⟩, ⟨.polynomial 52,[283, 1, 2, 4, 323],⟨areaIndex (3,4,1),false,(86391/100000)⟩⟩,
    ⟨.polynomial 9,[3, 304, 1, 8, 0],⟨areaIndex (2,4,8),true,(557847/1000000)⟩⟩, ⟨.polynomial 111,[4, 19, 325, 10, 3],⟨areaIndex (2,4,6),true,(289259/500000)⟩⟩,
    ⟨.polynomial 102,[0, 15, 1, 28, 6],⟨areaIndex (2,4,5),true,(884583/1000000)⟩⟩, ⟨.polynomial 102,[288, 7, 1, 16, 2],⟨areaIndex (4,5,6),false,(205561/1000000)⟩⟩,
    ⟨.polynomial 57,[15, 326, 343, 1, 0],⟨areaIndex (0,2,5),true,(7161/12500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(7161/12500)⟩, ⟨areaIndex (4,5,6),false,(205561/1000000)⟩, ⟨areaIndex (2,4,5),true,(884583/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(289259/500000)⟩, ⟨areaIndex (2,4,8),true,(557847/1000000)⟩, ⟨areaIndex (3,4,1),false,(86391/100000)⟩,
    ⟨areaIndex (2,4,1),true,(966653/1000000)⟩, ⟨areaIndex (3,4,7),false,(102263/500000)⟩, ⟨areaIndex (2,3,4),true,(246121/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(29419/62500)⟩, ⟨areaIndex (4,1,7),true,(15517/31250)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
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
  exact false_of_endpoints (l := 0) (u := 294)
    (index := areaIndex (0,2,5)) (low := (7161/12500)) (high := (2063683/4437500)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rppmppppmpmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
