module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpmmpm

/-! Scalar-area row `rmmpmpmmpmmpm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpmmpm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,8),false,(3716561/5123000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,6,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,1,9),true,(279/1000)⟩,
    ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
    ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(279/1000)⟩,
    ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,8) false ((3716561/5123000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC031 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,4) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,2,5) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,2,8) 9)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,3,8) 9)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (0,4,8) 6)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.fan (3,1,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,5,6,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,0,5,6,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause12 : Clause := [(rel12.index facts false).getD []]

def rel13 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨6,0,2,5,8⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨6,0,3,5,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨7,0,2,4,5⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨7,0,2,5,8⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,0,3,5,6⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,0,3,4,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause28 : Clause := [(rel28.index facts false).getD []]

def rel29 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause32 : Clause := [(rel32.index facts false).getD []]

def rel33 : Relation := (.quad (0,9,8,4) [6] true)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,4,6) [9] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.quad (4,5,9,8) [6] false)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.quad (4,7,9,8) [6] false)

def clause37 : Clause := [(rel37.index facts true).getD []]

def terms38 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms39 : SignedPoly := [(-5,[(0,9,3)]), (-3,[(0,9,4)]), (-3,[(0,9,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply signed_clause hs terms39 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 9)).1
  change min (3*sarea (W 0) (W 9) (W 3)) (5*sarea (W 0) (W 9) (W 3)) + min (3*sarea (W 0) (W 9) (W 4)) (5*sarea (W 0) (W 9) (W 4)) + min (3*sarea (W 0) (W 9) (W 8)) (5*sarea (W 0) (W 9) (W 8)) ≤ 11*sarea (W 0) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 9) (W 3) ≤ 3*sarea (W 0) (W 9) (W 3) := by
    have hd : sarea (W 0) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 9) (W 4) ≤ 5*sarea (W 0) (W 9) (W 4) := by
    have hd : 0 < sarea (W 0) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 0) (W 9) (W 8) ≤ 5*sarea (W 0) (W 9) (W 8) := by
    have hd : 0 < sarea (W 0) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms40 : SignedPoly := [(-5,[(5,9,3)]), (-3,[(5,9,4)]), (-3,[(5,9,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply signed_clause hs terms40 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 9)).1
  change min (3*sarea (W 5) (W 9) (W 3)) (5*sarea (W 5) (W 9) (W 3)) + min (3*sarea (W 5) (W 9) (W 4)) (5*sarea (W 5) (W 9) (W 4)) + min (3*sarea (W 5) (W 9) (W 8)) (5*sarea (W 5) (W 9) (W 8)) ≤ 11*sarea (W 5) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 9) (W 3) ≤ 3*sarea (W 5) (W 9) (W 3) := by
    have hd : sarea (W 5) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 9) (W 4) ≤ 5*sarea (W 5) (W 9) (W 4) := by
    have hd : 0 < sarea (W 5) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (5,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 5) (W 9) (W 8) ≤ 5*sarea (W 5) (W 9) (W 8) := by
    have hd : 0 < sarea (W 5) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (5,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms41 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply signed_clause hs terms41 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 9)).1
  change min (3*sarea (W 7) (W 9) (W 3)) (5*sarea (W 7) (W 9) (W 3)) + min (3*sarea (W 7) (W 9) (W 4)) (5*sarea (W 7) (W 9) (W 4)) + min (3*sarea (W 7) (W 9) (W 8)) (5*sarea (W 7) (W 9) (W 8)) ≤ 11*sarea (W 7) (W 9) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 9) (W 3) ≤ 3*sarea (W 7) (W 9) (W 3) := by
    have hd : sarea (W 7) (W 9) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 9) (W 4) ≤ 5*sarea (W 7) (W 9) (W 4) := by
    have hd : 0 < sarea (W 7) (W 9) (W 4) := (show OrientHolds true (Bracket.eval W (7,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhR : 3*sarea (W 7) (W 9) (W 8) ≤ 5*sarea (W 7) (W 9) (W 8) := by
    have hd : 0 < sarea (W 7) (W 9) (W 8) := (show OrientHolds true (Bracket.eval W (7,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, min_eq_right hhC, min_eq_left hhE, min_eq_left hhR] at hb
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel42 : Relation := (.fan (0,4,5) 7)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (0,4,1) 7)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (0,5,9) 7)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (0,1,8) 7)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (2,4,5) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (2,1,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (2,6,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (2,7,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (3,4,8) 9)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.fan (3,1,9) 7)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (3,6,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (3,7,8) 9)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (4,1,8) 6)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.plucker ⟨0,2,3,1,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨0,2,6,7,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨4,0,5,6,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨5,0,2,4,7⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨1,3,6,8,9⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨8,0,3,1,6⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨9,0,1,6,8⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.fan (0,3,5) 7)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.fan (0,4,9) 6)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (0,1,9) 7)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (2,4,8) 9)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (2,5,1) 7)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.fan (2,5,8) 9)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.fan (2,1,9) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (3,4,5) 6)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.fan (3,5,8) 9)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.fan (4,5,9) 6)

def clause78 : Clause := [(rel78.index facts true).getD []]

def rel79 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨2,0,5,6,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨3,0,2,5,9⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨3,5,1,6,8⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨5,0,2,6,7⟩)

def clause84 : Clause := [(rel84.index facts false).getD []]

def rel85 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.fan (0,5,6) 7)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.fan (3,1,6) 7)

def clause89 : Clause := [(rel89.index facts false).getD []]

def rel90 : Relation := (.fan (4,1,9) 6)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause92 : Clause := [(rel92.index facts false).getD []]

def rel93 : Relation := (.plucker ⟨0,2,5,7,8⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.plucker ⟨2,0,1,7,8⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨3,0,2,6,9⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨4,0,2,5,6⟩)

def clause97 : Clause := [(rel97.index facts true).getD []]

def rel98 : Relation := (.plucker ⟨8,0,2,5,9⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.fan (4,5,8) 6)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨2,0,3,5,9⟩)

def clause100 : Clause := [(rel100.index facts false).getD []]

def rel101 : Relation := (.plucker ⟨2,0,3,6,9⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.plucker ⟨4,0,2,6,8⟩)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.plucker ⟨8,0,2,7,9⟩)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause104 : Clause := [(rel104.index facts false).getD []]

def terms105 : SignedPoly := [(-5,[(5,8,3)]), (-3,[(5,8,4)]), (11,[(5,8,9)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply signed_clause hs terms105 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).1
  change min (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + min (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + min (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) ≤ 11*sarea (W 5) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel106 : Relation := (.plucker ⟨5,0,2,7,8⟩)

def clause106 : Clause := [(rel106.index facts true).getD []]

def rel107 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause107 : Clause := [(rel107.index facts false).getD []]

def rel108 : Relation := (.fan (3,5,1) 7)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨0,2,6,8,9⟩)

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.plucker ⟨6,0,5,8,9⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨8,0,2,5,6⟩)

def clause111 : Clause := [(rel111.index facts true).getD []]

def rel112 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨9,0,5,6,8⟩)

def clause113 : Clause := [(rel113.index facts false).getD []]

def rel114 : Relation := (.plucker ⟨9,5,6,7,8⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.fan (4,7,9) 6)

def clause115 : Clause := [(rel115.index facts true).getD []]

def rel116 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨5,2,6,8,9⟩)

def clause117 : Clause := [(rel117.index facts true).getD []]

def rel118 : Relation := (.plucker ⟨6,0,4,5,9⟩)

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.fan (0,5,8) 7)

def clause119 : Clause := [(rel119.index facts false).getD []]

def rel120 : Relation := (.plucker ⟨8,0,2,4,5⟩)

def clause120 : Clause := [(rel120.index facts false).getD []]

def rel121 : Relation := (.plucker ⟨2,0,4,5,8⟩)

def clause121 : Clause := [(rel121.index facts true).getD []]

def rel122 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause122 : Clause := [(rel122.index facts false).getD []]

def rel123 : Relation := (.plucker ⟨4,0,5,6,8⟩)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.plucker ⟨5,2,4,6,8⟩)

def clause124 : Clause := [(rel124.index facts true).getD []]

def rel125 : Relation := (.plucker ⟨6,0,2,4,5⟩)

def clause125 : Clause := [(rel125.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 false (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 false (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [6] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause38_holds p hs,
    clause39_holds p hs,
    clause40_holds p hs,
    clause41_holds p hs,
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 true (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 true (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 false (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 false (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 false (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 true (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 false (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 false (by decide) (by decide +kernel),
    clause105_holds p hs,
    equation_clause hs rel106 true (by decide) (by decide +kernel),
    equation_clause hs rel107 false (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 true (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 false (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 true (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 true (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 false (by decide) (by decide +kernel),
    equation_clause hs rel120 false (by decide) (by decide +kernel),
    equation_clause hs rel121 true (by decide) (by decide +kernel),
    equation_clause hs rel122 false (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 true (by decide) (by decide +kernel),
    equation_clause hs rel125 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[18, 75, 56],⟨areaIndex (0,2,6),false,(244573/500000)⟩⟩, ⟨.polynomial 1,[18, 71, 54],⟨areaIndex (0,2,7),false,(17441/62500)⟩⟩,
    ⟨.polynomial 2,[18, 63, 51],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 3,[18, 64, 40],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 4,[18, 79, 34],⟨areaIndex (0,6,8),false,(269733/500000)⟩⟩, ⟨.polynomial 5,[11, 42, 26],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 6,[89, 70, 86, 77, 19],⟨areaIndex (0,2,6),true,(126807/1000000)⟩⟩, ⟨.polynomial 7,[91, 46, 85, 66, 22],⟨areaIndex (2,3,1),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 8,[87, 46, 85, 51, 15],⟨areaIndex (0,3,6),true,(34497/250000)⟩⟩, ⟨.polynomial 9,[1, 55, 68, 56, 15],⟨areaIndex (2,3,4),true,(3967/31250)⟩⟩,
    ⟨.polynomial 10,[58, 49, 56, 54, 19],⟨areaIndex (3,5,8),true,(56239/200000)⟩⟩, ⟨.polynomial 11,[59, 48, 56, 0, 19],⟨areaIndex (3,5,9),true,(7639/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(7639/50000)⟩, ⟨areaIndex (3,5,8),true,(56239/200000)⟩, ⟨areaIndex (2,3,4),true,(3967/31250)⟩,
    ⟨areaIndex (0,3,6),true,(34497/250000)⟩, ⟨areaIndex (2,3,1),true,(132727/1000000)⟩, ⟨areaIndex (0,2,6),true,(126807/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (0,6,8),false,(269733/500000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩,
    ⟨areaIndex (0,2,9),false,(201669/500000)⟩, ⟨areaIndex (0,2,7),false,(17441/62500)⟩, ⟨areaIndex (0,2,6),false,(244573/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[59, 49, 57, 51, 20],⟨areaIndex (3,1,9),true,(75709/200000)⟩⟩, ⟨.polynomial 13,[89, 69, 88, 70, 31],⟨areaIndex (4,1,6),true,(33507/250000)⟩⟩,
    ⟨.polynomial 14,[4, 41, 68, 59, 22],⟨areaIndex (2,4,9),true,(13839/125000)⟩⟩, ⟨.polynomial 15,[59, 48, 54, 51, 24],⟨areaIndex (5,1,8),true,(29497/200000)⟩⟩,
    ⟨.polynomial 16,[63, 38, 56, 48, 10],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩, ⟨.polynomial 17,[57, 38, 56, 39, 11],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩,
    ⟨.polynomial 18,[11, 43, 89, 69, 13],⟨areaIndex (2,5,6),true,(166153/1000000)⟩⟩, ⟨.polynomial 19,[10, 44, 90, 57, 14],⟨areaIndex (3,5,6),true,(2101/12500)⟩⟩,
    ⟨.polynomial 20,[94, 73, 90, 75, 18],⟨areaIndex (4,5,7),true,(4959/40000)⟩⟩, ⟨.polynomial 21,[91, 71, 84, 74, 19],⟨areaIndex (5,7,8),true,(4959/40000)⟩⟩,
    ⟨.polynomial 22,[95, 59, 83, 68, 26],⟨areaIndex (0,3,8),true,(837/2500)⟩⟩, ⟨.polynomial 23,[0, 48, 92, 61, 30],⟨areaIndex (0,6,8),true,(144887/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(144887/1000000)⟩, ⟨areaIndex (0,3,8),true,(837/2500)⟩, ⟨areaIndex (5,7,8),true,(4959/40000)⟩,
    ⟨areaIndex (4,5,7),true,(4959/40000)⟩, ⟨areaIndex (3,5,6),true,(2101/12500)⟩, ⟨areaIndex (2,5,6),true,(166153/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (5,1,8),true,(29497/200000)⟩,
    ⟨areaIndex (2,4,9),true,(13839/125000)⟩, ⟨areaIndex (4,1,6),true,(33507/250000)⟩, ⟨areaIndex (3,1,9),true,(75709/200000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[70, 8, 63, 58, 31],⟨areaIndex (4,1,8),true,(312137/1000000)⟩⟩, ⟨.polynomial 25,[64, 50, 63, 9, 32],⟨areaIndex (1,6,8),true,(140517/1000000)⟩⟩,
    ⟨.polynomial 26,[98, 75, 87, 11, 30],⟨areaIndex (0,2,9),true,(233827/1000000)⟩⟩, ⟨.polynomial 27,[99, 64, 88, 72, 23],⟨areaIndex (4,8,9),true,(94669/1000000)⟩⟩,
    ⟨.polynomial 27,[24, 32, 89, 73, 65],⟨areaIndex (0,4,9),false,(516067/1000000)⟩⟩, ⟨.polynomial 28,[97, 66, 90, 17, 25],⟨areaIndex (5,8,9),true,(54941/500000)⟩⟩,
    ⟨.polynomial 29,[96, 67, 91, 17, 26],⟨areaIndex (1,8,9),true,(167337/1000000)⟩⟩, ⟨.polynomial 30,[89, 3, 80, 76, 36],⟨areaIndex (2,4,9),true,(112601/1000000)⟩⟩,
    ⟨.polynomial 31,[0, 51, 81, 60, 36],⟨areaIndex (2,7,9),true,(2937/12500)⟩⟩, ⟨.polynomial 32,[78, 53, 70, 62, 37],⟨areaIndex (3,6,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 33,[38],⟨areaIndex (0,4,9),true,(147/500)⟩⟩, ⟨.polynomial 34,[43],⟨areaIndex (3,4,6),true,(27/250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(27/250)⟩, ⟨areaIndex (0,4,9),true,(147/500)⟩, ⟨areaIndex (3,6,9),true,(279/2500)⟩,
    ⟨areaIndex (2,7,9),true,(2937/12500)⟩, ⟨areaIndex (2,4,9),true,(112601/1000000)⟩, ⟨areaIndex (1,8,9),true,(167337/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(54941/500000)⟩, ⟨areaIndex (0,4,9),false,(516067/1000000)⟩, ⟨areaIndex (4,8,9),true,(94669/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(233827/1000000)⟩, ⟨areaIndex (1,6,8),true,(140517/1000000)⟩, ⟨areaIndex (4,1,8),true,(312137/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 35,[44],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩, ⟨.polynomial 36,[41],⟨areaIndex (4,5,9),true,(147/500)⟩⟩,
    ⟨.polynomial 37,[42],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.polynomial 38,[54, 100],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.polynomial 39,[5, 101],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[33, 98, 93, 44, 43, 42, 41],⟨areaIndex (2,1,9),true,(3511/8000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[102, 98, 93, 45, 44, 43, 42],⟨areaIndex (2,6,9),true,(143727/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[85, 22, 21, 46, 45, 44, 43],⟨areaIndex (5,7,9),true,(21979/200000)⟩⟩,
    ⟨.polynomial 40,[6, 14],⟨areaIndex (3,5,9),true,(242329/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[51, 20, 48, 47, 46, 45],⟨areaIndex (1,8,9),false,(278571/1000000)⟩⟩,
    ⟨.polynomial 41,[7, 65],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 2,[20, 108, 96],⟨areaIndex (0,2,8),true,(419827/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(419827/1000000)⟩, ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (1,8,9),false,(278571/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(242329/1000000)⟩, ⟨areaIndex (5,7,9),true,(21979/200000)⟩, ⟨areaIndex (2,6,9),true,(143727/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(3511/8000)⟩, ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (4,5,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 3,[7, 109, 85],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩, ⟨.polynomial 42,[123, 119, 28],⟨areaIndex (0,4,5),true,(12399/40000)⟩⟩,
    ⟨.polynomial 43,[124, 117, 33],⟨areaIndex (0,4,1),true,(333343/1000000)⟩⟩, ⟨.polynomial 4,[126, 27, 81],⟨areaIndex (0,4,8),true,(330887/1000000)⟩⟩,
    ⟨.polynomial 4,[12, 127, 82],⟨areaIndex (0,6,8),false,(392067/1000000)⟩⟩, ⟨.polynomial 44,[123, 115, 9],⟨areaIndex (0,5,9),true,(59179/200000)⟩⟩,
    ⟨.polynomial 45,[121, 117, 36],⟨areaIndex (0,1,8),true,(38147/125000)⟩⟩, ⟨.polynomial 46,[111, 36, 90],⟨areaIndex (2,4,5),true,(352153/1000000)⟩⟩,
    ⟨.polynomial 47,[14, 105, 25],⟨areaIndex (2,1,8),true,(174803/250000)⟩⟩, ⟨.polynomial 48,[14, 106, 77],⟨areaIndex (2,6,8),true,(329727/1000000)⟩⟩,
    ⟨.polynomial 49,[25, 107, 77],⟨areaIndex (2,7,8),true,(2631/6250)⟩⟩, ⟨.polynomial 50,[104, 96, 31],⟨areaIndex (3,4,8),true,(280669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(280669/1000000)⟩, ⟨areaIndex (2,7,8),true,(2631/6250)⟩, ⟨areaIndex (2,6,8),true,(329727/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(174803/250000)⟩, ⟨areaIndex (2,4,5),true,(352153/1000000)⟩, ⟨areaIndex (0,1,8),true,(38147/125000)⟩,
    ⟨areaIndex (0,5,9),true,(59179/200000)⟩, ⟨areaIndex (0,6,8),false,(392067/1000000)⟩, ⟨areaIndex (0,4,8),true,(330887/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(333343/1000000)⟩, ⟨areaIndex (0,4,5),true,(12399/40000)⟩, ⟨areaIndex (0,3,8),true,(2091/5000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 5,[66, 97, 29],⟨areaIndex (3,1,9),false,(2699/5000)⟩⟩, ⟨.polynomial 51,[101, 14, 83],⟨areaIndex (3,1,9),true,(2091/5000)⟩⟩,
    ⟨.polynomial 51,[1, 102, 84],⟨areaIndex (3,7,9),false,(1769/5000)⟩⟩, ⟨.polynomial 52,[29, 100, 83],⟨areaIndex (3,6,8),true,(186/625)⟩⟩,
    ⟨.polynomial 53,[17, 101, 83],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩, ⟨.polynomial 54,[51, 95, 39],⟨areaIndex (4,1,8),true,(73509/200000)⟩⟩,
    ⟨.polynomial 55,[150, 132, 148, 25, 63],⟨areaIndex (0,3,1),true,(11787/100000)⟩⟩, ⟨.polynomial 6,[150, 43, 19, 138, 80],⟨areaIndex (0,2,6),true,(77/400)⟩⟩,
    ⟨.polynomial 56,[149, 44, 20, 133, 67],⟨areaIndex (0,7,8),true,(107367/1000000)⟩⟩, ⟨.polynomial 7,[153, 108, 2, 128, 84],⟨areaIndex (2,3,1),true,(136921/1000000)⟩⟩,
    ⟨.polynomial 8,[149, 6, 21, 50, 77],⟨areaIndex (0,3,6),true,(203843/1000000)⟩⟩, ⟨.polynomial 57,[4, 6, 22, 111, 77],⟨areaIndex (0,3,7),true,(110213/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(110213/1000000)⟩, ⟨areaIndex (0,3,6),true,(203843/1000000)⟩, ⟨areaIndex (2,3,1),true,(136921/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(107367/1000000)⟩, ⟨areaIndex (0,2,6),true,(77/400)⟩, ⟨areaIndex (0,3,1),true,(11787/100000)⟩,
    ⟨areaIndex (4,1,8),true,(73509/200000)⟩, ⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (3,6,8),true,(186/625)⟩,
    ⟨areaIndex (3,7,9),false,(1769/5000)⟩, ⟨areaIndex (3,1,9),true,(2091/5000)⟩, ⟨areaIndex (3,1,9),false,(2699/5000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 13,[21, 128, 147, 129, 90],⟨areaIndex (4,1,6),true,(70757/500000)⟩⟩, ⟨.polynomial 58,[23, 102, 148, 35, 44],⟨areaIndex (4,5,6),true,(108841/1000000)⟩⟩,
    ⟨.polynomial 59,[24, 127, 144, 18, 91],⟨areaIndex (4,5,7),true,(132409/1000000)⟩⟩, ⟨.polynomial 60,[5, 57, 18, 115, 81],⟨areaIndex (2,1,7),true,(101663/1000000)⟩⟩,
    ⟨.polynomial 15,[120, 10, 115, 112, 85],⟨areaIndex (5,1,8),true,(86537/500000)⟩⟩, ⟨.polynomial 61,[118, 46, 15, 51, 83],⟨areaIndex (1,6,9),true,(131791/1000000)⟩⟩,
    ⟨.polynomial 17,[118, 47, 117, 100, 17],⟨areaIndex (1,7,8),true,(37099/250000)⟩⟩, ⟨.polynomial 18,[11, 104, 150, 21, 26],⟨areaIndex (2,5,6),true,(280299/1000000)⟩⟩,
    ⟨.polynomial 19,[9, 105, 151, 16, 27],⟨areaIndex (3,5,6),true,(8129/31250)⟩⟩, ⟨.polynomial 21,[151, 22, 12, 134, 79],⟨areaIndex (5,7,8),true,(176073/1000000)⟩⟩,
    ⟨.polynomial 62,[45, 104, 122, 43, 19],⟨areaIndex (4,1,7),true,(183213/1000000)⟩⟩, ⟨.polynomial 22,[31, 120, 144, 23, 98],⟨areaIndex (4,8,9),true,(51569/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(51569/500000)⟩, ⟨areaIndex (4,1,7),true,(183213/1000000)⟩, ⟨areaIndex (5,7,8),true,(176073/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(8129/31250)⟩, ⟨areaIndex (2,5,6),true,(280299/1000000)⟩, ⟨areaIndex (1,7,8),true,(37099/250000)⟩,
    ⟨areaIndex (1,6,9),true,(131791/1000000)⟩, ⟨areaIndex (5,1,8),true,(86537/500000)⟩, ⟨areaIndex (2,1,7),true,(101663/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(132409/1000000)⟩, ⟨areaIndex (4,5,6),true,(108841/1000000)⟩, ⟨areaIndex (4,1,6),true,(70757/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 63,[35, 58, 29, 20, 90],⟨areaIndex (0,6,8),true,(46737/250000)⟩⟩, ⟨.polynomial 25,[124, 110, 21, 8, 92],⟨areaIndex (1,6,8),true,(154289/1000000)⟩⟩,
    ⟨.polynomial 64,[59, 131, 51, 144, 82],⟨areaIndex (2,4,9),true,(5373/40000)⟩⟩, ⟨.polynomial 26,[52, 136, 148, 0, 91],⟨areaIndex (0,2,9),true,(51399/200000)⟩⟩,
    ⟨.polynomial 28,[34, 125, 149, 43, 84],⟨areaIndex (5,8,9),true,(136971/1000000)⟩⟩, ⟨.polynomial 29,[155, 126, 150, 27, 43],⟨areaIndex (0,3,9),true,(232757/1000000)⟩⟩,
    ⟨.polynomial 29,[156, 127, 151, 28, 86],⟨areaIndex (1,8,9),true,(44357/250000)⟩⟩, ⟨.polynomial 65,[157, 111, 152, 13, 45],⟨areaIndex (0,6,9),true,(137141/1000000)⟩⟩,
    ⟨.polynomial 66,[150, 53, 59, 137, 29],⟨areaIndex (2,4,9),true,(69521/500000)⟩⟩, ⟨.polynomial 67,[0, 4, 142, 55, 97],⟨areaIndex (2,5,9),true,(299269/1000000)⟩⟩,
    ⟨.polynomial 31,[1, 113, 143, 55, 98],⟨areaIndex (2,7,9),true,(10393/40000)⟩⟩, ⟨.polynomial 68,[140, 6, 132, 57, 99],⟨areaIndex (3,5,9),true,(129291/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(129291/500000)⟩, ⟨areaIndex (2,7,9),true,(10393/40000)⟩, ⟨areaIndex (2,5,9),true,(299269/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(69521/500000)⟩, ⟨areaIndex (0,6,9),true,(137141/1000000)⟩, ⟨areaIndex (1,8,9),true,(44357/250000)⟩,
    ⟨areaIndex (0,3,9),true,(232757/1000000)⟩, ⟨areaIndex (5,8,9),true,(136971/1000000)⟩, ⟨areaIndex (0,2,9),true,(51399/200000)⟩,
    ⟨areaIndex (2,4,9),true,(5373/40000)⟩, ⟨areaIndex (1,6,8),true,(154289/1000000)⟩, ⟨areaIndex (0,6,8),true,(46737/250000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[24, 170, 27, 99, 98, 97, 96],⟨areaIndex (0,7,9),true,(25403/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[27, 154, 40, 100, 99, 98, 97],⟨areaIndex (2,1,9),true,(442203/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[158, 154, 40, 101, 100, 99, 98],⟨areaIndex (2,6,9),true,(157561/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[141, 24, 17, 102, 101, 100, 99],⟨areaIndex (5,7,9),true,(31601/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[106, 34, 103, 102, 101, 100],⟨areaIndex (1,8,9),false,(263459/1000000)⟩⟩, ⟨.polynomial 2,[13, 162, 150],⟨areaIndex (0,2,8),true,(88599/200000)⟩⟩,
    ⟨.polynomial 69,[30, 172, 144],⟨areaIndex (0,3,5),true,(296213/1000000)⟩⟩, ⟨.polynomial 3,[13, 164, 140],⟨areaIndex (0,3,8),true,(418757/1000000)⟩⟩,
    ⟨.polynomial 42,[178, 174, 29],⟨areaIndex (0,4,5),true,(318409/1000000)⟩⟩, ⟨.polynomial 43,[179, 172, 22],⟨areaIndex (0,4,1),true,(369213/1000000)⟩⟩,
    ⟨.polynomial 4,[181, 21, 136],⟨areaIndex (0,4,8),true,(93237/250000)⟩⟩, ⟨.polynomial 70,[182, 15, 136],⟨areaIndex (0,4,9),true,(323141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(323141/1000000)⟩, ⟨areaIndex (0,4,8),true,(93237/250000)⟩, ⟨areaIndex (0,4,1),true,(369213/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(318409/1000000)⟩, ⟨areaIndex (0,3,8),true,(418757/1000000)⟩, ⟨areaIndex (0,3,5),true,(296213/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(88599/200000)⟩, ⟨areaIndex (1,8,9),false,(263459/1000000)⟩, ⟨areaIndex (5,7,9),true,(31601/250000)⟩,
    ⟨areaIndex (2,6,9),true,(157561/1000000)⟩, ⟨areaIndex (2,1,9),true,(442203/1000000)⟩, ⟨areaIndex (0,7,9),true,(25403/250000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 44,[178, 11, 8],⟨areaIndex (0,5,9),true,(40127/125000)⟩⟩, ⟨.polynomial 45,[176, 40, 30],⟨areaIndex (0,1,8),true,(348763/1000000)⟩⟩,
    ⟨.polynomial 71,[177, 13, 132],⟨areaIndex (0,1,9),true,(71903/250000)⟩⟩, ⟨.polynomial 46,[167, 31, 37],⟨areaIndex (2,4,5),true,(24107/50000)⟩⟩,
    ⟨.polynomial 72,[19, 161, 28],⟨areaIndex (2,4,8),true,(16759/50000)⟩⟩, ⟨.polynomial 73,[166, 37, 139],⟨areaIndex (2,5,1),true,(287663/1000000)⟩⟩,
    ⟨.polynomial 74,[20, 163, 25],⟨areaIndex (2,5,8),true,(13231/25000)⟩⟩, ⟨.polynomial 47,[17, 164, 24],⟨areaIndex (2,1,8),true,(712631/1000000)⟩⟩,
    ⟨.polynomial 75,[40, 21, 138],⟨areaIndex (2,1,9),true,(56811/125000)⟩⟩, ⟨.polynomial 48,[18, 166, 137],⟨areaIndex (2,6,8),true,(343561/1000000)⟩⟩,
    ⟨.polynomial 76,[82, 37, 44],⟨areaIndex (3,4,5),true,(476969/1000000)⟩⟩, ⟨.polynomial 77,[23, 156, 30],⟨areaIndex (3,5,8),true,(488553/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(488553/1000000)⟩, ⟨areaIndex (3,4,5),true,(476969/1000000)⟩, ⟨areaIndex (2,6,8),true,(343561/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(56811/125000)⟩, ⟨areaIndex (2,1,8),true,(712631/1000000)⟩, ⟨areaIndex (2,5,8),true,(13231/25000)⟩,
    ⟨areaIndex (2,5,1),true,(287663/1000000)⟩, ⟨areaIndex (2,4,8),true,(16759/50000)⟩, ⟨areaIndex (2,4,5),true,(24107/50000)⟩,
    ⟨areaIndex (0,1,9),true,(71903/250000)⟩, ⟨areaIndex (0,1,8),true,(348763/1000000)⟩, ⟨areaIndex (0,5,9),true,(40127/125000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 5,[126, 157, 29],⟨areaIndex (3,1,9),false,(529709/1000000)⟩⟩, ⟨.polynomial 51,[0, 161, 143],⟨areaIndex (3,7,9),false,(343709/1000000)⟩⟩,
    ⟨.polynomial 78,[48, 151, 146],⟨areaIndex (4,5,9),true,(294841/1000000)⟩⟩, ⟨.polynomial 54,[50, 153, 37],⟨areaIndex (4,1,8),true,(388803/1000000)⟩⟩,
    ⟨.polynomial 79,[208, 14, 206, 20, 140],⟨areaIndex (0,3,1),true,(121117/1000000)⟩⟩, ⟨.polynomial 56,[206, 40, 23, 190, 124],⟨areaIndex (0,7,8),true,(119769/1000000)⟩⟩,
    ⟨.polynomial 80,[209, 8, 24, 46, 137],⟨areaIndex (0,2,6),true,(6137/25000)⟩⟩, ⟨.polynomial 81,[211, 31, 24, 185, 123],⟨areaIndex (2,3,5),true,(35297/250000)⟩⟩,
    ⟨.polynomial 7,[212, 167, 3, 187, 143],⟨areaIndex (2,3,1),true,(137469/1000000)⟩⟩, ⟨.polynomial 8,[26, 65, 25, 48, 136],⟨areaIndex (0,3,6),true,(131013/500000)⟩⟩,
    ⟨.polynomial 57,[5, 65, 26, 170, 136],⟨areaIndex (0,3,7),true,(4479/40000)⟩⟩, ⟨.polynomial 11,[12, 168, 176, 11, 139],⟨areaIndex (3,5,9),true,(65831/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(65831/250000)⟩, ⟨areaIndex (0,3,7),true,(4479/40000)⟩, ⟨areaIndex (0,3,6),true,(131013/500000)⟩,
    ⟨areaIndex (2,3,1),true,(137469/1000000)⟩, ⟨areaIndex (2,3,5),true,(35297/250000)⟩, ⟨areaIndex (0,2,6),true,(6137/25000)⟩,
    ⟨areaIndex (0,7,8),true,(119769/1000000)⟩, ⟨areaIndex (0,3,1),true,(121117/1000000)⟩, ⟨areaIndex (4,1,8),true,(388803/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(294841/1000000)⟩, ⟨areaIndex (3,7,9),false,(343709/1000000)⟩, ⟨areaIndex (3,1,9),false,(529709/1000000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 82,[176, 68, 51, 171, 139],⟨areaIndex (3,1,6),true,(350407/1000000)⟩⟩, ⟨.polynomial 83,[52, 68, 175, 69, 140],⟨areaIndex (3,6,7),true,(181429/1000000)⟩⟩,
    ⟨.polynomial 13,[28, 190, 209, 191, 152],⟨areaIndex (4,1,6),true,(29291/200000)⟩⟩, ⟨.polynomial 58,[30, 164, 210, 12, 106],⟨areaIndex (4,5,6),true,(110513/1000000)⟩⟩,
    ⟨.polynomial 59,[31, 189, 206, 24, 153],⟨areaIndex (4,5,7),true,(16009/100000)⟩⟩, ⟨.polynomial 84,[208, 190, 207, 57, 154],⟨areaIndex (5,6,7),true,(55923/500000)⟩⟩,
    ⟨.polynomial 60,[9, 59, 22, 178, 144],⟨areaIndex (2,1,7),true,(27081/250000)⟩⟩, ⟨.polynomial 85,[25, 15, 23, 175, 151],⟨areaIndex (5,1,8),true,(179853/1000000)⟩⟩,
    ⟨.polynomial 61,[7, 49, 78, 54, 146],⟨areaIndex (1,6,9),true,(79171/500000)⟩⟩, ⟨.polynomial 17,[181, 50, 180, 163, 20],⟨areaIndex (1,7,8),true,(76497/500000)⟩⟩,
    ⟨.polynomial 86,[217, 24, 57, 198, 141],⟨areaIndex (4,6,8),true,(1576/15625)⟩⟩, ⟨.polynomial 18,[16, 168, 214, 25, 90],⟨areaIndex (2,5,6),true,(302711/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(302711/1000000)⟩, ⟨areaIndex (4,6,8),true,(1576/15625)⟩, ⟨areaIndex (1,7,8),true,(76497/500000)⟩,
    ⟨areaIndex (1,6,9),true,(79171/500000)⟩, ⟨areaIndex (5,1,8),true,(179853/1000000)⟩, ⟨areaIndex (2,1,7),true,(27081/250000)⟩,
    ⟨areaIndex (5,6,7),true,(55923/500000)⟩, ⟨areaIndex (4,5,7),true,(16009/100000)⟩, ⟨areaIndex (4,5,6),true,(110513/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(29291/200000)⟩, ⟨areaIndex (3,6,7),true,(181429/1000000)⟩, ⟨areaIndex (3,1,6),true,(350407/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 19,[14, 169, 215, 80, 91],⟨areaIndex (3,5,6),true,(273929/1000000)⟩⟩, ⟨.polynomial 62,[108, 167, 185, 106, 23],⟨areaIndex (4,1,7),true,(11787/62500)⟩⟩,
    ⟨.polynomial 87,[39, 195, 207, 33, 162],⟨areaIndex (4,8,9),true,(22349/200000)⟩⟩, ⟨.polynomial 63,[43, 61, 37, 83, 153],⟨areaIndex (0,6,8),true,(42093/200000)⟩⟩,
    ⟨.polynomial 25,[187, 173, 84, 8, 155],⟨areaIndex (1,6,8),true,(156971/1000000)⟩⟩, ⟨.polynomial 64,[61, 194, 41, 207, 145],⟨areaIndex (2,4,9),true,(147637/1000000)⟩⟩,
    ⟨.polynomial 26,[42, 199, 211, 0, 154],⟨areaIndex (0,2,9),true,(141233/500000)⟩⟩, ⟨.polynomial 27,[43, 188, 212, 196, 155],⟨areaIndex (0,3,9),true,(62421/250000)⟩⟩,
    ⟨.polynomial 28,[43, 189, 213, 20, 148],⟨areaIndex (5,8,9),true,(148707/1000000)⟩⟩, ⟨.polynomial 29,[42, 190, 214, 91, 149],⟨areaIndex (1,8,9),true,(8981/50000)⟩⟩,
    ⟨.polynomial 65,[43, 174, 215, 13, 53],⟨areaIndex (0,6,9),true,(7871/50000)⟩⟩, ⟨.polynomial 66,[213, 116, 60, 200, 33],⟨areaIndex (2,4,9),true,(37463/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(37463/250000)⟩, ⟨areaIndex (0,6,9),true,(7871/50000)⟩, ⟨areaIndex (1,8,9),true,(8981/50000)⟩,
    ⟨areaIndex (5,8,9),true,(148707/1000000)⟩, ⟨areaIndex (0,3,9),true,(62421/250000)⟩, ⟨areaIndex (0,2,9),true,(141233/500000)⟩,
    ⟨areaIndex (2,4,9),true,(147637/1000000)⟩, ⟨areaIndex (1,6,8),true,(156971/1000000)⟩, ⟨areaIndex (0,6,8),true,(42093/200000)⟩,
    ⟨areaIndex (4,8,9),true,(22349/200000)⟩, ⟨areaIndex (4,1,7),true,(11787/62500)⟩, ⟨areaIndex (3,5,6),true,(273929/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 31,[0, 175, 205, 117, 160],⟨areaIndex (2,7,9),true,(266311/1000000)⟩⟩, ⟨.polynomial 68,[202, 4, 194, 34, 161],⟨areaIndex (3,5,9),true,(16633/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[27, 232, 32, 161, 160, 159, 158],⟨areaIndex (0,7,9),true,(4219/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[31, 47, 44, 162, 161, 160, 159],⟨areaIndex (2,5,9),true,(340007/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[220, 216, 42, 163, 162, 161, 160],⟨areaIndex (2,6,9),true,(80667/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[167, 37, 164, 163, 162, 161],⟨areaIndex (1,8,9),false,(128831/500000)⟩⟩,
    ⟨.polynomial 2,[11, 223, 211],⟨areaIndex (0,2,8),true,(234233/500000)⟩⟩, ⟨.polynomial 69,[32, 233, 205],⟨areaIndex (0,3,5),true,(11919/40000)⟩⟩,
    ⟨.polynomial 3,[12, 225, 201],⟨areaIndex (0,3,8),true,(108921/250000)⟩⟩, ⟨.polynomial 42,[239, 235, 28],⟨areaIndex (0,4,5),true,(34609/100000)⟩⟩,
    ⟨.polynomial 43,[240, 233, 20],⟨areaIndex (0,4,1),true,(5853/15625)⟩⟩, ⟨.polynomial 4,[242, 19, 24],⟨areaIndex (0,4,8),true,(404329/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(404329/1000000)⟩, ⟨areaIndex (0,4,1),true,(5853/15625)⟩, ⟨areaIndex (0,4,5),true,(34609/100000)⟩,
    ⟨areaIndex (0,3,8),true,(108921/250000)⟩, ⟨areaIndex (0,3,5),true,(11919/40000)⟩, ⟨areaIndex (0,2,8),true,(234233/500000)⟩,
    ⟨areaIndex (1,8,9),false,(128831/500000)⟩, ⟨areaIndex (2,6,9),true,(80667/500000)⟩, ⟨areaIndex (2,5,9),true,(340007/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(4219/40000)⟩, ⟨areaIndex (3,5,9),true,(16633/62500)⟩, ⟨areaIndex (2,7,9),true,(266311/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 4,[128, 243, 25],⟨areaIndex (0,6,8),false,(384203/1000000)⟩⟩, ⟨.polynomial 70,[244, 14, 198],⟨areaIndex (0,4,9),true,(17171/50000)⟩⟩,
    ⟨.polynomial 88,[240, 235, 32],⟨areaIndex (0,5,6),true,(148923/500000)⟩⟩, ⟨.polynomial 45,[238, 45, 29],⟨areaIndex (0,1,8),true,(365763/1000000)⟩⟩,
    ⟨.polynomial 71,[239, 13, 194],⟨areaIndex (0,1,9),true,(11659/40000)⟩⟩, ⟨.polynomial 46,[229, 29, 37],⟨areaIndex (2,4,5),true,(31639/62500)⟩⟩,
    ⟨.polynomial 72,[18, 223, 27],⟨areaIndex (2,4,8),true,(354597/1000000)⟩⟩, ⟨.polynomial 73,[228, 36, 201],⟨areaIndex (2,5,1),true,(73581/250000)⟩⟩,
    ⟨.polynomial 74,[16, 225, 23],⟨areaIndex (2,5,8),true,(290857/500000)⟩⟩, ⟨.polynomial 47,[60, 226, 23],⟨areaIndex (2,1,8),true,(181777/250000)⟩⟩,
    ⟨.polynomial 75,[39, 21, 200],⟨areaIndex (2,1,9),true,(93527/200000)⟩⟩, ⟨.polynomial 48,[18, 228, 199],⟨areaIndex (2,6,8),true,(173667/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(173667/500000)⟩, ⟨areaIndex (2,1,9),true,(93527/200000)⟩, ⟨areaIndex (2,1,8),true,(181777/250000)⟩,
    ⟨areaIndex (2,5,8),true,(290857/500000)⟩, ⟨areaIndex (2,5,1),true,(73581/250000)⟩, ⟨areaIndex (2,4,8),true,(354597/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(31639/62500)⟩, ⟨areaIndex (0,1,9),true,(11659/40000)⟩, ⟨areaIndex (0,1,8),true,(365763/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(148923/500000)⟩, ⟨areaIndex (0,4,9),true,(17171/50000)⟩, ⟨areaIndex (0,6,8),false,(384203/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 49,[23, 229, 199],⟨areaIndex (2,7,8),true,(452311/1000000)⟩⟩, ⟨.polynomial 89,[221, 47, 204],⟨areaIndex (3,1,6),true,(367429/1000000)⟩⟩,
    ⟨.polynomial 5,[188, 219, 28],⟨areaIndex (3,1,9),false,(527517/1000000)⟩⟩, ⟨.polynomial 54,[48, 40, 34],⟨areaIndex (4,1,8),true,(40429/100000)⟩⟩,
    ⟨.polynomial 90,[49, 213, 43],⟨areaIndex (4,1,9),true,(397797/1000000)⟩⟩, ⟨.polynomial 79,[269, 13, 267, 20, 201],⟨areaIndex (0,3,1),true,(126471/1000000)⟩⟩,
    ⟨.polynomial 91,[269, 18, 23, 20, 204],⟨areaIndex (0,5,8),true,(407229/1000000)⟩⟩, ⟨.polynomial 92,[268, 19, 24, 261, 205],⟨areaIndex (0,7,8),true,(4809/40000)⟩⟩,
    ⟨.polynomial 93,[271, 0, 25, 258, 201],⟨areaIndex (0,2,7),true,(23553/250000)⟩⟩, ⟨.polynomial 56,[0, 41, 26, 254, 188],⟨areaIndex (0,7,8),true,(32401/250000)⟩⟩,
    ⟨.polynomial 80,[273, 10, 27, 46, 201],⟨areaIndex (0,2,6),true,(133167/500000)⟩⟩, ⟨.polynomial 94,[273, 10, 28, 52, 201],⟨areaIndex (0,2,7),true,(98287/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98287/1000000)⟩, ⟨areaIndex (0,2,6),true,(133167/500000)⟩, ⟨areaIndex (0,7,8),true,(32401/250000)⟩,
    ⟨areaIndex (0,2,7),true,(23553/250000)⟩, ⟨areaIndex (0,7,8),true,(4809/40000)⟩, ⟨areaIndex (0,5,8),true,(407229/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(126471/1000000)⟩, ⟨areaIndex (4,1,9),true,(397797/1000000)⟩, ⟨areaIndex (4,1,8),true,(40429/100000)⟩,
    ⟨areaIndex (3,1,9),false,(527517/1000000)⟩, ⟨areaIndex (3,1,6),true,(367429/1000000)⟩, ⟨areaIndex (2,7,8),true,(452311/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 81,[276, 34, 28, 250, 188],⟨areaIndex (2,3,5),true,(143557/1000000)⟩⟩, ⟨.polynomial 95,[277, 131, 7, 251, 189],⟨areaIndex (2,3,1),true,(34653/250000)⟩⟩,
    ⟨.polynomial 96,[278, 160, 64, 252, 190],⟨areaIndex (2,3,6),true,(95083/1000000)⟩⟩, ⟨.polynomial 8,[31, 131, 30, 50, 202],⟨areaIndex (0,3,6),true,(276571/1000000)⟩⟩,
    ⟨.polynomial 57,[10, 131, 31, 236, 202],⟨areaIndex (0,3,7),true,(116741/1000000)⟩⟩, ⟨.polynomial 97,[31, 253, 272, 23, 215],⟨areaIndex (4,5,6),true,(29351/250000)⟩⟩,
    ⟨.polynomial 13,[31, 254, 273, 255, 216],⟨areaIndex (4,1,6),true,(36799/250000)⟩⟩, ⟨.polynomial 59,[33, 252, 269, 25, 216],⟨areaIndex (4,5,7),true,(85221/500000)⟩⟩,
    ⟨.polynomial 84,[29, 253, 270, 56, 217],⟨areaIndex (5,6,7),true,(120097/1000000)⟩⟩, ⟨.polynomial 60,[7, 59, 23, 241, 207],⟨areaIndex (2,1,7),true,(22203/200000)⟩⟩,
    ⟨.polynomial 85,[26, 18, 24, 238, 214],⟨areaIndex (5,1,8),true,(18843/100000)⟩⟩, ⟨.polynomial 16,[250, 225, 243, 18, 20],⟨areaIndex (4,1,7),true,(192481/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(192481/1000000)⟩, ⟨areaIndex (5,1,8),true,(18843/100000)⟩, ⟨areaIndex (2,1,7),true,(22203/200000)⟩,
    ⟨areaIndex (5,6,7),true,(120097/1000000)⟩, ⟨areaIndex (4,5,7),true,(85221/500000)⟩, ⟨areaIndex (4,1,6),true,(36799/250000)⟩,
    ⟨areaIndex (4,5,6),true,(29351/250000)⟩, ⟨areaIndex (0,3,7),true,(116741/1000000)⟩, ⟨areaIndex (0,3,6),true,(276571/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(95083/1000000)⟩, ⟨areaIndex (2,3,1),true,(34653/250000)⟩, ⟨areaIndex (2,3,5),true,(143557/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 61,[22, 50, 142, 55, 210],⟨areaIndex (1,6,9),true,(6581/40000)⟩⟩, ⟨.polynomial 17,[245, 51, 244, 227, 22],⟨areaIndex (1,7,8),true,(154017/1000000)⟩⟩,
    ⟨.polynomial 86,[281, 26, 58, 262, 205],⟨areaIndex (4,6,8),true,(26513/250000)⟩⟩, ⟨.polynomial 18,[16, 232, 36, 27, 38],⟨areaIndex (2,5,6),true,(83433/250000)⟩⟩,
    ⟨.polynomial 19,[12, 233, 37, 144, 39],⟨areaIndex (3,5,6),true,(59531/200000)⟩⟩, ⟨.polynomial 87,[41, 258, 270, 34, 225],⟨areaIndex (4,8,9),true,(119761/1000000)⟩⟩,
    ⟨.polynomial 98,[23, 259, 271, 33, 226],⟨areaIndex (5,8,9),true,(156059/1000000)⟩⟩, ⟨.polynomial 63,[46, 62, 39, 147, 217],⟨areaIndex (0,6,8),true,(221513/1000000)⟩⟩,
    ⟨.polynomial 25,[251, 237, 148, 9, 219],⟨areaIndex (1,6,8),true,(32073/200000)⟩⟩, ⟨.polynomial 64,[62, 258, 43, 271, 209],⟨areaIndex (2,4,9),true,(1991/12500)⟩⟩,
    ⟨.polynomial 26,[44, 263, 275, 0, 218],⟨areaIndex (0,2,9),true,(15081/50000)⟩⟩, ⟨.polynomial 27,[45, 252, 276, 260, 219],⟨areaIndex (0,3,9),true,(65463/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(65463/250000)⟩, ⟨areaIndex (0,2,9),true,(15081/50000)⟩, ⟨areaIndex (2,4,9),true,(1991/12500)⟩,
    ⟨areaIndex (1,6,8),true,(32073/200000)⟩, ⟨areaIndex (0,6,8),true,(221513/1000000)⟩, ⟨areaIndex (5,8,9),true,(156059/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(119761/1000000)⟩, ⟨areaIndex (3,5,6),true,(59531/200000)⟩, ⟨areaIndex (2,5,6),true,(83433/250000)⟩,
    ⟨areaIndex (4,6,8),true,(26513/250000)⟩, ⟨areaIndex (1,7,8),true,(154017/1000000)⟩, ⟨areaIndex (1,6,9),true,(6581/40000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 29,[43, 253, 277, 154, 212],⟨areaIndex (1,8,9),true,(180603/1000000)⟩⟩, ⟨.polynomial 65,[44, 237, 278, 12, 55],⟨areaIndex (0,6,9),true,(164587/1000000)⟩⟩,
    ⟨.polynomial 31,[4, 237, 267, 179, 222],⟨areaIndex (2,7,9),true,(8499/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[22, 293, 29, 222, 221, 220, 219],⟨areaIndex (0,7,9),true,(109457/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[27, 46, 43, 223, 222, 221, 220],⟨areaIndex (2,5,9),true,(361963/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[26, 277, 41, 224, 223, 222, 221],⟨areaIndex (2,6,9),true,(162931/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[228, 38, 225, 224, 223, 222],⟨areaIndex (1,8,9),false,(126719/500000)⟩⟩, ⟨.polynomial 1,[31, 293, 276],⟨areaIndex (0,2,5),true,(284287/1000000)⟩⟩,
    ⟨.polynomial 2,[9, 285, 273],⟨areaIndex (0,2,8),true,(24381/50000)⟩⟩, ⟨.polynomial 69,[28, 295, 267],⟨areaIndex (0,3,5),true,(302741/1000000)⟩⟩,
    ⟨.polynomial 3,[10, 287, 263],⟨areaIndex (0,3,8),true,(111963/250000)⟩⟩, ⟨.polynomial 42,[301, 297, 27],⟨areaIndex (0,4,5),true,(178221/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(178221/500000)⟩, ⟨areaIndex (0,3,8),true,(111963/250000)⟩, ⟨areaIndex (0,3,5),true,(302741/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(24381/50000)⟩, ⟨areaIndex (0,2,5),true,(284287/1000000)⟩, ⟨areaIndex (1,8,9),false,(126719/500000)⟩,
    ⟨areaIndex (2,6,9),true,(162931/1000000)⟩, ⟨areaIndex (2,5,9),true,(361963/1000000)⟩, ⟨areaIndex (0,7,9),true,(109457/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(8499/31250)⟩, ⟨areaIndex (0,6,9),true,(164587/1000000)⟩, ⟨areaIndex (1,8,9),true,(180603/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 43,[302, 295, 24],⟨areaIndex (0,4,1),true,(378481/1000000)⟩⟩, ⟨.polynomial 4,[304, 17, 22],⟨areaIndex (0,4,8),true,(84113/200000)⟩⟩,
    ⟨.polynomial 4,[190, 305, 23],⟨areaIndex (0,6,8),false,(75803/200000)⟩⟩, ⟨.polynomial 70,[306, 13, 260],⟨areaIndex (0,4,9),true,(350587/1000000)⟩⟩,
    ⟨.polynomial 88,[302, 297, 31],⟨areaIndex (0,5,6),true,(306097/1000000)⟩⟩, ⟨.polynomial 45,[300, 43, 27],⟨areaIndex (0,1,8),true,(376621/1000000)⟩⟩,
    ⟨.polynomial 71,[301, 14, 256],⟨areaIndex (0,1,9),true,(295457/1000000)⟩⟩, ⟨.polynomial 46,[291, 27, 37],⟨areaIndex (2,4,5),true,(68017/125000)⟩⟩,
    ⟨.polynomial 72,[22, 285, 26],⟨areaIndex (2,4,8),true,(372041/1000000)⟩⟩, ⟨.polynomial 73,[290, 35, 263],⟨areaIndex (2,5,1),true,(59403/200000)⟩⟩,
    ⟨.polynomial 74,[17, 287, 27],⟨areaIndex (2,5,8),true,(305511/500000)⟩⟩, ⟨.polynomial 47,[60, 288, 22],⟨areaIndex (2,1,8),true,(370619/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(370619/500000)⟩, ⟨areaIndex (2,5,8),true,(305511/500000)⟩, ⟨areaIndex (2,5,1),true,(59403/200000)⟩,
    ⟨areaIndex (2,4,8),true,(372041/1000000)⟩, ⟨areaIndex (2,4,5),true,(68017/125000)⟩, ⟨areaIndex (0,1,9),true,(295457/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(376621/1000000)⟩, ⟨areaIndex (0,5,6),true,(306097/1000000)⟩, ⟨areaIndex (0,4,9),true,(350587/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(75803/200000)⟩, ⟨areaIndex (0,4,8),true,(84113/200000)⟩, ⟨areaIndex (0,4,1),true,(378481/1000000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 75,[38, 21, 262],⟨areaIndex (2,1,9),true,(475983/1000000)⟩⟩, ⟨.polynomial 48,[19, 290, 261],⟨areaIndex (2,6,8),true,(348931/1000000)⟩⟩,
    ⟨.polynomial 49,[23, 291, 261],⟨areaIndex (2,7,8),true,(28623/62500)⟩⟩, ⟨.polynomial 5,[249, 280, 26],⟨areaIndex (3,1,9),false,(263267/500000)⟩⟩,
    ⟨.polynomial 99,[46, 37, 269],⟨areaIndex (4,5,8),true,(39557/125000)⟩⟩, ⟨.polynomial 54,[46, 38, 32],⟨areaIndex (4,1,8),true,(413613/1000000)⟩⟩,
    ⟨.polynomial 79,[330, 12, 328, 19, 262],⟨areaIndex (0,3,1),true,(26021/200000)⟩⟩, ⟨.polynomial 91,[23, 17, 22, 19, 265],⟨areaIndex (0,5,8),true,(434527/1000000)⟩⟩,
    ⟨.polynomial 93,[24, 58, 23, 318, 261],⟨areaIndex (0,2,7),true,(100423/1000000)⟩⟩, ⟨.polynomial 56,[0, 37, 24, 314, 248],⟨areaIndex (0,7,8),true,(138187/1000000)⟩⟩,
    ⟨.polynomial 100,[334, 29, 26, 308, 247],⟨areaIndex (2,3,5),true,(149009/1000000)⟩⟩, ⟨.polynomial 101,[335, 29, 60, 309, 248],⟨areaIndex (2,3,6),true,(49489/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(49489/500000)⟩, ⟨areaIndex (2,3,5),true,(149009/1000000)⟩, ⟨areaIndex (0,7,8),true,(138187/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(100423/1000000)⟩, ⟨areaIndex (0,5,8),true,(434527/1000000)⟩, ⟨areaIndex (0,3,1),true,(26021/200000)⟩,
    ⟨areaIndex (4,1,8),true,(413613/1000000)⟩, ⟨areaIndex (4,5,8),true,(39557/125000)⟩, ⟨areaIndex (3,1,9),false,(263267/500000)⟩,
    ⟨areaIndex (2,7,8),true,(28623/62500)⟩, ⟨areaIndex (2,6,8),true,(348931/1000000)⟩, ⟨areaIndex (2,1,9),true,(475983/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 80,[28, 10, 27, 44, 263],⟨areaIndex (0,2,6),true,(58447/200000)⟩⟩, ⟨.polynomial 94,[335, 10, 28, 51, 263],⟨areaIndex (0,2,7),true,(102431/1000000)⟩⟩,
    ⟨.polynomial 95,[338, 192, 7, 312, 250],⟨areaIndex (2,3,1),true,(8721/62500)⟩⟩, ⟨.polynomial 8,[29, 191, 28, 46, 262],⟨areaIndex (0,3,6),true,(37127/125000)⟩⟩,
    ⟨.polynomial 57,[9, 191, 29, 296, 262],⟨areaIndex (0,3,7),true,(60027/500000)⟩⟩, ⟨.polynomial 82,[301, 193, 48, 296, 264],⟨areaIndex (3,1,6),true,(48129/125000)⟩⟩,
    ⟨.polynomial 97,[30, 314, 333, 22, 276],⟨areaIndex (4,5,6),true,(31013/250000)⟩⟩, ⟨.polynomial 13,[30, 315, 334, 316, 277],⟨areaIndex (4,1,6),true,(36933/250000)⟩⟩,
    ⟨.polynomial 102,[335, 23, 30, 316, 278],⟨areaIndex (4,6,8),true,(109179/1000000)⟩⟩, ⟨.polynomial 59,[33, 314, 331, 25, 278],⟨areaIndex (4,5,7),true,(90047/500000)⟩⟩,
    ⟨.polynomial 84,[29, 315, 332, 54, 279],⟨areaIndex (5,6,7),true,(2559/20000)⟩⟩, ⟨.polynomial 60,[8, 57, 23, 303, 269],⟨areaIndex (2,1,7),true,(113013/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(113013/1000000)⟩, ⟨areaIndex (5,6,7),true,(2559/20000)⟩, ⟨areaIndex (4,5,7),true,(90047/500000)⟩,
    ⟨areaIndex (4,6,8),true,(109179/1000000)⟩, ⟨areaIndex (4,1,6),true,(36933/250000)⟩, ⟨areaIndex (4,5,6),true,(31013/250000)⟩,
    ⟨areaIndex (3,1,6),true,(48129/125000)⟩, ⟨areaIndex (0,3,7),true,(60027/500000)⟩, ⟨areaIndex (0,3,6),true,(37127/125000)⟩,
    ⟨areaIndex (2,3,1),true,(8721/62500)⟩, ⟨areaIndex (0,2,7),true,(102431/1000000)⟩, ⟨areaIndex (0,2,6),true,(58447/200000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 85,[26, 18, 24, 300, 276],⟨areaIndex (5,1,8),true,(193651/1000000)⟩⟩, ⟨.polynomial 61,[7, 48, 203, 52, 271],⟨areaIndex (1,6,9),true,(42681/250000)⟩⟩,
    ⟨.polynomial 17,[306, 49, 305, 288, 22],⟨areaIndex (1,7,8),true,(77239/500000)⟩⟩, ⟨.polynomial 18,[14, 292, 34, 25, 36],⟨areaIndex (2,5,6),true,(353507/1000000)⟩⟩,
    ⟨.polynomial 19,[12, 293, 35, 204, 37],⟨areaIndex (3,5,6),true,(39153/125000)⟩⟩, ⟨.polynomial 87,[39, 318, 330, 32, 285],⟨areaIndex (4,8,9),true,(31269/250000)⟩⟩,
    ⟨.polynomial 98,[22, 319, 331, 31, 286],⟨areaIndex (5,8,9),true,(2578/15625)⟩⟩, ⟨.polynomial 103,[21, 320, 332, 28, 287],⟨areaIndex (7,8,9),true,(3763/40000)⟩⟩,
    ⟨.polynomial 23,[41, 279, 45, 297, 208],⟨areaIndex (0,5,8),false,(163593/200000)⟩⟩, ⟨.polynomial 63,[46, 60, 39, 209, 279],⟨areaIndex (0,6,8),true,(114919/500000)⟩⟩,
    ⟨.polynomial 25,[313, 299, 210, 9, 281],⟨areaIndex (1,6,8),true,(16243/100000)⟩⟩, ⟨.polynomial 64,[60, 320, 43, 333, 271],⟨areaIndex (2,4,9),true,(82989/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(82989/500000)⟩, ⟨areaIndex (1,6,8),true,(16243/100000)⟩, ⟨areaIndex (0,6,8),true,(114919/500000)⟩,
    ⟨areaIndex (0,5,8),false,(163593/200000)⟩, ⟨areaIndex (7,8,9),true,(3763/40000)⟩, ⟨areaIndex (5,8,9),true,(2578/15625)⟩,
    ⟨areaIndex (4,8,9),true,(31269/250000)⟩, ⟨areaIndex (3,5,6),true,(39153/125000)⟩, ⟨areaIndex (2,5,6),true,(353507/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(77239/500000)⟩, ⟨areaIndex (1,6,9),true,(42681/250000)⟩, ⟨areaIndex (5,1,8),true,(193651/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 26,[44, 325, 337, 0, 280],⟨areaIndex (0,2,9),true,(309939/1000000)⟩⟩, ⟨.polynomial 29,[42, 314, 338, 215, 273],⟨areaIndex (1,8,9),true,(11351/62500)⟩⟩,
    ⟨.polynomial 65,[43, 298, 339, 12, 55],⟨areaIndex (0,6,9),true,(85533/500000)⟩⟩, ⟨.polynomial 31,[3, 7, 328, 240, 283],⟨areaIndex (2,7,9),true,(277137/1000000)⟩⟩,
    ⟨.polynomial 104,[325, 8, 317, 241, 284],⟨areaIndex (3,7,9),true,(46569/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[24, 355, 31, 284, 283, 282, 281],⟨areaIndex (0,7,9),true,(56351/500000)⟩⟩,
    ⟨.polynomial 38,[52, 343],⟨areaIndex (0,3,8),true,(456939/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[32, 47, 44, 286, 285, 284, 283],⟨areaIndex (2,5,9),true,(191387/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[32, 340, 42, 287, 286, 285, 284],⟨areaIndex (2,6,9),true,(164429/1000000)⟩⟩, ⟨.polynomial 105,[40, 14],⟨areaIndex (3,5,8),true,(69107/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[292, 40, 289, 288, 287, 286],⟨areaIndex (1,8,9),false,(50179/200000)⟩⟩, ⟨.polynomial 1,[33, 357, 340],⟨areaIndex (0,2,5),true,(288431/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(288431/1000000)⟩, ⟨areaIndex (1,8,9),false,(50179/200000)⟩, ⟨areaIndex (3,5,8),true,(69107/125000)⟩,
    ⟨areaIndex (2,6,9),true,(164429/1000000)⟩, ⟨areaIndex (2,5,9),true,(191387/500000)⟩, ⟨areaIndex (0,3,8),true,(456939/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(56351/500000)⟩, ⟨areaIndex (3,7,9),true,(46569/200000)⟩, ⟨areaIndex (2,7,9),true,(277137/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(85533/500000)⟩, ⟨areaIndex (1,8,9),true,(11351/62500)⟩, ⟨areaIndex (0,2,9),true,(309939/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 2,[11, 349, 337],⟨areaIndex (0,2,8),true,(495939/1000000)⟩⟩, ⟨.polynomial 69,[32, 359, 331],⟨areaIndex (0,3,5),true,(153027/500000)⟩⟩,
    ⟨.polynomial 42,[364, 360, 28],⟨areaIndex (0,4,5),true,(183047/500000)⟩⟩, ⟨.polynomial 4,[366, 17, 30],⟨areaIndex (0,4,8),true,(432017/1000000)⟩⟩,
    ⟨.polynomial 4,[252, 367, 31],⟨areaIndex (0,6,8),false,(23493/62500)⟩⟩, ⟨.polynomial 70,[368, 14, 322],⟨areaIndex (0,4,9),true,(178533/500000)⟩⟩,
    ⟨.polynomial 88,[364, 359, 31],⟨areaIndex (0,5,6),true,(6279/20000)⟩⟩, ⟨.polynomial 45,[362, 45, 28],⟨areaIndex (0,1,8),true,(77133/200000)⟩⟩,
    ⟨.polynomial 71,[363, 14, 318],⟨areaIndex (0,1,9),true,(149351/500000)⟩⟩, ⟨.polynomial 46,[353, 29, 38],⟨areaIndex (2,4,5),true,(570559/1000000)⟩⟩,
    ⟨.polynomial 72,[22, 347, 28],⟨areaIndex (2,4,8),true,(192027/500000)⟩⟩, ⟨.polynomial 73,[352, 35, 325],⟨areaIndex (2,5,1),true,(299013/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,1),true,(299013/1000000)⟩, ⟨areaIndex (2,4,8),true,(192027/500000)⟩, ⟨areaIndex (2,4,5),true,(570559/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(149351/500000)⟩, ⟨areaIndex (0,1,8),true,(77133/200000)⟩, ⟨areaIndex (0,5,6),true,(6279/20000)⟩,
    ⟨areaIndex (0,4,9),true,(178533/500000)⟩, ⟨areaIndex (0,6,8),false,(23493/62500)⟩, ⟨areaIndex (0,4,8),true,(432017/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(183047/500000)⟩, ⟨areaIndex (0,3,5),true,(153027/500000)⟩, ⟨areaIndex (0,2,8),true,(495939/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 74,[16, 349, 29],⟨areaIndex (2,5,8),true,(320383/500000)⟩⟩, ⟨.polynomial 47,[60, 350, 23],⟨areaIndex (2,1,8),true,(750599/1000000)⟩⟩,
    ⟨.polynomial 48,[17, 351, 322],⟨areaIndex (2,6,8),true,(350429/1000000)⟩⟩, ⟨.polynomial 49,[23, 352, 31],⟨areaIndex (2,7,8),true,(116053/250000)⟩⟩,
    ⟨.polynomial 51,[344, 23, 326],⟨areaIndex (3,1,9),true,(83769/200000)⟩⟩, ⟨.polynomial 53,[24, 342, 33],⟨areaIndex (3,7,8),true,(5249/12500)⟩⟩,
    ⟨.polynomial 99,[47, 45, 331],⟨areaIndex (4,5,8),true,(326231/1000000)⟩⟩, ⟨.polynomial 54,[47, 46, 32],⟨areaIndex (4,1,8),true,(419341/1000000)⟩⟩,
    ⟨.polynomial 79,[392, 12, 390, 25, 324],⟨areaIndex (0,3,1),true,(66483/500000)⟩⟩, ⟨.polynomial 6,[21, 35, 20, 14, 308],⟨areaIndex (0,5,8),true,(113459/250000)⟩⟩,
    ⟨.polynomial 93,[22, 60, 21, 380, 37],⟨areaIndex (0,2,7),true,(52557/500000)⟩⟩, ⟨.polynomial 56,[0, 37, 22, 376, 310],⟨areaIndex (0,7,8),true,(71841/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(71841/500000)⟩, ⟨areaIndex (0,2,7),true,(52557/500000)⟩, ⟨areaIndex (0,5,8),true,(113459/250000)⟩,
    ⟨areaIndex (0,3,1),true,(66483/500000)⟩, ⟨areaIndex (4,1,8),true,(419341/1000000)⟩, ⟨areaIndex (4,5,8),true,(326231/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(5249/12500)⟩, ⟨areaIndex (3,1,9),true,(83769/200000)⟩, ⟨areaIndex (2,7,8),true,(116053/250000)⟩,
    ⟨areaIndex (2,6,8),true,(350429/1000000)⟩, ⟨areaIndex (2,1,8),true,(750599/1000000)⟩, ⟨areaIndex (2,5,8),true,(320383/500000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 100,[396, 28, 24, 370, 309],⟨areaIndex (2,3,5),true,(154763/1000000)⟩⟩, ⟨.polynomial 101,[397, 28, 60, 371, 310],⟨areaIndex (2,3,6),true,(21059/200000)⟩⟩,
    ⟨.polynomial 80,[26, 11, 25, 46, 325],⟨areaIndex (0,2,6),true,(30837/100000)⟩⟩, ⟨.polynomial 8,[25, 251, 32, 46, 322],⟨areaIndex (0,3,6),true,(311381/1000000)⟩⟩,
    ⟨.polynomial 57,[7, 10, 33, 356, 322],⟨areaIndex (0,3,7),true,(30723/250000)⟩⟩, ⟨.polynomial 82,[361, 253, 48, 356, 324],⟨areaIndex (3,1,6),true,(199699/500000)⟩⟩,
    ⟨.polynomial 97,[27, 374, 393, 20, 336],⟨areaIndex (4,5,6),true,(64511/500000)⟩⟩, ⟨.polynomial 102,[394, 20, 27, 375, 337],⟨areaIndex (4,6,8),true,(28103/250000)⟩⟩,
    ⟨.polynomial 59,[29, 373, 390, 22, 337],⟨areaIndex (4,5,7),true,(46827/250000)⟩⟩, ⟨.polynomial 84,[26, 374, 391, 53, 338],⟨areaIndex (5,6,7),true,(5339/40000)⟩⟩,
    ⟨.polynomial 106,[392, 21, 12, 375, 339],⟨areaIndex (5,7,8),true,(109447/500000)⟩⟩, ⟨.polynomial 107,[10, 0, 376, 37, 334],⟨areaIndex (3,5,7),true,(2379/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2379/25000)⟩, ⟨areaIndex (5,7,8),true,(109447/500000)⟩, ⟨areaIndex (5,6,7),true,(5339/40000)⟩,
    ⟨areaIndex (4,5,7),true,(46827/250000)⟩, ⟨areaIndex (4,6,8),true,(28103/250000)⟩, ⟨areaIndex (4,5,6),true,(64511/500000)⟩,
    ⟨areaIndex (3,1,6),true,(199699/500000)⟩, ⟨areaIndex (0,3,7),true,(30723/250000)⟩, ⟨areaIndex (0,3,6),true,(311381/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(30837/100000)⟩, ⟨areaIndex (2,3,6),true,(21059/200000)⟩, ⟨areaIndex (2,3,5),true,(154763/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 85,[24, 16, 22, 360, 336],⟨areaIndex (5,1,8),true,(98547/500000)⟩⟩, ⟨.polynomial 61,[7, 47, 20, 50, 331],⟨areaIndex (1,6,9),true,(87841/500000)⟩⟩,
    ⟨.polynomial 18,[11, 351, 31, 23, 33],⟨areaIndex (2,5,6),true,(368981/1000000)⟩⟩, ⟨.polynomial 19,[11, 352, 32, 263, 34],⟨areaIndex (3,5,6),true,(162801/500000)⟩⟩,
    ⟨.polynomial 87,[36, 377, 389, 29, 344],⟨areaIndex (4,8,9),true,(128779/1000000)⟩⟩, ⟨.polynomial 98,[19, 378, 390, 28, 345],⟨areaIndex (5,8,9),true,(43183/250000)⟩⟩,
    ⟨.polynomial 103,[18, 379, 391, 26, 346],⟨areaIndex (7,8,9),true,(11991/125000)⟩⟩, ⟨.polynomial 23,[38, 338, 48, 356, 267],⟨areaIndex (0,5,8),false,(403611/500000)⟩⟩,
    ⟨.polynomial 63,[49, 57, 36, 268, 338],⟨areaIndex (0,6,8),true,(118101/500000)⟩⟩, ⟨.polynomial 25,[372, 358, 269, 8, 340],⟨areaIndex (1,6,8),true,(163793/1000000)⟩⟩,
    ⟨.polynomial 64,[57, 379, 40, 392, 330],⟨areaIndex (2,4,9),true,(10609/62500)⟩⟩, ⟨.polynomial 26,[41, 384, 396, 0, 339],⟨areaIndex (0,2,9),true,(158043/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(158043/500000)⟩, ⟨areaIndex (2,4,9),true,(10609/62500)⟩, ⟨areaIndex (1,6,8),true,(163793/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(118101/500000)⟩, ⟨areaIndex (0,5,8),false,(403611/500000)⟩, ⟨areaIndex (7,8,9),true,(11991/125000)⟩,
    ⟨areaIndex (5,8,9),true,(43183/250000)⟩, ⟨areaIndex (4,8,9),true,(128779/1000000)⟩, ⟨areaIndex (3,5,6),true,(162801/500000)⟩,
    ⟨areaIndex (2,5,6),true,(368981/1000000)⟩, ⟨areaIndex (1,6,9),true,(87841/500000)⟩, ⟨areaIndex (5,1,8),true,(98547/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 29,[39, 373, 397, 31, 332],⟨areaIndex (1,8,9),true,(91303/500000)⟩⟩, ⟨.polynomial 65,[40, 357, 398, 11, 50],⟨areaIndex (0,6,9),true,(175841/1000000)⟩⟩,
    ⟨.polynomial 31,[3, 7, 387, 299, 342],⟨areaIndex (2,7,9),true,(70363/250000)⟩⟩, ⟨.polynomial 104,[384, 8, 376, 300, 343],⟨areaIndex (3,7,9),true,(58489/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[23, 414, 28, 343, 342, 341, 340],⟨areaIndex (0,7,9),true,(57487/500000)⟩⟩, ⟨.polynomial 38,[49, 402],⟨areaIndex (0,3,8),true,(46381/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[29, 44, 41, 345, 344, 343, 342],⟨areaIndex (2,5,9),true,(100177/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[29, 399, 40, 346, 345, 344, 343],⟨areaIndex (2,6,9),true,(166561/1000000)⟩⟩,
    ⟨.polynomial 105,[37, 14],⟨areaIndex (3,5,8),true,(575749/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[351, 37, 348, 347, 346, 345],⟨areaIndex (1,8,9),false,(249333/1000000)⟩⟩,
    ⟨.polynomial 1,[35, 416, 399],⟨areaIndex (0,2,5),true,(145557/500000)⟩⟩, ⟨.polynomial 2,[11, 408, 396],⟨areaIndex (0,2,8),true,(251043/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(251043/500000)⟩, ⟨areaIndex (0,2,5),true,(145557/500000)⟩, ⟨areaIndex (1,8,9),false,(249333/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(575749/1000000)⟩, ⟨areaIndex (2,6,9),true,(166561/1000000)⟩, ⟨areaIndex (2,5,9),true,(100177/250000)⟩,
    ⟨areaIndex (0,3,8),true,(46381/100000)⟩, ⟨areaIndex (0,7,9),true,(57487/500000)⟩, ⟨areaIndex (3,7,9),true,(58489/250000)⟩,
    ⟨areaIndex (2,7,9),true,(70363/250000)⟩, ⟨areaIndex (0,6,9),true,(175841/1000000)⟩, ⟨areaIndex (1,8,9),true,(91303/500000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 69,[31, 418, 24],⟨areaIndex (0,3,5),true,(77763/250000)⟩⟩, ⟨.polynomial 42,[423, 419, 28],⟨areaIndex (0,4,5),true,(93327/250000)⟩⟩,
    ⟨.polynomial 4,[425, 17, 30],⟨areaIndex (0,4,8),true,(220807/500000)⟩⟩, ⟨.polynomial 4,[311, 426, 31],⟨areaIndex (0,6,8),false,(74531/200000)⟩⟩,
    ⟨.polynomial 70,[427, 14, 381],⟨areaIndex (0,4,9),true,(361841/1000000)⟩⟩, ⟨.polynomial 88,[423, 418, 31],⟨areaIndex (0,5,6),true,(12779/40000)⟩⟩,
    ⟨.polynomial 71,[421, 13, 376],⟨areaIndex (0,1,9),true,(150487/500000)⟩⟩, ⟨.polynomial 46,[411, 28, 36],⟨areaIndex (2,4,5),true,(591003/1000000)⟩⟩,
    ⟨.polynomial 72,[21, 405, 27],⟨areaIndex (2,4,8),true,(391523/1000000)⟩⟩, ⟨.polynomial 74,[14, 406, 27],⟨areaIndex (2,5,8),true,(16661/25000)⟩⟩,
    ⟨.polynomial 48,[14, 407, 378],⟨areaIndex (2,6,8),true,(352561/1000000)⟩⟩, ⟨.polynomial 49,[20, 408, 28],⟨areaIndex (2,7,8),true,(23519/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(23519/50000)⟩, ⟨areaIndex (2,6,8),true,(352561/1000000)⟩, ⟨areaIndex (2,5,8),true,(16661/25000)⟩,
    ⟨areaIndex (2,4,8),true,(391523/1000000)⟩, ⟨areaIndex (2,4,5),true,(591003/1000000)⟩, ⟨areaIndex (0,1,9),true,(150487/500000)⟩,
    ⟨areaIndex (0,5,6),true,(12779/40000)⟩, ⟨areaIndex (0,4,9),true,(361841/1000000)⟩, ⟨areaIndex (0,6,8),false,(74531/200000)⟩,
    ⟨areaIndex (0,4,8),true,(220807/500000)⟩, ⟨areaIndex (0,4,5),true,(93327/250000)⟩, ⟨areaIndex (0,3,5),true,(77763/250000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 50,[368, 405, 31],⟨areaIndex (3,8,9),false,(119221/1000000)⟩⟩, ⟨.polynomial 108,[37, 401, 387],⟨areaIndex (3,5,1),true,(7029/25000)⟩⟩,
    ⟨.polynomial 5,[57, 399, 25],⟨areaIndex (3,1,8),true,(694451/1000000)⟩⟩, ⟨.polynomial 51,[403, 23, 385],⟨areaIndex (3,1,9),true,(104989/250000)⟩⟩,
    ⟨.polynomial 99,[45, 44, 389],⟨areaIndex (4,5,8),true,(167217/500000)⟩⟩, ⟨.polynomial 6,[18, 32, 17, 11, 364],⟨areaIndex (0,5,8),true,(468501/1000000)⟩⟩,
    ⟨.polynomial 93,[19, 54, 18, 436, 34],⟨areaIndex (0,2,7),true,(54831/500000)⟩⟩, ⟨.polynomial 56,[0, 34, 19, 432, 366],⟨areaIndex (0,7,8),true,(74207/500000)⟩⟩,
    ⟨.polynomial 100,[452, 25, 21, 426, 365],⟨areaIndex (2,3,5),true,(159517/1000000)⟩⟩, ⟨.polynomial 101,[453, 25, 54, 427, 366],⟨areaIndex (2,3,6),true,(109507/1000000)⟩⟩,
    ⟨.polynomial 80,[23, 11, 22, 43, 381],⟨areaIndex (0,2,6),true,(80301/250000)⟩⟩, ⟨.polynomial 82,[9, 307, 43, 8, 378],⟨areaIndex (3,1,6),true,(411869/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(411869/1000000)⟩, ⟨areaIndex (0,2,6),true,(80301/250000)⟩, ⟨areaIndex (2,3,6),true,(109507/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(159517/1000000)⟩, ⟨areaIndex (0,7,8),true,(74207/500000)⟩, ⟨areaIndex (0,2,7),true,(54831/500000)⟩,
    ⟨areaIndex (0,5,8),true,(468501/1000000)⟩, ⟨areaIndex (4,5,8),true,(167217/500000)⟩, ⟨areaIndex (3,1,9),true,(104989/250000)⟩,
    ⟨areaIndex (3,1,8),true,(694451/1000000)⟩, ⟨areaIndex (3,5,1),true,(7029/25000)⟩, ⟨areaIndex (3,8,9),false,(119221/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 97,[22, 428, 447, 16, 390],⟨areaIndex (4,5,6),true,(132831/1000000)⟩⟩, ⟨.polynomial 102,[448, 16, 22, 429, 391],⟨areaIndex (4,6,8),true,(57381/500000)⟩⟩,
    ⟨.polynomial 59,[24, 427, 444, 18, 391],⟨areaIndex (4,5,7),true,(192839/1000000)⟩⟩, ⟨.polynomial 84,[21, 428, 445, 48, 392],⟨areaIndex (5,6,7),true,(68837/500000)⟩⟩,
    ⟨.polynomial 106,[446, 18, 10, 429, 393],⟨areaIndex (5,7,8),true,(226961/1000000)⟩⟩, ⟨.polynomial 107,[8, 0, 430, 32, 388],⟨areaIndex (3,5,7),true,(25033/250000)⟩⟩,
    ⟨.polynomial 61,[6, 41, 14, 44, 384],⟨areaIndex (1,6,9),true,(179963/1000000)⟩⟩, ⟨.polynomial 18,[8, 404, 25, 20, 27],⟨areaIndex (2,5,6),true,(47801/125000)⟩⟩,
    ⟨.polynomial 87,[29, 429, 441, 23, 396],⟨areaIndex (4,8,9),true,(8217/62500)⟩⟩, ⟨.polynomial 98,[15, 430, 442, 23, 397],⟨areaIndex (5,8,9),true,(89549/500000)⟩⟩,
    ⟨.polynomial 103,[14, 431, 443, 22, 398],⟨areaIndex (7,8,9),true,(6103/62500)⟩⟩, ⟨.polynomial 23,[41, 408, 17, 319, 390],⟨areaIndex (0,6,8),true,(242717/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(242717/1000000)⟩, ⟨areaIndex (7,8,9),true,(6103/62500)⟩, ⟨areaIndex (5,8,9),true,(89549/500000)⟩,
    ⟨areaIndex (4,8,9),true,(8217/62500)⟩, ⟨areaIndex (2,5,6),true,(47801/125000)⟩, ⟨areaIndex (1,6,9),true,(179963/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(25033/250000)⟩, ⟨areaIndex (5,7,8),true,(226961/1000000)⟩, ⟨areaIndex (5,6,7),true,(68837/500000)⟩,
    ⟨areaIndex (4,5,7),true,(192839/1000000)⟩, ⟨areaIndex (4,6,8),true,(57381/500000)⟩, ⟨areaIndex (4,5,6),true,(132831/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 23,[32, 391, 42, 409, 320],⟨areaIndex (0,5,8),false,(99613/125000)⟩⟩, ⟨.polynomial 64,[49, 430, 32, 443, 381],⟨areaIndex (2,4,9),true,(43131/250000)⟩⟩,
    ⟨.polynomial 26,[33, 435, 447, 0, 390],⟨areaIndex (0,2,9),true,(320619/1000000)⟩⟩, ⟨.polynomial 65,[32, 407, 448, 8, 41],⟨areaIndex (0,6,9),true,(179387/1000000)⟩⟩,
    ⟨.polynomial 30,[446, 7, 437, 433, 27],⟨areaIndex (2,4,9),true,(87551/500000)⟩⟩, ⟨.polynomial 31,[0, 6, 438, 350, 393],⟨areaIndex (2,7,9),true,(35839/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[41, 40, 24, 393, 392, 391, 390],⟨areaIndex (0,5,9),true,(370971/1000000)⟩⟩, ⟨.polynomial 38,[40, 452],⟨areaIndex (0,3,8),true,(7337/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[23, 36, 34, 395, 394, 393, 392],⟨areaIndex (2,5,9),true,(207723/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[23, 449, 34, 396, 395, 394, 393],⟨areaIndex (2,6,9),true,(168291/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[16, 19, 17, 397, 396, 395, 394],⟨areaIndex (5,7,9),true,(32001/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[402, 30, 398, 397, 396, 395],⟨areaIndex (5,8,9),false,(125339/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(125339/500000)⟩, ⟨areaIndex (5,7,9),true,(32001/200000)⟩, ⟨areaIndex (2,6,9),true,(168291/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(207723/500000)⟩, ⟨areaIndex (0,3,8),true,(7337/15625)⟩, ⟨areaIndex (0,5,9),true,(370971/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(35839/125000)⟩, ⟨areaIndex (2,4,9),true,(87551/500000)⟩, ⟨areaIndex (0,6,9),true,(179387/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(320619/1000000)⟩, ⟨areaIndex (2,4,9),true,(43131/250000)⟩, ⟨areaIndex (0,5,8),false,(99613/125000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 105,[31, 14],⟨areaIndex (3,5,8),true,(148669/250000)⟩⟩, ⟨.polynomial 1,[30, 467, 450],⟨areaIndex (0,2,5),true,(147831/500000)⟩⟩,
    ⟨.polynomial 2,[11, 459, 447],⟨areaIndex (0,2,8),true,(506619/1000000)⟩⟩, ⟨.polynomial 42,[473, 469, 24],⟨areaIndex (0,4,5),true,(378839/1000000)⟩⟩,
    ⟨.polynomial 4,[475, 16, 26],⟨areaIndex (0,4,8),true,(450479/1000000)⟩⟩, ⟨.polynomial 4,[361, 476, 27],⟨areaIndex (0,6,8),false,(74061/200000)⟩⟩,
    ⟨.polynomial 70,[477, 14, 431],⟨areaIndex (0,4,9),true,(365387/1000000)⟩⟩, ⟨.polynomial 88,[473, 468, 27],⟨areaIndex (0,5,6),true,(161837/500000)⟩⟩,
    ⟨.polynomial 46,[460, 24, 31],⟨areaIndex (2,4,5),true,(608239/1000000)⟩⟩, ⟨.polynomial 72,[16, 454, 24],⟨areaIndex (2,4,8),true,(199787/500000)⟩⟩,
    ⟨.polynomial 74,[13, 455, 24],⟨areaIndex (2,5,8),true,(85943/125000)⟩⟩, ⟨.polynomial 48,[13, 456, 427],⟨areaIndex (2,6,8),true,(354291/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(354291/1000000)⟩, ⟨areaIndex (2,5,8),true,(85943/125000)⟩, ⟨areaIndex (2,4,8),true,(199787/500000)⟩,
    ⟨areaIndex (2,4,5),true,(608239/1000000)⟩, ⟨areaIndex (0,5,6),true,(161837/500000)⟩, ⟨areaIndex (0,4,9),true,(365387/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(74061/200000)⟩, ⟨areaIndex (0,4,8),true,(450479/1000000)⟩, ⟨areaIndex (0,4,5),true,(378839/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(506619/1000000)⟩, ⟨areaIndex (0,2,5),true,(147831/500000)⟩, ⟨areaIndex (3,5,8),true,(148669/250000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 49,[18, 457, 25],⟨areaIndex (2,7,8),true,(5967/12500)⟩⟩, ⟨.polynomial 50,[417, 454, 28],⟨areaIndex (3,8,9),false,(7283/62500)⟩⟩,
    ⟨.polynomial 99,[37, 36, 435],⟨areaIndex (4,5,8),true,(340593/1000000)⟩⟩, ⟨.polynomial 6,[13, 27, 12, 7, 410],⟨areaIndex (0,5,8),true,(96389/200000)⟩⟩,
    ⟨.polynomial 93,[14, 44, 13, 482, 27],⟨areaIndex (0,2,7),true,(57093/500000)⟩⟩, ⟨.polynomial 56,[0, 29, 14, 478, 412],⟨areaIndex (0,7,8),true,(152981/1000000)⟩⟩,
    ⟨.polynomial 109,[43, 475, 27, 30, 430],⟨areaIndex (0,6,9),true,(182733/1000000)⟩⟩, ⟨.polynomial 100,[499, 22, 17, 473, 412],⟨areaIndex (2,3,5),true,(40991/250000)⟩⟩,
    ⟨.polynomial 101,[500, 22, 45, 474, 413],⟨areaIndex (2,3,6),true,(22573/200000)⟩⟩, ⟨.polynomial 80,[19, 9, 18, 37, 428],⟨areaIndex (0,2,6),true,(333019/1000000)⟩⟩,
    ⟨.polynomial 97,[18, 474, 493, 13, 436],⟨areaIndex (4,5,6),true,(4249/31250)⟩⟩, ⟨.polynomial 102,[494, 13, 18, 475, 437],⟨areaIndex (4,6,8),true,(117093/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(117093/1000000)⟩, ⟨areaIndex (4,5,6),true,(4249/31250)⟩, ⟨areaIndex (0,2,6),true,(333019/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(22573/200000)⟩, ⟨areaIndex (2,3,5),true,(40991/250000)⟩, ⟨areaIndex (0,6,9),true,(182733/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(152981/1000000)⟩, ⟨areaIndex (0,2,7),true,(57093/500000)⟩, ⟨areaIndex (0,5,8),true,(96389/200000)⟩,
    ⟨areaIndex (4,5,8),true,(340593/1000000)⟩, ⟨areaIndex (3,8,9),false,(7283/62500)⟩, ⟨areaIndex (2,7,8),true,(5967/12500)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 59,[20, 473, 490, 15, 437],⟨areaIndex (4,5,7),true,(12337/62500)⟩⟩, ⟨.polynomial 84,[17, 474, 491, 41, 438],⟨areaIndex (5,6,7),true,(141199/1000000)⟩⟩,
    ⟨.polynomial 106,[492, 15, 10, 475, 439],⟨areaIndex (5,7,8),true,(233869/1000000)⟩⟩, ⟨.polynomial 107,[7, 0, 476, 26, 434],⟨areaIndex (3,5,7),true,(52243/500000)⟩⟩,
    ⟨.polynomial 18,[6, 449, 20, 16, 22],⟨areaIndex (2,5,6),true,(12291/31250)⟩⟩, ⟨.polynomial 110,[21, 445, 10, 450, 23],⟨areaIndex (5,6,9),true,(127181/1000000)⟩⟩,
    ⟨.polynomial 87,[25, 475, 487, 20, 430],⟨areaIndex (0,2,8),true,(510031/1000000)⟩⟩, ⟨.polynomial 87,[26, 476, 488, 21, 443],⟨areaIndex (4,8,9),true,(134141/1000000)⟩⟩,
    ⟨.polynomial 111,[1, 453, 16, 20, 439],⟨areaIndex (0,6,8),true,(7607/31250)⟩⟩, ⟨.polynomial 98,[17, 478, 490, 22, 445],⟨areaIndex (5,8,9),true,(3691/20000)⟩⟩,
    ⟨.polynomial 112,[1, 479, 491, 22, 446],⟨areaIndex (6,8,9),true,(94321/1000000)⟩⟩, ⟨.polynomial 103,[17, 480, 492, 22, 447],⟨areaIndex (7,8,9),true,(9947/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(9947/100000)⟩, ⟨areaIndex (6,8,9),true,(94321/1000000)⟩, ⟨areaIndex (5,8,9),true,(3691/20000)⟩,
    ⟨areaIndex (0,6,8),true,(7607/31250)⟩, ⟨areaIndex (4,8,9),true,(134141/1000000)⟩, ⟨areaIndex (0,2,8),true,(510031/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(127181/1000000)⟩, ⟨areaIndex (2,5,6),true,(12291/31250)⟩, ⟨areaIndex (3,5,7),true,(52243/500000)⟩,
    ⟨areaIndex (5,7,8),true,(233869/1000000)⟩, ⟨areaIndex (5,6,7),true,(141199/1000000)⟩, ⟨areaIndex (4,5,7),true,(12337/62500)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 23,[40, 457, 20, 368, 439],⟨areaIndex (0,6,8),true,(62187/250000)⟩⟩, ⟨.polynomial 23,[31, 440, 41, 458, 369],⟨areaIndex (0,5,8),false,(157833/200000)⟩⟩,
    ⟨.polynomial 26,[31, 483, 495, 45, 438],⟨areaIndex (0,2,9),true,(324293/1000000)⟩⟩, ⟨.polynomial 113,[44, 4, 496, 9, 39],⟨areaIndex (0,6,9),true,(93383/500000)⟩⟩,
    ⟨.polynomial 30,[494, 8, 485, 481, 26],⟨areaIndex (2,4,9),true,(181279/1000000)⟩⟩, ⟨.polynomial 31,[0, 5, 486, 398, 441],⟨areaIndex (2,7,9),true,(146367/500000)⟩⟩,
    ⟨.polynomial 32,[483, 7, 475, 467, 442],⟨areaIndex (3,6,9),true,(14049/125000)⟩⟩, ⟨.polynomial 114,[13, 7, 44, 8, 43],⟨areaIndex (6,7,9),true,(110669/1000000)⟩⟩,
    ⟨.polynomial 38,[39, 501],⟨areaIndex (0,3,8),true,(474887/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[25, 36, 34, 444, 443, 442, 441],⟨areaIndex (2,5,9),true,(106981/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[25, 498, 34, 445, 444, 443, 442],⟨areaIndex (2,6,9),true,(84839/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[19, 22, 20, 446, 445, 444, 443],⟨areaIndex (5,7,9),true,(16511/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(16511/100000)⟩, ⟨areaIndex (2,6,9),true,(84839/500000)⟩, ⟨areaIndex (2,5,9),true,(106981/250000)⟩,
    ⟨areaIndex (0,3,8),true,(474887/1000000)⟩, ⟨areaIndex (6,7,9),true,(110669/1000000)⟩, ⟨areaIndex (3,6,9),true,(14049/125000)⟩,
    ⟨areaIndex (2,7,9),true,(146367/500000)⟩, ⟨areaIndex (2,4,9),true,(181279/1000000)⟩, ⟨areaIndex (0,6,9),true,(93383/500000)⟩,
    ⟨areaIndex (0,2,9),true,(324293/1000000)⟩, ⟨areaIndex (0,5,8),false,(157833/200000)⟩, ⟨areaIndex (0,6,8),true,(62187/250000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[451, 33, 447, 446, 445, 444],⟨areaIndex (5,8,9),false,(124499/500000)⟩⟩, ⟨.polynomial 105,[34, 15],⟨areaIndex (3,5,8),true,(122073/200000)⟩⟩,
    ⟨.polynomial 1,[33, 516, 499],⟨areaIndex (0,2,5),true,(150093/500000)⟩⟩, ⟨.polynomial 2,[12, 508, 496],⟨areaIndex (0,2,8),true,(510293/1000000)⟩⟩,
    ⟨.polynomial 42,[522, 518, 27],⟨areaIndex (0,4,5),true,(11981/31250)⟩⟩, ⟨.polynomial 4,[524, 16, 29],⟨areaIndex (0,4,8),true,(458841/1000000)⟩⟩,
    ⟨.polynomial 4,[410, 525, 30],⟨areaIndex (0,6,8),false,(183987/500000)⟩⟩, ⟨.polynomial 70,[526, 15, 480],⟨areaIndex (0,4,9),true,(186383/500000)⟩⟩,
    ⟨.polynomial 88,[522, 517, 30],⟨areaIndex (0,5,6),true,(327199/1000000)⟩⟩, ⟨.polynomial 46,[509, 28, 34],⟨areaIndex (2,4,5),true,(15557/25000)⟩⟩,
    ⟨.polynomial 72,[17, 503, 26],⟨areaIndex (2,4,8),true,(20421/50000)⟩⟩, ⟨.polynomial 74,[13, 504, 25],⟨areaIndex (2,5,8),true,(352737/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(352737/500000)⟩, ⟨areaIndex (2,4,8),true,(20421/50000)⟩, ⟨areaIndex (2,4,5),true,(15557/25000)⟩,
    ⟨areaIndex (0,5,6),true,(327199/1000000)⟩, ⟨areaIndex (0,4,9),true,(186383/500000)⟩, ⟨areaIndex (0,6,8),false,(183987/500000)⟩,
    ⟨areaIndex (0,4,8),true,(458841/1000000)⟩, ⟨areaIndex (0,4,5),true,(11981/31250)⟩, ⟨areaIndex (0,2,8),true,(510293/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(150093/500000)⟩, ⟨areaIndex (3,5,8),true,(122073/200000)⟩, ⟨areaIndex (5,8,9),false,(124499/500000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 48,[13, 505, 25],⟨areaIndex (2,6,8),true,(356999/1000000)⟩⟩, ⟨.polynomial 49,[19, 506, 25],⟨areaIndex (2,7,8),true,(121301/250000)⟩⟩,
    ⟨.polynomial 50,[466, 503, 30],⟨areaIndex (3,8,9),false,(113859/1000000)⟩⟩, ⟨.polynomial 52,[20, 496, 28],⟨areaIndex (3,6,8),true,(299713/1000000)⟩⟩,
    ⟨.polynomial 99,[41, 40, 485],⟨areaIndex (4,5,8),true,(346061/1000000)⟩⟩, ⟨.polynomial 78,[42, 490, 35],⟨areaIndex (4,5,9),true,(356149/1000000)⟩⟩,
    ⟨.polynomial 115,[493, 491, 22],⟨areaIndex (4,7,9),true,(296669/1000000)⟩⟩, ⟨.polynomial 6,[16, 30, 15, 10, 462],⟨areaIndex (0,5,8),true,(493999/1000000)⟩⟩,
    ⟨.polynomial 93,[17, 50, 16, 534, 30],⟨areaIndex (0,2,7),true,(118327/1000000)⟩⟩, ⟨.polynomial 56,[0, 32, 17, 530, 464],⟨areaIndex (0,7,8),true,(78597/500000)⟩⟩,
    ⟨.polynomial 109,[48, 527, 31, 33, 482],⟨areaIndex (0,6,9),true,(189429/1000000)⟩⟩, ⟨.polynomial 100,[551, 25, 20, 525, 464],⟨areaIndex (2,3,5),true,(41971/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(41971/250000)⟩, ⟨areaIndex (0,6,9),true,(189429/1000000)⟩, ⟨areaIndex (0,7,8),true,(78597/500000)⟩,
    ⟨areaIndex (0,2,7),true,(118327/1000000)⟩, ⟨areaIndex (0,5,8),true,(493999/1000000)⟩, ⟨areaIndex (4,7,9),true,(296669/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(356149/1000000)⟩, ⟨areaIndex (4,5,8),true,(346061/1000000)⟩, ⟨areaIndex (3,6,8),true,(299713/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(113859/1000000)⟩, ⟨areaIndex (2,7,8),true,(121301/250000)⟩, ⟨areaIndex (2,6,8),true,(356999/1000000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 80,[21, 11, 20, 43, 479],⟨areaIndex (0,2,6),true,(34349/100000)⟩⟩, ⟨.polynomial 97,[20, 525, 544, 15, 487],⟨areaIndex (4,5,6),true,(138529/1000000)⟩⟩,
    ⟨.polynomial 102,[545, 15, 20, 526, 488],⟨areaIndex (4,6,8),true,(119463/1000000)⟩⟩, ⟨.polynomial 59,[22, 524, 541, 17, 488],⟨areaIndex (4,5,7),true,(20111/100000)⟩⟩,
    ⟨.polynomial 84,[19, 525, 542, 47, 489],⟨areaIndex (5,6,7),true,(28817/200000)⟩⟩, ⟨.polynomial 106,[543, 17, 9, 526, 490],⟨areaIndex (5,7,8),true,(119933/500000)⟩⟩,
    ⟨.polynomial 107,[6, 0, 527, 28, 485],⟨areaIndex (3,5,7),true,(5413/50000)⟩⟩, ⟨.polynomial 18,[6, 500, 22, 18, 24],⟨areaIndex (2,5,6),true,(101063/250000)⟩⟩,
    ⟨.polynomial 110,[23, 45, 9, 501, 25],⟨areaIndex (5,6,9),true,(4117/31250)⟩⟩, ⟨.polynomial 87,[27, 526, 538, 22, 481],⟨areaIndex (0,2,8),true,(130089/250000)⟩⟩,
    ⟨.polynomial 87,[28, 527, 539, 23, 494],⟨areaIndex (4,8,9),true,(136857/1000000)⟩⟩, ⟨.polynomial 87,[495, 483, 540, 24, 528],⟨areaIndex (0,4,8),false,(57381/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(57381/100000)⟩, ⟨areaIndex (4,8,9),true,(136857/1000000)⟩, ⟨areaIndex (0,2,8),true,(130089/250000)⟩,
    ⟨areaIndex (5,6,9),true,(4117/31250)⟩, ⟨areaIndex (2,5,6),true,(101063/250000)⟩, ⟨areaIndex (3,5,7),true,(5413/50000)⟩,
    ⟨areaIndex (5,7,8),true,(119933/500000)⟩, ⟨areaIndex (5,6,7),true,(28817/200000)⟩, ⟨areaIndex (4,5,7),true,(20111/100000)⟩,
    ⟨areaIndex (4,6,8),true,(119463/1000000)⟩, ⟨areaIndex (4,5,6),true,(138529/1000000)⟩, ⟨areaIndex (0,2,6),true,(34349/100000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 111,[2, 505, 16, 23, 491],⟨areaIndex (0,6,8),true,(250753/1000000)⟩⟩, ⟨.polynomial 98,[17, 530, 542, 25, 497],⟨areaIndex (5,8,9),true,(189281/1000000)⟩⟩,
    ⟨.polynomial 112,[1, 531, 543, 25, 498],⟨areaIndex (6,8,9),true,(19181/200000)⟩⟩, ⟨.polynomial 103,[17, 532, 544, 25, 499],⟨areaIndex (7,8,9),true,(101373/1000000)⟩⟩,
    ⟨.polynomial 23,[43, 509, 20, 24, 491],⟨areaIndex (0,6,8),true,(255563/1000000)⟩⟩, ⟨.polynomial 23,[34, 492, 44, 510, 25],⟨areaIndex (0,5,8),false,(388051/500000)⟩⟩,
    ⟨.polynomial 26,[34, 535, 547, 49, 490],⟨areaIndex (0,2,9),true,(332427/1000000)⟩⟩, ⟨.polynomial 26,[484, 491, 548, 50, 536],⟨areaIndex (0,4,9),false,(490951/1000000)⟩⟩,
    ⟨.polynomial 30,[546, 9, 537, 533, 29],⟨areaIndex (2,4,9),true,(187747/1000000)⟩⟩, ⟨.polynomial 67,[0, 7, 538, 27, 493],⟨areaIndex (2,5,9),true,(442959/1000000)⟩⟩,
    ⟨.polynomial 116,[1, 7, 539, 519, 494],⟨areaIndex (2,6,9),true,(85983/500000)⟩⟩, ⟨.polynomial 31,[2, 7, 540, 28, 495],⟨areaIndex (2,7,9),true,(300791/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(300791/1000000)⟩, ⟨areaIndex (2,6,9),true,(85983/500000)⟩, ⟨areaIndex (2,5,9),true,(442959/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(187747/1000000)⟩, ⟨areaIndex (0,4,9),false,(490951/1000000)⟩, ⟨areaIndex (0,2,9),true,(332427/1000000)⟩,
    ⟨areaIndex (0,5,8),false,(388051/500000)⟩, ⟨areaIndex (0,6,8),true,(255563/1000000)⟩, ⟨areaIndex (7,8,9),true,(101373/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(19181/200000)⟩, ⟨areaIndex (5,8,9),true,(189281/1000000)⟩, ⟨areaIndex (0,6,8),true,(250753/1000000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 32,[537, 9, 529, 521, 496],⟨areaIndex (3,6,9),true,(113343/1000000)⟩⟩, ⟨.polynomial 114,[16, 9, 49, 10, 48],⟨areaIndex (6,7,9),true,(11723/100000)⟩⟩,
    ⟨.polynomial 38,[44, 555],⟨areaIndex (0,3,8),true,(14997/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[20, 23, 21, 498, 497, 496, 495],⟨areaIndex (5,7,9),true,(6779/40000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[503, 35, 499, 498, 497, 496],⟨areaIndex (5,8,9),false,(247507/1000000)⟩⟩, ⟨.polynomial 1,[32, 567, 550],⟨areaIndex (0,2,5),true,(304327/1000000)⟩⟩,
    ⟨.polynomial 42,[572, 568, 26],⟨areaIndex (0,4,5),true,(38711/100000)⟩⟩, ⟨.polynomial 4,[574, 14, 28],⟨areaIndex (0,4,8),true,(234013/500000)⟩⟩,
    ⟨.polynomial 4,[20, 575, 29],⟨areaIndex (0,6,8),false,(361347/1000000)⟩⟩, ⟨.polynomial 88,[571, 566, 28],⟨areaIndex (0,5,6),true,(66017/200000)⟩⟩,
    ⟨.polynomial 46,[558, 26, 32],⟨areaIndex (2,4,5),true,(635781/1000000)⟩⟩, ⟨.polynomial 72,[14, 552, 24],⟨areaIndex (2,4,8),true,(104401/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(104401/250000)⟩, ⟨areaIndex (2,4,5),true,(635781/1000000)⟩, ⟨areaIndex (0,5,6),true,(66017/200000)⟩,
    ⟨areaIndex (0,6,8),false,(361347/1000000)⟩, ⟨areaIndex (0,4,8),true,(234013/500000)⟩, ⟨areaIndex (0,4,5),true,(38711/100000)⟩,
    ⟨areaIndex (0,2,5),true,(304327/1000000)⟩, ⟨areaIndex (5,8,9),false,(247507/1000000)⟩, ⟨areaIndex (5,7,9),true,(6779/40000)⟩,
    ⟨areaIndex (0,3,8),true,(14997/31250)⟩, ⟨areaIndex (6,7,9),true,(11723/100000)⟩, ⟨areaIndex (3,6,9),true,(113343/1000000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 74,[14, 553, 22],⟨areaIndex (2,5,8),true,(18131/25000)⟩⟩, ⟨.polynomial 48,[14, 554, 22],⟨areaIndex (2,6,8),true,(360871/1000000)⟩⟩,
    ⟨.polynomial 49,[14, 555, 22],⟨areaIndex (2,7,8),true,(123791/250000)⟩⟩, ⟨.polynomial 50,[515, 552, 28],⟨areaIndex (3,8,9),false,(111143/1000000)⟩⟩,
    ⟨.polynomial 52,[15, 545, 25],⟨areaIndex (3,6,8),true,(37781/125000)⟩⟩, ⟨.polynomial 78,[39, 538, 32],⟨areaIndex (4,5,9),true,(363273/1000000)⟩⟩,
    ⟨.polynomial 115,[541, 539, 16],⟨areaIndex (4,7,9),true,(30323/100000)⟩⟩, ⟨.polynomial 6,[13, 26, 33, 9, 510],⟨areaIndex (0,5,8),true,(510147/1000000)⟩⟩,
    ⟨.polynomial 93,[14, 46, 34, 582, 26],⟨areaIndex (0,2,7),true,(123993/1000000)⟩⟩, ⟨.polynomial 56,[0, 28, 35, 578, 512],⟨areaIndex (0,7,8),true,(40929/250000)⟩⟩,
    ⟨.polynomial 109,[45, 575, 27, 29, 530],⟨areaIndex (0,6,9),true,(198359/1000000)⟩⟩, ⟨.polynomial 80,[17, 9, 37, 39, 526],⟨areaIndex (0,2,6),true,(357221/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(357221/1000000)⟩, ⟨areaIndex (0,6,9),true,(198359/1000000)⟩, ⟨areaIndex (0,7,8),true,(40929/250000)⟩,
    ⟨areaIndex (0,2,7),true,(123993/1000000)⟩, ⟨areaIndex (0,5,8),true,(510147/1000000)⟩, ⟨areaIndex (4,7,9),true,(30323/100000)⟩,
    ⟨areaIndex (4,5,9),true,(363273/1000000)⟩, ⟨areaIndex (3,6,8),true,(37781/125000)⟩, ⟨areaIndex (3,8,9),false,(111143/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(123791/250000)⟩, ⟨areaIndex (2,6,8),true,(360871/1000000)⟩, ⟨areaIndex (2,5,8),true,(18131/25000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 102,[591, 12, 16, 572, 534],⟨areaIndex (4,6,8),true,(121993/1000000)⟩⟩, ⟨.polynomial 58,[18, 546, 592, 7, 29],⟨areaIndex (4,5,6),true,(142143/1000000)⟩⟩,
    ⟨.polynomial 59,[19, 571, 588, 15, 535],⟨areaIndex (4,5,7),true,(204553/1000000)⟩⟩, ⟨.polynomial 84,[17, 572, 589, 43, 536],⟨areaIndex (5,6,7),true,(146849/1000000)⟩⟩,
    ⟨.polynomial 18,[4, 545, 18, 14, 19],⟨areaIndex (2,5,6),true,(105397/250000)⟩⟩, ⟨.polynomial 110,[19, 38, 6, 546, 20],⟨areaIndex (5,6,9),true,(138659/1000000)⟩⟩,
    ⟨.polynomial 87,[22, 571, 583, 18, 526],⟨areaIndex (0,2,8),true,(265689/500000)⟩⟩, ⟨.polynomial 87,[23, 572, 584, 19, 539],⟨areaIndex (4,8,9),true,(34939/250000)⟩⟩,
    ⟨.polynomial 87,[540, 528, 585, 20, 573],⟨areaIndex (0,4,8),false,(282313/500000)⟩⟩, ⟨.polynomial 111,[2, 550, 13, 19, 536],⟨areaIndex (0,6,8),true,(65133/250000)⟩⟩,
    ⟨.polynomial 98,[14, 575, 587, 21, 542],⟨areaIndex (5,8,9),true,(194949/1000000)⟩⟩, ⟨.polynomial 112,[1, 576, 588, 21, 543],⟨areaIndex (6,8,9),true,(4903/50000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(4903/50000)⟩, ⟨areaIndex (5,8,9),true,(194949/1000000)⟩, ⟨areaIndex (0,6,8),true,(65133/250000)⟩,
    ⟨areaIndex (0,4,8),false,(282313/500000)⟩, ⟨areaIndex (4,8,9),true,(34939/250000)⟩, ⟨areaIndex (0,2,8),true,(265689/500000)⟩,
    ⟨areaIndex (5,6,9),true,(138659/1000000)⟩, ⟨areaIndex (2,5,6),true,(105397/250000)⟩, ⟨areaIndex (5,6,7),true,(146849/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(204553/1000000)⟩, ⟨areaIndex (4,5,6),true,(142143/1000000)⟩, ⟨areaIndex (4,6,8),true,(121993/1000000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 103,[14, 577, 589, 21, 544],⟨areaIndex (7,8,9),true,(51987/500000)⟩⟩, ⟨.polynomial 23,[34, 554, 17, 20, 536],⟨areaIndex (0,6,8),true,(264337/1000000)⟩⟩,
    ⟨.polynomial 23,[29, 537, 35, 555, 21],⟨areaIndex (0,5,8),false,(751557/1000000)⟩⟩, ⟨.polynomial 26,[528, 535, 592, 42, 580],⟨areaIndex (0,4,9),false,(484483/1000000)⟩⟩,
    ⟨.polynomial 30,[590, 8, 581, 577, 24],⟨areaIndex (2,4,9),true,(4869/25000)⟩⟩, ⟨.polynomial 67,[0, 6, 582, 23, 537],⟨areaIndex (2,5,9),true,(11573/25000)⟩⟩,
    ⟨.polynomial 116,[1, 6, 583, 563, 538],⟨areaIndex (2,6,9),true,(179013/1000000)⟩⟩, ⟨.polynomial 31,[2, 6, 584, 24, 539],⟨areaIndex (2,7,9),true,(312583/1000000)⟩⟩,
    ⟨.polynomial 32,[581, 8, 573, 565, 540],⟨areaIndex (3,6,9),true,(28659/250000)⟩⟩, ⟨.polynomial 114,[15, 8, 41, 9, 40],⟨areaIndex (6,7,9),true,(125393/1000000)⟩⟩,
    ⟨.polynomial 38,[38, 599],⟨areaIndex (0,3,8),true,(97083/200000)⟩⟩, ⟨.polynomial 1,[26, 609, 592],⟨areaIndex (0,2,5),true,(309993/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(309993/1000000)⟩, ⟨areaIndex (0,3,8),true,(97083/200000)⟩, ⟨areaIndex (6,7,9),true,(125393/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28659/250000)⟩, ⟨areaIndex (2,7,9),true,(312583/1000000)⟩, ⟨areaIndex (2,6,9),true,(179013/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(11573/25000)⟩, ⟨areaIndex (2,4,9),true,(4869/25000)⟩, ⟨areaIndex (0,4,9),false,(484483/1000000)⟩,
    ⟨areaIndex (0,5,8),false,(751557/1000000)⟩, ⟨areaIndex (0,6,8),true,(264337/1000000)⟩, ⟨areaIndex (7,8,9),true,(51987/500000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 42,[614, 610, 21],⟨areaIndex (0,4,5),true,(390553/1000000)⟩⟩, ⟨.polynomial 4,[616, 11, 24],⟨areaIndex (0,4,8),true,(47933/100000)⟩⟩,
    ⟨.polynomial 4,[17, 617, 25],⟨areaIndex (0,6,8),false,(349633/1000000)⟩⟩, ⟨.polynomial 70,[11, 618, 572],⟨areaIndex (0,6,9),false,(298483/1000000)⟩⟩,
    ⟨.polynomial 88,[614, 609, 24],⟨areaIndex (0,5,6),true,(332849/1000000)⟩⟩, ⟨.polynomial 46,[601, 24, 27],⟨areaIndex (2,4,5),true,(656731/1000000)⟩⟩,
    ⟨.polynomial 72,[13, 595, 22],⟨areaIndex (2,4,8),true,(106879/250000)⟩⟩, ⟨.polynomial 74,[13, 596, 20],⟨areaIndex (2,5,8),true,(750869/1000000)⟩⟩,
    ⟨.polynomial 48,[13, 597, 20],⟨areaIndex (2,6,8),true,(370073/1000000)⟩⟩, ⟨.polynomial 49,[13, 598, 20],⟨areaIndex (2,7,8),true,(509557/1000000)⟩⟩,
    ⟨.polynomial 50,[558, 595, 26],⟨areaIndex (3,8,9),false,(27061/250000)⟩⟩, ⟨.polynomial 52,[14, 588, 23],⟨areaIndex (3,6,8),true,(9553/31250)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(9553/31250)⟩, ⟨areaIndex (3,8,9),false,(27061/250000)⟩, ⟨areaIndex (2,7,8),true,(509557/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(370073/1000000)⟩, ⟨areaIndex (2,5,8),true,(750869/1000000)⟩, ⟨areaIndex (2,4,8),true,(106879/250000)⟩,
    ⟨areaIndex (2,4,5),true,(656731/1000000)⟩, ⟨areaIndex (0,5,6),true,(332849/1000000)⟩, ⟨areaIndex (0,6,9),false,(298483/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(349633/1000000)⟩, ⟨areaIndex (0,4,8),true,(47933/100000)⟩, ⟨areaIndex (0,4,5),true,(390553/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 78,[34, 581, 30],⟨areaIndex (4,5,9),true,(186901/500000)⟩⟩, ⟨.polynomial 115,[584, 582, 15],⟨areaIndex (4,7,9),true,(311393/1000000)⟩⟩,
    ⟨.polynomial 6,[14, 24, 31, 9, 553],⟨areaIndex (0,5,8),true,(132277/250000)⟩⟩, ⟨.polynomial 93,[15, 41, 32, 625, 24],⟨areaIndex (0,2,7),true,(133281/1000000)⟩⟩,
    ⟨.polynomial 56,[0, 26, 33, 621, 555],⟨areaIndex (0,7,8),true,(34611/200000)⟩⟩, ⟨.polynomial 80,[17, 8, 34, 36, 568],⟨areaIndex (0,2,6),true,(188967/500000)⟩⟩,
    ⟨.polynomial 102,[633, 11, 16, 614, 576],⟨areaIndex (4,6,8),true,(31229/250000)⟩⟩, ⟨.polynomial 59,[18, 612, 629, 13, 576],⟨areaIndex (4,5,7),true,(209431/1000000)⟩⟩,
    ⟨.polynomial 84,[15, 613, 630, 39, 577],⟨areaIndex (5,6,7),true,(150869/1000000)⟩⟩, ⟨.polynomial 117,[40, 34, 27, 586, 572],⟨areaIndex (5,6,9),true,(139729/1000000)⟩⟩,
    ⟨.polynomial 18,[4, 587, 17, 13, 19],⟨areaIndex (2,5,6),true,(90567/200000)⟩⟩, ⟨.polynomial 118,[638, 1, 18, 592, 19],⟨areaIndex (4,5,6),true,(147243/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(147243/1000000)⟩, ⟨areaIndex (2,5,6),true,(90567/200000)⟩, ⟨areaIndex (5,6,9),true,(139729/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(150869/1000000)⟩, ⟨areaIndex (4,5,7),true,(209431/1000000)⟩, ⟨areaIndex (4,6,8),true,(31229/250000)⟩,
    ⟨areaIndex (0,2,6),true,(188967/500000)⟩, ⟨areaIndex (0,7,8),true,(34611/200000)⟩, ⟨areaIndex (0,2,7),true,(133281/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(132277/250000)⟩, ⟨areaIndex (4,7,9),true,(311393/1000000)⟩, ⟨areaIndex (4,5,9),true,(186901/500000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 87,[22, 613, 625, 17, 568],⟨areaIndex (0,2,8),true,(544107/1000000)⟩⟩, ⟨.polynomial 87,[23, 614, 626, 18, 581],⟨areaIndex (4,8,9),true,(2236/15625)⟩⟩,
    ⟨.polynomial 87,[582, 570, 627, 19, 615],⟨areaIndex (0,4,8),false,(277357/500000)⟩⟩, ⟨.polynomial 111,[2, 592, 12, 18, 578],⟨areaIndex (0,6,8),true,(274919/1000000)⟩⟩,
    ⟨.polynomial 111,[25, 579, 3, 593, 19],⟨areaIndex (0,5,8),false,(710061/1000000)⟩⟩, ⟨.polynomial 98,[14, 618, 630, 21, 585],⟨areaIndex (5,8,9),true,(40397/200000)⟩⟩,
    ⟨.polynomial 112,[2, 619, 631, 21, 586],⟨areaIndex (6,8,9),true,(50891/500000)⟩⟩, ⟨.polynomial 103,[14, 620, 632, 21, 587],⟨areaIndex (7,8,9),true,(107719/1000000)⟩⟩,
    ⟨.polynomial 23,[33, 597, 17, 20, 579],⟨areaIndex (0,6,8),true,(34383/125000)⟩⟩, ⟨.polynomial 26,[570, 577, 634, 40, 622],⟨areaIndex (0,4,9),false,(47747/100000)⟩⟩,
    ⟨.polynomial 30,[632, 8, 623, 619, 23],⟨areaIndex (2,4,9),true,(202853/1000000)⟩⟩, ⟨.polynomial 67,[0, 5, 624, 22, 579],⟨areaIndex (2,5,9),true,(30539/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(30539/62500)⟩, ⟨areaIndex (2,4,9),true,(202853/1000000)⟩, ⟨areaIndex (0,4,9),false,(47747/100000)⟩,
    ⟨areaIndex (0,6,8),true,(34383/125000)⟩, ⟨areaIndex (7,8,9),true,(107719/1000000)⟩, ⟨areaIndex (6,8,9),true,(50891/500000)⟩,
    ⟨areaIndex (5,8,9),true,(40397/200000)⟩, ⟨areaIndex (0,5,8),false,(710061/1000000)⟩, ⟨areaIndex (0,6,8),true,(274919/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(277357/500000)⟩, ⟨areaIndex (4,8,9),true,(2236/15625)⟩, ⟨areaIndex (0,2,8),true,(544107/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 116,[1, 5, 625, 605, 580],⟨areaIndex (2,6,9),true,(37801/200000)⟩⟩, ⟨.polynomial 31,[2, 5, 626, 23, 581],⟨areaIndex (2,7,9),true,(32781/100000)⟩⟩,
    ⟨.polynomial 1,[22, 648, 631],⟨areaIndex (0,2,5),true,(319281/1000000)⟩⟩, ⟨.polynomial 42,[653, 649, 19],⟨areaIndex (0,4,5),true,(395431/1000000)⟩⟩,
    ⟨.polynomial 4,[655, 7, 21],⟨areaIndex (0,4,8),true,(24649/50000)⟩⟩, ⟨.polynomial 4,[14, 656, 22],⟨areaIndex (0,6,8),false,(168399/500000)⟩⟩,
    ⟨.polynomial 70,[8, 657, 611],⟨areaIndex (0,6,9),false,(29147/100000)⟩⟩, ⟨.polynomial 88,[653, 648, 22],⟨areaIndex (0,5,6),true,(336869/1000000)⟩⟩,
    ⟨.polynomial 119,[15, 654, 27],⟨areaIndex (5,7,8),false,(222003/500000)⟩⟩, ⟨.polynomial 46,[641, 22, 21],⟨areaIndex (2,4,5),true,(346539/500000)⟩⟩,
    ⟨.polynomial 72,[11, 635, 20],⟨areaIndex (2,4,8),true,(438957/1000000)⟩⟩, ⟨.polynomial 48,[10, 636, 16],⟨areaIndex (2,6,8),true,(383787/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(383787/1000000)⟩, ⟨areaIndex (2,4,8),true,(438957/1000000)⟩, ⟨areaIndex (2,4,5),true,(346539/500000)⟩,
    ⟨areaIndex (5,7,8),false,(222003/500000)⟩, ⟨areaIndex (0,5,6),true,(336869/1000000)⟩, ⟨areaIndex (0,6,9),false,(29147/100000)⟩,
    ⟨areaIndex (0,6,8),false,(168399/500000)⟩, ⟨areaIndex (0,4,8),true,(24649/50000)⟩, ⟨areaIndex (0,4,5),true,(395431/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(319281/1000000)⟩, ⟨areaIndex (2,7,9),true,(32781/100000)⟩, ⟨areaIndex (2,6,9),true,(37801/200000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 49,[10, 637, 16],⟨areaIndex (2,7,8),true,(528529/1000000)⟩⟩, ⟨.polynomial 50,[597, 634, 23],⟨areaIndex (3,8,9),false,(1639/15625)⟩⟩,
    ⟨.polynomial 99,[26, 31, 615],⟨areaIndex (4,5,8),true,(365159/1000000)⟩⟩, ⟨.polynomial 6,[12, 18, 26, 7, 590],⟨areaIndex (0,5,8),true,(277131/500000)⟩⟩,
    ⟨.polynomial 93,[13, 35, 27, 662, 23],⟨areaIndex (0,2,7),true,(74539/500000)⟩⟩, ⟨.polynomial 56,[0, 20, 28, 658, 592],⟨areaIndex (0,7,8),true,(187281/1000000)⟩⟩,
    ⟨.polynomial 80,[15, 6, 29, 31, 605],⟨areaIndex (0,2,6),true,(41161/100000)⟩⟩, ⟨.polynomial 102,[670, 8, 14, 651, 613],⟨areaIndex (4,6,8),true,(32093/250000)⟩⟩,
    ⟨.polynomial 59,[16, 649, 666, 10, 613],⟨areaIndex (4,5,7),true,(8707/40000)⟩⟩, ⟨.polynomial 84,[13, 650, 667, 34, 614],⟨areaIndex (5,6,7),true,(78961/500000)⟩⟩,
    ⟨.polynomial 117,[35, 28, 22, 623, 609],⟨areaIndex (5,6,9),true,(152747/1000000)⟩⟩, ⟨.polynomial 18,[4, 624, 15, 11, 17],⟨areaIndex (2,5,6),true,(19901/40000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(19901/40000)⟩, ⟨areaIndex (5,6,9),true,(152747/1000000)⟩, ⟨areaIndex (5,6,7),true,(78961/500000)⟩,
    ⟨areaIndex (4,5,7),true,(8707/40000)⟩, ⟨areaIndex (4,6,8),true,(32093/250000)⟩, ⟨areaIndex (0,2,6),true,(41161/100000)⟩,
    ⟨areaIndex (0,7,8),true,(187281/1000000)⟩, ⟨areaIndex (0,2,7),true,(74539/500000)⟩, ⟨areaIndex (0,5,8),true,(277131/500000)⟩,
    ⟨areaIndex (4,5,8),true,(365159/1000000)⟩, ⟨areaIndex (3,8,9),false,(1639/15625)⟩, ⟨areaIndex (2,7,8),true,(528529/1000000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 118,[675, 1, 16, 629, 17],⟨areaIndex (4,5,6),true,(78111/500000)⟩⟩, ⟨.polynomial 21,[671, 12, 7, 654, 16],⟨areaIndex (0,2,7),true,(149931/1000000)⟩⟩,
    ⟨.polynomial 120,[37, 11, 10, 15, 613],⟨areaIndex (0,4,8),true,(493119/1000000)⟩⟩, ⟨.polynomial 87,[0, 652, 664, 16, 607],⟨areaIndex (0,2,8),true,(111849/200000)⟩⟩,
    ⟨.polynomial 87,[1, 653, 665, 17, 620],⟨areaIndex (4,8,9),true,(29417/200000)⟩⟩, ⟨.polynomial 87,[621, 609, 666, 18, 654],⟨areaIndex (0,4,8),false,(543273/1000000)⟩⟩,
    ⟨.polynomial 111,[2, 631, 14, 18, 617],⟨areaIndex (0,6,8),true,(73839/250000)⟩⟩, ⟨.polynomial 112,[0, 656, 668, 19, 623],⟨areaIndex (6,8,9),true,(107171/1000000)⟩⟩,
    ⟨.polynomial 30,[666, 3, 657, 653, 18],⟨areaIndex (2,4,9),true,(212857/1000000)⟩⟩, ⟨.polynomial 116,[0, 1, 658, 638, 613],⟨areaIndex (2,6,9),true,(101487/500000)⟩⟩,
    ⟨.polynomial 1,[8, 680, 663],⟨areaIndex (0,2,5),true,(335931/1000000)⟩⟩, ⟨.polynomial 42,[685, 681, 14],⟨areaIndex (0,4,5),true,(16147/40000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(16147/40000)⟩, ⟨areaIndex (0,2,5),true,(335931/1000000)⟩, ⟨areaIndex (2,6,9),true,(101487/500000)⟩,
    ⟨areaIndex (2,4,9),true,(212857/1000000)⟩, ⟨areaIndex (6,8,9),true,(107171/1000000)⟩, ⟨areaIndex (0,6,8),true,(73839/250000)⟩,
    ⟨areaIndex (0,4,8),false,(543273/1000000)⟩, ⟨areaIndex (4,8,9),true,(29417/200000)⟩, ⟨areaIndex (0,2,8),true,(111849/200000)⟩,
    ⟨areaIndex (0,4,8),true,(493119/1000000)⟩, ⟨areaIndex (0,2,7),true,(149931/1000000)⟩, ⟨areaIndex (4,5,6),true,(78111/500000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 4,[6, 687, 16],⟨areaIndex (0,6,8),false,(321901/1000000)⟩⟩, ⟨.polynomial 88,[683, 678, 15],⟨areaIndex (0,5,6),true,(171961/500000)⟩⟩,
    ⟨.polynomial 46,[670, 14, 13],⟨areaIndex (2,4,5),true,(746747/1000000)⟩⟩, ⟨.polynomial 72,[6, 664, 10],⟨areaIndex (2,4,8),true,(226471/500000)⟩⟩,
    ⟨.polynomial 48,[6, 665, 8],⟨areaIndex (2,6,8),true,(80629/200000)⟩⟩, ⟨.polynomial 99,[16, 21, 642],⟨areaIndex (4,5,8),true,(188797/500000)⟩⟩,
    ⟨.polynomial 121,[7, 2, 14, 3, 629],⟨areaIndex (0,2,4),true,(635693/1000000)⟩⟩, ⟨.polynomial 121,[637, 630, 8, 3, 15],⟨areaIndex (2,4,5),false,(404989/500000)⟩⟩,
    ⟨.polynomial 80,[9, 3, 16, 20, 619],⟨areaIndex (2,5,8),true,(211423/250000)⟩⟩, ⟨.polynomial 80,[620, 632, 10, 4, 17],⟨areaIndex (2,5,6),false,(541789/1000000)⟩⟩,
    ⟨.polynomial 122,[3, 4, 10, 6, 2],⟨areaIndex (0,4,8),true,(261041/500000)⟩⟩, ⟨.polynomial 122,[4, 5, 11, 7, 17],⟨areaIndex (2,4,5),true,(48649/62500)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(48649/62500)⟩, ⟨areaIndex (0,4,8),true,(261041/500000)⟩, ⟨areaIndex (2,5,6),false,(541789/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(211423/250000)⟩, ⟨areaIndex (2,4,5),false,(404989/500000)⟩, ⟨areaIndex (0,2,4),true,(635693/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(188797/500000)⟩, ⟨areaIndex (2,6,8),true,(80629/200000)⟩, ⟨areaIndex (2,4,8),true,(226471/500000)⟩,
    ⟨areaIndex (2,4,5),true,(746747/1000000)⟩, ⟨areaIndex (0,5,6),true,(171961/500000)⟩, ⟨areaIndex (0,6,8),false,(321901/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 122,[18, 4, 12, 8, 5],⟨areaIndex (4,5,8),false,(80919/200000)⟩⟩, ⟨.polynomial 102,[700, 9, 2, 681, 643],⟨areaIndex (4,6,8),true,(134307/1000000)⟩⟩,
    ⟨.polynomial 123,[14, 0, 701, 8, 20],⟨areaIndex (4,5,6),true,(82217/500000)⟩⟩, ⟨.polynomial 124,[3, 652, 6, 0, 2],⟨areaIndex (2,5,6),true,(522621/1000000)⟩⟩,
    ⟨.polynomial 124,[6, 3, 4, 653, 7],⟨areaIndex (4,5,6),false,(43401/250000)⟩⟩, ⟨.polynomial 125,[704, 1, 15, 685, 0],⟨areaIndex (0,2,6),true,(29013/62500)⟩⟩,
    ⟨.polynomial 18,[0, 655, 16, 13, 8],⟨areaIndex (0,6,8),true,(67119/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(67119/200000)⟩, ⟨areaIndex (0,2,6),true,(29013/62500)⟩, ⟨areaIndex (4,5,6),false,(43401/250000)⟩,
    ⟨areaIndex (2,5,6),true,(522621/1000000)⟩, ⟨areaIndex (4,5,6),true,(82217/500000)⟩, ⟨areaIndex (4,6,8),true,(134307/1000000)⟩,
    ⟨areaIndex (4,5,8),false,(80919/200000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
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
  exact false_of_endpoints (l := 0) (u := 18)
    (index := areaIndex (0,6,8)) (low := (67119/200000)) (high := (321901/1000000)) hb52
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpmmpm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
