module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmmpmmppp

/-! Scalar-area row `rmmppmmpmmppp` of the six-contact IIRR proof. -/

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


namespace rmmppmmpmmppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩,
    ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (0,2,1),false,(893109/4646561)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩,
    ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(279/1000)⟩,
    ⟨areaIndex (3,6,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
    ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(279/1000)⟩, ⟨areaIndex (0,4,1),true,(347/500)⟩,
    ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (2,4,5) true ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC009 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,3,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC018 p),
    cap_seed hs (0,3,5) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC034 p),
    cap_seed hs (0,3,4) true ((7016953/8875000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC017 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,1) true ((893109/4646561)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC045 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,7,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,6) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 6)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,4,5) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (0,4,1) 6)

def clause4 : Clause := [(rel4.index facts true).getD []]

def rel5 : Relation := (.fan (3,1,8) 9)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨0,4,5,6,7⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,0,2,5,9⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,0,2,6,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause15 : Clause := [(rel15.index facts true).getD []]

def rel16 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause16 : Clause := [(rel16.index facts true).getD []]

def rel17 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨3,4,6,8,9⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,0,2,5,1⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨4,0,3,1,6⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨4,0,5,1,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨5,0,4,6,7⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨6,0,4,5,7⟩)

def clause31 : Clause := [(rel31.index facts false).getD []]

def rel32 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause33 : Clause := [(rel33.index facts false).getD []]

def rel34 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause34 : Clause := [(rel34.index facts false).getD []]

def rel35 : Relation := (.plucker ⟨9,0,3,6,8⟩)

def clause35 : Clause := [(rel35.index facts false).getD []]

def rel36 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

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

def rel39 : Relation := (.fan (0,3,5) 7)

def clause39 : Clause := [(rel39.index facts true).getD []]

def rel40 : Relation := (.fan (0,4,6) 7)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.fan (0,6,9) 7)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (2,4,5) 6)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (2,5,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,1,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (2,6,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (3,4,5) 6)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (3,5,8) 9)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (3,6,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (3,7,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.plucker ⟨0,2,4,1,6⟩)

def clause50 : Clause := [(rel50.index facts false).getD []]

def rel51 : Relation := (.plucker ⟨0,2,4,6,7⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨0,3,4,6,7⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨0,4,5,7,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨3,0,4,8,9⟩)

def clause55 : Clause := [(rel55.index facts true).getD []]

def rel56 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause56 : Clause := [(rel56.index facts true).getD []]

def rel57 : Relation := (.plucker ⟨3,4,7,8,9⟩)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.plucker ⟨6,0,2,7,8⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.fan (0,2,6) 7)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.fan (0,3,6) 7)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.fan (3,4,8) 9)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨0,2,4,6,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨2,0,3,6,9⟩)

def clause65 : Clause := [(rel65.index facts false).getD []]

def rel66 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause67 : Clause := [(rel67.index facts true).getD []]

def rel68 : Relation := (.plucker ⟨9,0,2,6,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.fan (4,5,7) 6)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.fan (4,1,7) 6)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.fan (2,4,8) 9)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.fan (3,4,1) 7)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨7,3,4,5,1⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.fan (0,6,8) 7)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.fan (3,5,1) 7)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨7,0,4,5,6⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨8,0,2,1,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.plucker ⟨9,2,3,5,8⟩)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨9,0,2,3,5⟩)

def clause91 : Clause := [(rel91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 true (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 false (by decide) (by decide +kernel),
    equation_clause hs rel8 false (by decide) (by decide +kernel),
    equation_clause hs rel9 false (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 true (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 true (by decide) (by decide +kernel),
    equation_clause hs rel16 true (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 false (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 false (by decide) (by decide +kernel),
    equation_clause hs rel34 false (by decide) (by decide +kernel),
    equation_clause hs rel35 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    clause38_holds p hs,
    equation_clause hs rel39 true (by decide) (by decide +kernel),
    equation_clause hs rel40 true (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 false (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 true (by decide) (by decide +kernel),
    equation_clause hs rel56 true (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 false (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 true (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 true (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[23, 62, 52],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[20, 63, 38],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[20, 71, 37],⟨areaIndex (0,4,6),false,(570997/1000000)⟩⟩, ⟨.polynomial 2,[21, 76, 38],⟨areaIndex (0,5,6),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 3,[22, 76, 72],⟨areaIndex (4,5,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 4,[22, 78, 38],⟨areaIndex (0,1,6),false,(223233/500000)⟩⟩,
    ⟨.polynomial 5,[13, 43, 34],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 6,[91, 81, 90, 87, 27],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩,
    ⟨.polynomial 6,[92, 82, 91, 88, 33],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 7,[1, 79, 92, 84, 26],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩,
    ⟨.polynomial 8,[0, 81, 91, 85, 26],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩, ⟨.polynomial 8,[1, 82, 92, 86, 36],⟨areaIndex (0,5,8),true,(11997/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11997/40000)⟩, ⟨areaIndex (0,2,4),true,(123703/500000)⟩, ⟨areaIndex (0,2,5),true,(11919/125000)⟩,
    ⟨areaIndex (0,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(223233/500000)⟩, ⟨areaIndex (4,5,7),false,(570997/1000000)⟩, ⟨areaIndex (0,5,6),false,(384997/1000000)⟩,
    ⟨areaIndex (0,4,6),false,(570997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 9,[95, 83, 93, 86, 37],⟨areaIndex (0,1,8),true,(299601/1000000)⟩⟩, ⟨.polynomial 10,[88, 79, 85, 82, 10],⟨areaIndex (0,5,7),true,(128181/1000000)⟩⟩,
    ⟨.polynomial 11,[98, 72, 97, 75, 39],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 12,[98, 72, 96, 73, 40],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩,
    ⟨.polynomial 13,[100, 59, 95, 75, 14],⟨areaIndex (2,3,5),true,(94669/1000000)⟩⟩, ⟨.polynomial 14,[101, 56, 95, 76, 15],⟨areaIndex (2,3,6),true,(94669/1000000)⟩⟩,
    ⟨.polynomial 15,[9, 66, 94, 68, 25],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩, ⟨.polynomial 15,[10, 67, 95, 69, 41],⟨areaIndex (3,1,8),true,(283151/1000000)⟩⟩,
    ⟨.polynomial 16,[5, 67, 79, 70, 13],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩, ⟨.polynomial 17,[72, 58, 68, 65, 30],⟨areaIndex (3,5,9),true,(152181/1000000)⟩⟩,
    ⟨.polynomial 18,[72, 59, 69, 2, 31],⟨areaIndex (3,1,9),true,(53299/200000)⟩⟩, ⟨.polynomial 19,[72, 60, 70, 63, 32],⟨areaIndex (3,6,9),true,(50727/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(50727/500000)⟩, ⟨areaIndex (3,1,9),true,(53299/200000)⟩, ⟨areaIndex (3,5,9),true,(152181/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(12151/100000)⟩, ⟨areaIndex (3,1,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(94669/1000000)⟩, ⟨areaIndex (2,3,5),true,(94669/1000000)⟩, ⟨areaIndex (2,1,8),true,(325223/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,5,7),true,(128181/1000000)⟩, ⟨areaIndex (0,1,8),true,(299601/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 20,[99, 82, 49, 30, 41],⟨areaIndex (2,4,5),true,(402279/1000000)⟩⟩, ⟨.polynomial 21,[14, 58, 98, 83, 42],⟨areaIndex (2,4,6),true,(264683/1000000)⟩⟩,
    ⟨.polynomial 22,[7, 60, 101, 74, 37],⟨areaIndex (0,4,8),true,(63019/250000)⟩⟩, ⟨.polynomial 23,[8, 60, 100, 77, 44],⟨areaIndex (3,4,6),true,(268363/1000000)⟩⟩,
    ⟨.polynomial 24,[9, 60, 100, 78, 45],⟨areaIndex (3,4,7),true,(21779/125000)⟩⟩, ⟨.polynomial 25,[104, 62, 102, 65, 46],⟨areaIndex (4,5,6),true,(110559/1000000)⟩⟩,
    ⟨.polynomial 26,[104, 64, 3, 66, 48],⟨areaIndex (4,1,8),true,(116229/1000000)⟩⟩, ⟨.polynomial 27,[81, 62, 78, 0, 40],⟨areaIndex (4,1,9),true,(220971/1000000)⟩⟩,
    ⟨.polynomial 28,[107, 62, 18, 2, 27],⟨areaIndex (0,5,6),true,(34463/250000)⟩⟩, ⟨.polynomial 29,[116, 83, 107, 18, 47],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩,
    ⟨.polynomial 30,[0, 2, 108, 11, 44],⟨areaIndex (0,1,9),true,(5597/25000)⟩⟩, ⟨.polynomial 31,[108, 65, 101, 5, 31],⟨areaIndex (4,6,7),true,(94101/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(94101/1000000)⟩, ⟨areaIndex (0,1,9),true,(5597/25000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(34463/250000)⟩, ⟨areaIndex (4,1,9),true,(220971/1000000)⟩, ⟨areaIndex (4,1,8),true,(116229/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(110559/1000000)⟩, ⟨areaIndex (3,4,7),true,(21779/125000)⟩, ⟨areaIndex (3,4,6),true,(268363/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(63019/250000)⟩, ⟨areaIndex (2,4,6),true,(264683/1000000)⟩, ⟨areaIndex (2,4,5),true,(402279/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[9, 88, 98, 93, 40],⟨areaIndex (0,2,8),true,(63729/200000)⟩⟩, ⟨.polynomial 33,[104, 74, 99, 15, 35],⟨areaIndex (5,8,9),true,(10973/100000)⟩⟩,
    ⟨.polynomial 34,[3, 75, 100, 15, 36],⟨areaIndex (1,8,9),true,(62397/500000)⟩⟩, ⟨.polynomial 35,[103, 76, 101, 15, 37],⟨areaIndex (6,8,9),true,(4841/50000)⟩⟩,
    ⟨.polynomial 36,[49],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 37,[46],⟨areaIndex (3,1,8),true,(288607/1000000)⟩⟩,
    ⟨.polynomial 37,[49],⟨areaIndex (4,1,8),true,(221841/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[127, 32, 6, 46, 45, 44, 43],⟨areaIndex (0,2,9),true,(3933/20000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[123, 119, 32, 47, 46, 45, 44],⟨areaIndex (0,5,9),true,(6217/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[11, 119, 32, 48, 47, 46, 45],⟨areaIndex (0,1,9),true,(67027/200000)⟩⟩,
    ⟨.polynomial 38,[19, 108],⟨areaIndex (0,3,8),true,(71169/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[30, 22, 102, 50, 49, 48, 47],⟨areaIndex (2,5,9),true,(114417/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114417/500000)⟩, ⟨areaIndex (0,3,8),true,(71169/200000)⟩, ⟨areaIndex (0,1,9),true,(67027/200000)⟩,
    ⟨areaIndex (0,5,9),true,(6217/15625)⟩, ⟨areaIndex (0,2,9),true,(3933/20000)⟩, ⟨areaIndex (4,1,8),true,(221841/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(288607/1000000)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (6,8,9),true,(4841/50000)⟩,
    ⟨areaIndex (1,8,9),true,(62397/500000)⟩, ⟨areaIndex (5,8,9),true,(10973/100000)⟩, ⟨areaIndex (0,2,8),true,(63729/200000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[33, 106, 32, 51, 50, 49, 48],⟨areaIndex (2,1,9),true,(65449/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[31, 23, 102, 52, 51, 50, 49],⟨areaIndex (2,6,9),true,(47827/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[9, 94, 53, 52, 51, 50],⟨areaIndex (3,5,9),true,(93/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[101, 9, 54, 53, 52, 51],⟨areaIndex (3,1,9),true,(267983/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[24, 92, 55, 54, 53, 52],⟨areaIndex (3,6,9),true,(933/6250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[24, 91, 56, 55, 54, 53],⟨areaIndex (3,7,9),true,(15451/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[62, 88, 57, 56, 55, 54],⟨areaIndex (5,8,9),false,(79131/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[96, 19, 82, 58, 57, 56, 55],⟨areaIndex (6,7,9),true,(933/10000)⟩⟩,
    ⟨.polynomial 0,[12, 118, 108],⟨areaIndex (0,2,8),true,(7653/20000)⟩⟩, ⟨.polynomial 39,[134, 43, 102],⟨areaIndex (0,3,5),true,(314181/1000000)⟩⟩,
    ⟨.polynomial 2,[76, 25, 28],⟨areaIndex (0,4,6),false,(254293/500000)⟩⟩, ⟨.polynomial 2,[77, 132, 29],⟨areaIndex (0,5,6),false,(183719/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(183719/500000)⟩, ⟨areaIndex (0,4,6),false,(254293/500000)⟩, ⟨areaIndex (0,3,5),true,(314181/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(7653/20000)⟩, ⟨areaIndex (6,7,9),true,(933/10000)⟩, ⟨areaIndex (5,8,9),false,(79131/250000)⟩,
    ⟨areaIndex (3,7,9),true,(15451/125000)⟩, ⟨areaIndex (3,6,9),true,(933/6250)⟩, ⟨areaIndex (3,1,9),true,(267983/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(93/500)⟩, ⟨areaIndex (2,6,9),true,(47827/250000)⟩, ⟨areaIndex (2,1,9),true,(65449/200000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 3,[78, 132, 46],⟨areaIndex (4,5,7),false,(66977/125000)⟩⟩, ⟨.polynomial 40,[133, 127, 25],⟨areaIndex (0,4,6),true,(280101/1000000)⟩⟩,
    ⟨.polynomial 41,[128, 125, 6],⟨areaIndex (0,6,9),true,(2793/10000)⟩⟩, ⟨.polynomial 42,[37, 119, 33],⟨areaIndex (2,4,5),true,(234121/500000)⟩⟩,
    ⟨.polynomial 43,[16, 116, 26],⟨areaIndex (2,5,8),true,(107891/250000)⟩⟩, ⟨.polynomial 44,[16, 117, 26],⟨areaIndex (2,1,8),true,(545039/1000000)⟩⟩,
    ⟨.polynomial 45,[16, 118, 26],⟨areaIndex (2,6,8),true,(47641/125000)⟩⟩, ⟨.polynomial 46,[39, 113, 37],⟨areaIndex (3,4,5),true,(235961/500000)⟩⟩,
    ⟨.polynomial 47,[17, 105, 30],⟨areaIndex (3,5,8),true,(38873/100000)⟩⟩, ⟨.polynomial 5,[17, 106, 30],⟨areaIndex (3,1,8),true,(485777/1000000)⟩⟩,
    ⟨.polynomial 48,[17, 107, 30],⟨areaIndex (3,6,8),true,(3391/10000)⟩⟩, ⟨.polynomial 49,[17, 108, 97],⟨areaIndex (3,7,8),true,(38701/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(38701/125000)⟩, ⟨areaIndex (3,6,8),true,(3391/10000)⟩, ⟨areaIndex (3,1,8),true,(485777/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(38873/100000)⟩, ⟨areaIndex (3,4,5),true,(235961/500000)⟩, ⟨areaIndex (2,6,8),true,(47641/125000)⟩,
    ⟨areaIndex (2,1,8),true,(545039/1000000)⟩, ⟨areaIndex (2,5,8),true,(107891/250000)⟩, ⟨areaIndex (2,4,5),true,(234121/500000)⟩,
    ⟨areaIndex (0,6,9),true,(2793/10000)⟩, ⟨areaIndex (0,4,6),true,(280101/1000000)⟩, ⟨areaIndex (4,5,7),false,(66977/125000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 7,[61, 142, 155, 147, 89],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩, ⟨.polynomial 8,[0, 46, 16, 148, 89],⟨areaIndex (0,2,4),true,(89351/250000)⟩⟩,
    ⟨.polynomial 8,[1, 47, 17, 149, 99],⟨areaIndex (0,5,8),true,(216637/500000)⟩⟩, ⟨.polynomial 50,[100, 69, 99, 16, 149],⟨areaIndex (0,2,6),false,(287597/500000)⟩⟩,
    ⟨.polynomial 9,[159, 49, 19, 150, 101],⟨areaIndex (0,1,8),true,(214029/500000)⟩⟩, ⟨.polynomial 51,[3, 143, 159, 149, 18],⟨areaIndex (0,2,7),true,(29093/250000)⟩⟩,
    ⟨.polynomial 52,[20, 51, 31, 153, 94],⟨areaIndex (0,3,4),true,(199247/500000)⟩⟩, ⟨.polynomial 53,[0, 145, 157, 151, 20],⟨areaIndex (0,3,7),true,(61943/500000)⟩⟩,
    ⟨.polynomial 10,[155, 146, 152, 47, 21],⟨areaIndex (0,5,7),true,(9507/62500)⟩⟩, ⟨.polynomial 54,[153, 6, 54, 0, 99],⟨areaIndex (0,7,8),true,(103881/1000000)⟩⟩,
    ⟨.polynomial 11,[166, 140, 165, 61, 107],⟨areaIndex (2,3,1),true,(56167/500000)⟩⟩, ⟨.polynomial 13,[167, 32, 25, 142, 81],⟨areaIndex (2,3,5),true,(127289/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(127289/1000000)⟩, ⟨areaIndex (2,3,1),true,(56167/500000)⟩, ⟨areaIndex (0,7,8),true,(103881/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(9507/62500)⟩, ⟨areaIndex (0,3,7),true,(61943/500000)⟩, ⟨areaIndex (0,3,4),true,(199247/500000)⟩,
    ⟨areaIndex (0,2,7),true,(29093/250000)⟩, ⟨areaIndex (0,1,8),true,(214029/500000)⟩, ⟨areaIndex (0,2,6),false,(287597/500000)⟩,
    ⟨areaIndex (0,5,8),true,(216637/500000)⟩, ⟨areaIndex (0,2,4),true,(89351/250000)⟩, ⟨areaIndex (0,2,5),true,(106969/1000000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 14,[168, 31, 162, 143, 82],⟨areaIndex (2,3,6),true,(1703/15625)⟩⟩, ⟨.polynomial 55,[6, 122, 38, 132, 94],⟨areaIndex (0,3,9),true,(6429/31250)⟩⟩,
    ⟨.polynomial 56,[18, 14, 134, 131, 94],⟨areaIndex (3,4,7),true,(114377/500000)⟩⟩, ⟨.polynomial 17,[19, 124, 134, 18, 96],⟨areaIndex (3,5,9),true,(234723/1000000)⟩⟩,
    ⟨.polynomial 18,[138, 125, 135, 18, 97],⟨areaIndex (3,1,9),true,(321757/1000000)⟩⟩, ⟨.polynomial 19,[61, 126, 136, 18, 98],⟨areaIndex (3,6,9),true,(165671/1000000)⟩⟩,
    ⟨.polynomial 57,[3, 127, 137, 18, 99],⟨areaIndex (3,7,9),true,(73413/500000)⟩⟩, ⟨.polynomial 21,[17, 124, 29, 149, 108],⟨areaIndex (2,4,6),true,(69529/250000)⟩⟩,
    ⟨.polynomial 23,[13, 125, 30, 142, 109],⟨areaIndex (3,4,6),true,(56557/200000)⟩⟩, ⟨.polynomial 58,[14, 50, 167, 141, 103],⟨areaIndex (0,4,8),true,(58427/200000)⟩⟩,
    ⟨.polynomial 25,[169, 127, 32, 130, 111],⟨areaIndex (4,5,6),true,(27671/250000)⟩⟩, ⟨.polynomial 28,[170, 125, 14, 0, 34],⟨areaIndex (0,5,6),true,(151877/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(151877/1000000)⟩, ⟨areaIndex (4,5,6),true,(27671/250000)⟩, ⟨areaIndex (0,4,8),true,(58427/200000)⟩,
    ⟨areaIndex (3,4,6),true,(56557/200000)⟩, ⟨areaIndex (2,4,6),true,(69529/250000)⟩, ⟨areaIndex (3,7,9),true,(73413/500000)⟩,
    ⟨areaIndex (3,6,9),true,(165671/1000000)⟩, ⟨areaIndex (3,1,9),true,(321757/1000000)⟩, ⟨areaIndex (3,5,9),true,(234723/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(114377/500000)⟩, ⟨areaIndex (0,3,9),true,(6429/31250)⟩, ⟨areaIndex (2,3,6),true,(1703/15625)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 29,[179, 146, 170, 13, 110],⟨areaIndex (0,3,1),true,(143889/1000000)⟩⟩, ⟨.polynomial 59,[163, 30, 162, 151, 21],⟨areaIndex (6,7,8),true,(26683/250000)⟩⟩,
    ⟨.polynomial 31,[36, 128, 164, 3, 38],⟨areaIndex (4,6,7),true,(98909/1000000)⟩⟩, ⟨.polynomial 60,[5, 136, 161, 147, 118],⟨areaIndex (4,8,9),true,(96321/1000000)⟩⟩,
    ⟨.polynomial 33,[55, 137, 162, 12, 98],⟨areaIndex (5,8,9),true,(160991/1000000)⟩⟩, ⟨.polynomial 34,[55, 138, 163, 12, 99],⟨areaIndex (1,8,9),true,(16717/100000)⟩⟩,
    ⟨.polynomial 35,[39, 139, 164, 12, 100],⟨areaIndex (6,8,9),true,(113239/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[187, 29, 46, 106, 105, 104, 103],⟨areaIndex (0,2,9),true,(48821/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[46, 179, 29, 107, 106, 105, 104],⟨areaIndex (0,5,9),true,(450247/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[8, 179, 28, 108, 107, 106, 105],⟨areaIndex (0,1,9),true,(371419/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[26, 178, 24, 109, 108, 107, 106],⟨areaIndex (0,7,9),true,(104391/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[23, 43, 42, 110, 109, 108, 107],⟨areaIndex (2,5,9),true,(15163/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(15163/50000)⟩, ⟨areaIndex (0,7,9),true,(104391/1000000)⟩, ⟨areaIndex (0,1,9),true,(371419/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(450247/1000000)⟩, ⟨areaIndex (0,2,9),true,(48821/200000)⟩, ⟨areaIndex (6,8,9),true,(113239/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(16717/100000)⟩, ⟨areaIndex (5,8,9),true,(160991/1000000)⟩, ⟨areaIndex (4,8,9),true,(96321/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(98909/1000000)⟩, ⟨areaIndex (6,7,8),true,(26683/250000)⟩, ⟨areaIndex (0,3,1),true,(143889/1000000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[25, 166, 42, 111, 110, 109, 108],⟨areaIndex (2,1,9),true,(19449/50000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[24, 17, 42, 112, 111, 110, 109],⟨areaIndex (2,6,9),true,(45867/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[17, 39, 113, 112, 111, 110],⟨areaIndex (3,6,9),true,(33921/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[152, 12, 13, 114, 113, 112, 111],⟨areaIndex (6,7,9),true,(24589/250000)⟩⟩,
    ⟨.polynomial 61,[34, 178, 166],⟨areaIndex (0,2,6),true,(75593/250000)⟩⟩, ⟨.polynomial 0,[9, 175, 165],⟨areaIndex (0,2,8),true,(86021/200000)⟩⟩,
    ⟨.polynomial 39,[34, 33, 159],⟨areaIndex (0,3,5),true,(184499/500000)⟩⟩, ⟨.polynomial 62,[35, 181, 156],⟨areaIndex (0,3,6),true,(154943/500000)⟩⟩,
    ⟨.polynomial 1,[30, 178, 153],⟨areaIndex (0,3,8),true,(24483/62500)⟩⟩, ⟨.polynomial 2,[135, 21, 22],⟨areaIndex (0,4,6),false,(123609/250000)⟩⟩,
    ⟨.polynomial 2,[136, 56, 23],⟨areaIndex (0,5,6),false,(91553/250000)⟩⟩, ⟨.polynomial 3,[137, 191, 38],⟨areaIndex (4,5,7),false,(102377/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(102377/200000)⟩, ⟨areaIndex (0,5,6),false,(91553/250000)⟩, ⟨areaIndex (0,4,6),false,(123609/250000)⟩,
    ⟨areaIndex (0,3,8),true,(24483/62500)⟩, ⟨areaIndex (0,3,6),true,(154943/500000)⟩, ⟨areaIndex (0,3,5),true,(184499/500000)⟩,
    ⟨areaIndex (0,2,8),true,(86021/200000)⟩, ⟨areaIndex (0,2,6),true,(75593/250000)⟩, ⟨areaIndex (6,7,9),true,(24589/250000)⟩,
    ⟨areaIndex (3,6,9),true,(33921/200000)⟩, ⟨areaIndex (2,6,9),true,(45867/200000)⟩, ⟨areaIndex (2,1,9),true,(19449/50000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 4,[137, 58, 153],⟨areaIndex (0,1,6),false,(89073/200000)⟩⟩, ⟨.polynomial 40,[193, 187, 22],⟨areaIndex (0,4,6),true,(284909/1000000)⟩⟩,
    ⟨.polynomial 41,[188, 15, 10],⟨areaIndex (0,6,9),true,(295747/1000000)⟩⟩, ⟨.polynomial 43,[15, 175, 22],⟨areaIndex (2,5,8),true,(557251/1000000)⟩⟩,
    ⟨.polynomial 44,[15, 176, 22],⟨areaIndex (2,1,8),true,(12983/20000)⟩⟩, ⟨.polynomial 45,[15, 177, 22],⟨areaIndex (2,6,8),true,(217787/500000)⟩⟩,
    ⟨.polynomial 46,[33, 172, 31],⟨areaIndex (3,4,5),true,(486469/1000000)⟩⟩, ⟨.polynomial 63,[174, 164, 27],⟨areaIndex (3,4,8),true,(282321/1000000)⟩⟩,
    ⟨.polynomial 47,[40, 165, 27],⟨areaIndex (3,5,8),true,(244357/500000)⟩⟩, ⟨.polynomial 5,[40, 166, 27],⟨areaIndex (3,1,8),true,(581927/1000000)⟩⟩,
    ⟨.polynomial 48,[19, 167, 27],⟨areaIndex (3,6,8),true,(93961/250000)⟩⟩, ⟨.polynomial 49,[40, 168, 157],⟨areaIndex (3,7,8),true,(166413/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(166413/500000)⟩, ⟨areaIndex (3,6,8),true,(93961/250000)⟩, ⟨areaIndex (3,1,8),true,(581927/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(244357/500000)⟩, ⟨areaIndex (3,4,8),true,(282321/1000000)⟩, ⟨areaIndex (3,4,5),true,(486469/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(217787/500000)⟩, ⟨areaIndex (2,1,8),true,(12983/20000)⟩, ⟨areaIndex (2,5,8),true,(557251/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(295747/1000000)⟩, ⟨areaIndex (0,4,6),true,(284909/1000000)⟩, ⟨areaIndex (0,1,6),false,(89073/200000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 6,[216, 206, 215, 53, 157],⟨areaIndex (0,3,1),true,(18811/125000)⟩⟩, ⟨.polynomial 7,[59, 203, 216, 208, 150],⟨areaIndex (0,2,5),true,(29867/250000)⟩⟩,
    ⟨.polynomial 8,[0, 40, 20, 209, 150],⟨areaIndex (0,2,4),true,(407339/1000000)⟩⟩, ⟨.polynomial 8,[1, 41, 21, 210, 160],⟨areaIndex (0,5,8),true,(493809/1000000)⟩⟩,
    ⟨.polynomial 50,[161, 15, 160, 18, 210],⟨areaIndex (0,2,6),false,(142551/250000)⟩⟩, ⟨.polynomial 51,[2, 203, 24, 209, 19],⟨areaIndex (0,2,7),true,(133491/1000000)⟩⟩,
    ⟨.polynomial 64,[25, 44, 24, 16, 163],⟨areaIndex (0,6,8),true,(156169/500000)⟩⟩, ⟨.polynomial 52,[24, 45, 22, 214, 155],⟨areaIndex (0,3,4),true,(463863/1000000)⟩⟩,
    ⟨.polynomial 53,[0, 206, 24, 212, 22],⟨areaIndex (0,3,7),true,(2274/15625)⟩⟩, ⟨.polynomial 10,[216, 207, 213, 45, 23],⟨areaIndex (0,5,7),true,(159103/1000000)⟩⟩,
    ⟨.polynomial 54,[214, 6, 48, 0, 160],⟨areaIndex (0,7,8),true,(61033/500000)⟩⟩, ⟨.polynomial 65,[227, 33, 30, 202, 142],⟨areaIndex (2,3,6),true,(61299/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(61299/500000)⟩, ⟨areaIndex (0,7,8),true,(61033/500000)⟩, ⟨areaIndex (0,5,7),true,(159103/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(2274/15625)⟩, ⟨areaIndex (0,3,4),true,(463863/1000000)⟩, ⟨areaIndex (0,6,8),true,(156169/500000)⟩,
    ⟨areaIndex (0,2,7),true,(133491/1000000)⟩, ⟨areaIndex (0,2,6),false,(142551/250000)⟩, ⟨areaIndex (0,5,8),true,(493809/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(407339/1000000)⟩, ⟨areaIndex (0,2,5),true,(29867/250000)⟩, ⟨areaIndex (0,3,1),true,(18811/125000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 13,[228, 56, 29, 203, 142],⟨areaIndex (2,3,5),true,(153639/1000000)⟩⟩, ⟨.polynomial 66,[229, 15, 12, 205, 164],⟨areaIndex (2,3,1),true,(123521/1000000)⟩⟩,
    ⟨.polynomial 55,[6, 183, 29, 193, 155],⟨areaIndex (0,3,9),true,(233343/1000000)⟩⟩, ⟨.polynomial 56,[20, 15, 19, 192, 155],⟨areaIndex (3,4,7),true,(250169/1000000)⟩⟩,
    ⟨.polynomial 17,[21, 185, 195, 19, 157],⟨areaIndex (3,5,9),true,(265959/1000000)⟩⟩, ⟨.polynomial 18,[199, 186, 196, 19, 158],⟨areaIndex (3,1,9),true,(17399/50000)⟩⟩,
    ⟨.polynomial 57,[2, 187, 197, 18, 159],⟨areaIndex (3,7,9),true,(79499/500000)⟩⟩, ⟨.polynomial 21,[16, 184, 29, 209, 168],⟨areaIndex (2,4,6),true,(287867/1000000)⟩⟩,
    ⟨.polynomial 23,[12, 185, 30, 202, 169],⟨areaIndex (3,4,6),true,(294289/1000000)⟩⟩, ⟨.polynomial 58,[13, 110, 227, 25, 163],⟨areaIndex (0,4,8),true,(309543/1000000)⟩⟩,
    ⟨.polynomial 25,[229, 187, 32, 190, 171],⟨areaIndex (4,5,6),true,(11123/100000)⟩⟩, ⟨.polynomial 67,[21, 189, 230, 31, 171],⟨areaIndex (2,4,5),true,(486083/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(486083/1000000)⟩, ⟨areaIndex (4,5,6),true,(11123/100000)⟩, ⟨areaIndex (0,4,8),true,(309543/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(294289/1000000)⟩, ⟨areaIndex (2,4,6),true,(287867/1000000)⟩, ⟨areaIndex (3,7,9),true,(79499/500000)⟩,
    ⟨areaIndex (3,1,9),true,(17399/50000)⟩, ⟨areaIndex (3,5,9),true,(265959/1000000)⟩, ⟨areaIndex (3,4,7),true,(250169/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(233343/1000000)⟩, ⟨areaIndex (2,3,1),true,(123521/1000000)⟩, ⟨areaIndex (2,3,5),true,(153639/1000000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 28,[231, 186, 14, 1, 36],⟨areaIndex (0,5,6),true,(160659/1000000)⟩⟩, ⟨.polynomial 59,[223, 31, 18, 211, 20],⟨areaIndex (6,7,8),true,(1906/15625)⟩⟩,
    ⟨.polynomial 31,[36, 188, 224, 3, 39],⟨areaIndex (4,6,7),true,(100599/1000000)⟩⟩, ⟨.polynomial 60,[5, 196, 221, 31, 178],⟨areaIndex (4,8,9),true,(99817/1000000)⟩⟩,
    ⟨.polynomial 68,[37, 212, 222, 50, 159],⟨areaIndex (6,8,9),true,(121071/1000000)⟩⟩, ⟨.polynomial 33,[56, 198, 223, 12, 159],⟨areaIndex (5,8,9),true,(36453/200000)⟩⟩,
    ⟨.polynomial 34,[56, 199, 224, 12, 160],⟨areaIndex (1,8,9),true,(91539/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[247, 28, 49, 166, 165, 164, 163],⟨areaIndex (0,2,9),true,(135333/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[49, 239, 28, 167, 166, 165, 164],⟨areaIndex (0,5,9),true,(245837/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[24, 237, 22, 168, 167, 166, 165],⟨areaIndex (0,7,9),true,(23051/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[21, 10, 42, 169, 168, 167, 166],⟨areaIndex (2,5,9),true,(354381/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[21, 225, 42, 170, 169, 168, 167],⟨areaIndex (2,1,9),true,(422459/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(422459/1000000)⟩, ⟨areaIndex (2,5,9),true,(354381/1000000)⟩, ⟨areaIndex (0,7,9),true,(23051/200000)⟩,
    ⟨areaIndex (0,5,9),true,(245837/500000)⟩, ⟨areaIndex (0,2,9),true,(135333/500000)⟩, ⟨areaIndex (1,8,9),true,(91539/500000)⟩,
    ⟨areaIndex (5,8,9),true,(36453/200000)⟩, ⟨areaIndex (6,8,9),true,(121071/1000000)⟩, ⟨areaIndex (4,8,9),true,(99817/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(100599/1000000)⟩, ⟨areaIndex (6,7,8),true,(1906/15625)⟩, ⟨areaIndex (0,5,6),true,(160659/1000000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[24, 16, 42, 171, 170, 169, 168],⟨areaIndex (2,6,9),true,(63257/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[16, 38, 172, 171, 170, 169],⟨areaIndex (3,6,9),true,(182763/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[211, 11, 12, 173, 172, 171, 170],⟨areaIndex (6,7,9),true,(102977/1000000)⟩⟩, ⟨.polynomial 61,[33, 237, 225],⟨areaIndex (0,2,6),true,(319491/1000000)⟩⟩,
    ⟨.polynomial 0,[8, 234, 224],⟨areaIndex (0,2,8),true,(228333/500000)⟩⟩, ⟨.polynomial 39,[32, 31, 218],⟨areaIndex (0,3,5),true,(397639/1000000)⟩⟩,
    ⟨.polynomial 62,[33, 240, 215],⟨areaIndex (0,3,6),true,(20721/62500)⟩⟩, ⟨.polynomial 1,[28, 237, 212],⟨areaIndex (0,3,8),true,(419343/1000000)⟩⟩,
    ⟨.polynomial 2,[194, 19, 21],⟨areaIndex (0,4,6),false,(121277/250000)⟩⟩, ⟨.polynomial 2,[195, 55, 22],⟨areaIndex (0,5,6),false,(180429/500000)⟩⟩,
    ⟨.polynomial 3,[196, 250, 36],⟨areaIndex (4,5,7),false,(252447/500000)⟩⟩, ⟨.polynomial 4,[196, 57, 212],⟨areaIndex (0,1,6),false,(440557/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(440557/1000000)⟩, ⟨areaIndex (4,5,7),false,(252447/500000)⟩, ⟨areaIndex (0,5,6),false,(180429/500000)⟩,
    ⟨areaIndex (0,4,6),false,(121277/250000)⟩, ⟨areaIndex (0,3,8),true,(419343/1000000)⟩, ⟨areaIndex (0,3,6),true,(20721/62500)⟩,
    ⟨areaIndex (0,3,5),true,(397639/1000000)⟩, ⟨areaIndex (0,2,8),true,(228333/500000)⟩, ⟨areaIndex (0,2,6),true,(319491/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(102977/1000000)⟩, ⟨areaIndex (3,6,9),true,(182763/1000000)⟩, ⟨areaIndex (2,6,9),true,(63257/250000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 40,[252, 246, 21],⟨areaIndex (0,4,6),true,(286599/1000000)⟩⟩, ⟨.polynomial 41,[247, 15, 10],⟨areaIndex (0,6,9),true,(4863/15625)⟩⟩,
    ⟨.polynomial 43,[15, 234, 20],⟨areaIndex (2,5,8),true,(314823/500000)⟩⟩, ⟨.polynomial 44,[15, 235, 20],⟨areaIndex (2,1,8),true,(698537/1000000)⟩⟩,
    ⟨.polynomial 45,[15, 236, 23],⟨areaIndex (2,6,8),true,(467099/1000000)⟩⟩, ⟨.polynomial 46,[32, 231, 30],⟨areaIndex (3,4,5),true,(498519/1000000)⟩⟩,
    ⟨.polynomial 63,[233, 223, 26],⟨areaIndex (3,4,8),true,(285817/1000000)⟩⟩, ⟨.polynomial 47,[38, 224, 25],⟨areaIndex (3,5,8),true,(67653/125000)⟩⟩,
    ⟨.polynomial 5,[38, 225, 25],⟨areaIndex (3,1,8),true,(312029/500000)⟩⟩, ⟨.polynomial 48,[19, 226, 28],⟨areaIndex (3,6,8),true,(198417/500000)⟩⟩,
    ⟨.polynomial 49,[39, 227, 216],⟨areaIndex (3,7,8),true,(172499/500000)⟩⟩, ⟨.polynomial 69,[36, 32, 221],⟨areaIndex (4,5,7),true,(304829/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(304829/1000000)⟩, ⟨areaIndex (3,7,8),true,(172499/500000)⟩, ⟨areaIndex (3,6,8),true,(198417/500000)⟩,
    ⟨areaIndex (3,1,8),true,(312029/500000)⟩, ⟨areaIndex (3,5,8),true,(67653/125000)⟩, ⟨areaIndex (3,4,8),true,(285817/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(498519/1000000)⟩, ⟨areaIndex (2,6,8),true,(467099/1000000)⟩, ⟨areaIndex (2,1,8),true,(698537/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(314823/500000)⟩, ⟨areaIndex (0,6,9),true,(4863/15625)⟩, ⟨areaIndex (0,4,6),true,(286599/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 70,[225, 33, 221],⟨areaIndex (4,1,7),true,(286599/1000000)⟩⟩, ⟨.polynomial 6,[277, 267, 276, 53, 218],⟨areaIndex (0,3,1),true,(159493/1000000)⟩⟩,
    ⟨.polynomial 7,[59, 264, 277, 269, 211],⟨areaIndex (0,2,5),true,(62571/500000)⟩⟩, ⟨.polynomial 8,[0, 41, 22, 270, 211],⟨areaIndex (0,2,4),true,(108637/250000)⟩⟩,
    ⟨.polynomial 8,[1, 42, 23, 271, 221],⟨areaIndex (0,5,8),true,(263397/500000)⟩⟩, ⟨.polynomial 50,[222, 17, 221, 20, 271],⟨areaIndex (0,2,6),false,(562943/1000000)⟩⟩,
    ⟨.polynomial 9,[281, 44, 25, 272, 223],⟨areaIndex (0,1,8),true,(512057/1000000)⟩⟩, ⟨.polynomial 51,[3, 265, 27, 271, 22],⟨areaIndex (0,2,7),true,(36139/250000)⟩⟩,
    ⟨.polynomial 64,[28, 46, 27, 19, 225],⟨areaIndex (0,6,8),true,(68067/200000)⟩⟩, ⟨.polynomial 52,[27, 47, 25, 276, 217],⟨areaIndex (0,3,4),true,(505959/1000000)⟩⟩,
    ⟨.polynomial 53,[0, 268, 27, 274, 25],⟨areaIndex (0,3,7),true,(40139/250000)⟩⟩, ⟨.polynomial 10,[278, 269, 275, 46, 26],⟨areaIndex (0,5,7),true,(81923/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81923/500000)⟩, ⟨areaIndex (0,3,7),true,(40139/250000)⟩, ⟨areaIndex (0,3,4),true,(505959/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(68067/200000)⟩, ⟨areaIndex (0,2,7),true,(36139/250000)⟩, ⟨areaIndex (0,1,8),true,(512057/1000000)⟩,
    ⟨areaIndex (0,2,6),false,(562943/1000000)⟩, ⟨areaIndex (0,5,8),true,(263397/500000)⟩, ⟨areaIndex (0,2,4),true,(108637/250000)⟩,
    ⟨areaIndex (0,2,5),true,(62571/500000)⟩, ⟨areaIndex (0,3,1),true,(159493/1000000)⟩, ⟨areaIndex (4,1,7),true,(286599/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 54,[276, 7, 50, 0, 222],⟨areaIndex (0,7,8),true,(32929/250000)⟩⟩, ⟨.polynomial 71,[280, 267, 51, 40, 221],⟨areaIndex (0,4,9),true,(264807/1000000)⟩⟩,
    ⟨.polynomial 65,[290, 37, 34, 265, 205],⟨areaIndex (2,3,6),true,(132009/1000000)⟩⟩, ⟨.polynomial 13,[291, 58, 33, 266, 205],⟨areaIndex (2,3,5),true,(168877/1000000)⟩⟩,
    ⟨.polynomial 66,[292, 19, 14, 268, 227],⟨areaIndex (2,3,1),true,(26429/200000)⟩⟩, ⟨.polynomial 55,[7, 246, 33, 256, 218],⟨areaIndex (0,3,9),true,(50471/200000)⟩⟩,
    ⟨.polynomial 17,[24, 247, 257, 22, 219],⟨areaIndex (3,5,9),true,(141783/500000)⟩⟩, ⟨.polynomial 18,[261, 248, 258, 22, 220],⟨areaIndex (3,1,9),true,(35947/100000)⟩⟩,
    ⟨.polynomial 21,[16, 245, 31, 270, 229],⟨areaIndex (2,4,6),true,(292391/1000000)⟩⟩, ⟨.polynomial 72,[11, 21, 285, 27, 231],⟨areaIndex (3,4,7),true,(52997/200000)⟩⟩,
    ⟨.polynomial 23,[12, 247, 33, 264, 231],⟨areaIndex (3,4,6),true,(150253/500000)⟩⟩, ⟨.polynomial 58,[13, 172, 289, 28, 225],⟨areaIndex (0,4,8),true,(32173/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(32173/100000)⟩, ⟨areaIndex (3,4,6),true,(150253/500000)⟩, ⟨areaIndex (3,4,7),true,(52997/200000)⟩,
    ⟨areaIndex (2,4,6),true,(292391/1000000)⟩, ⟨areaIndex (3,1,9),true,(35947/100000)⟩, ⟨areaIndex (3,5,9),true,(141783/500000)⟩,
    ⟨areaIndex (0,3,9),true,(50471/200000)⟩, ⟨areaIndex (2,3,1),true,(26429/200000)⟩, ⟨areaIndex (2,3,5),true,(168877/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(132009/1000000)⟩, ⟨areaIndex (0,4,9),true,(264807/1000000)⟩, ⟨areaIndex (0,7,8),true,(32929/250000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 25,[291, 249, 35, 252, 233],⟨areaIndex (4,5,6),true,(55711/500000)⟩⟩, ⟨.polynomial 67,[22, 251, 292, 34, 233],⟨areaIndex (2,4,5),true,(548113/1000000)⟩⟩,
    ⟨.polynomial 73,[44, 252, 293, 30, 234],⟨areaIndex (3,4,5),true,(504101/1000000)⟩⟩, ⟨.polynomial 28,[294, 249, 15, 2, 40],⟨areaIndex (0,5,6),true,(16399/100000)⟩⟩,
    ⟨.polynomial 59,[286, 35, 19, 274, 22],⟨areaIndex (6,7,8),true,(13339/100000)⟩⟩, ⟨.polynomial 31,[40, 251, 287, 4, 43],⟨areaIndex (4,6,7),true,(102577/1000000)⟩⟩,
    ⟨.polynomial 60,[6, 259, 284, 35, 241],⟨areaIndex (4,8,9),true,(51231/500000)⟩⟩, ⟨.polynomial 74,[24, 260, 285, 34, 242],⟨areaIndex (1,8,9),true,(38321/200000)⟩⟩,
    ⟨.polynomial 75,[60, 271, 18, 283, 222],⟨areaIndex (2,4,9),true,(136271/1000000)⟩⟩, ⟨.polynomial 68,[43, 277, 287, 56, 224],⟨areaIndex (6,8,9),true,(16263/125000)⟩⟩,
    ⟨.polynomial 33,[61, 263, 288, 15, 224],⟨areaIndex (5,8,9),true,(197289/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[311, 31, 54, 230, 229, 228, 227],⟨areaIndex (0,2,9),true,(285331/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(285331/1000000)⟩, ⟨areaIndex (5,8,9),true,(197289/1000000)⟩, ⟨areaIndex (6,8,9),true,(16263/125000)⟩,
    ⟨areaIndex (2,4,9),true,(136271/1000000)⟩, ⟨areaIndex (1,8,9),true,(38321/200000)⟩, ⟨areaIndex (4,8,9),true,(51231/500000)⟩,
    ⟨areaIndex (4,6,7),true,(102577/1000000)⟩, ⟨areaIndex (6,7,8),true,(13339/100000)⟩, ⟨areaIndex (0,5,6),true,(16399/100000)⟩,
    ⟨areaIndex (3,4,5),true,(504101/1000000)⟩, ⟨areaIndex (2,4,5),true,(548113/1000000)⟩, ⟨areaIndex (4,5,6),true,(55711/500000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[54, 303, 31, 231, 230, 229, 228],⟨areaIndex (0,5,9),true,(64211/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[26, 301, 24, 232, 231, 230, 229],⟨areaIndex (0,7,9),true,(121983/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[22, 12, 47, 233, 232, 231, 230],⟨areaIndex (2,5,9),true,(397969/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[22, 289, 47, 234, 233, 232, 231],⟨areaIndex (2,1,9),true,(54981/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[25, 19, 47, 235, 234, 233, 232],⟨areaIndex (2,6,9),true,(267137/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[14, 45, 236, 235, 234, 233],⟨areaIndex (3,5,9),true,(8909/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[19, 44, 237, 236, 235, 234],⟨areaIndex (3,6,9),true,(190183/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[21, 44, 238, 237, 236, 235],⟨areaIndex (3,7,9),true,(166359/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[277, 14, 15, 239, 238, 237, 236],⟨areaIndex (6,7,9),true,(106627/1000000)⟩⟩, ⟨.polynomial 61,[37, 303, 291],⟨areaIndex (0,2,6),true,(82639/250000)⟩⟩,
    ⟨.polynomial 0,[10, 300, 290],⟨areaIndex (0,2,8),true,(471331/1000000)⟩⟩, ⟨.polynomial 39,[36, 35, 284],⟨areaIndex (0,3,5),true,(208701/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(208701/500000)⟩, ⟨areaIndex (0,2,8),true,(471331/1000000)⟩, ⟨areaIndex (0,2,6),true,(82639/250000)⟩,
    ⟨areaIndex (6,7,9),true,(106627/1000000)⟩, ⟨areaIndex (3,7,9),true,(166359/1000000)⟩, ⟨areaIndex (3,6,9),true,(190183/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(8909/31250)⟩, ⟨areaIndex (2,6,9),true,(267137/1000000)⟩, ⟨areaIndex (2,1,9),true,(54981/125000)⟩,
    ⟨areaIndex (2,5,9),true,(397969/1000000)⟩, ⟨areaIndex (0,7,9),true,(121983/1000000)⟩, ⟨areaIndex (0,5,9),true,(64211/125000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 62,[37, 306, 281],⟨areaIndex (0,3,6),true,(86639/250000)⟩⟩, ⟨.polynomial 1,[31, 303, 278],⟨areaIndex (0,3,8),true,(87671/200000)⟩⟩,
    ⟨.polynomial 2,[260, 22, 25],⟨areaIndex (0,4,6),false,(96317/200000)⟩⟩, ⟨.polynomial 2,[261, 62, 26],⟨areaIndex (0,5,6),false,(5609/15625)⟩⟩,
    ⟨.polynomial 3,[262, 316, 40],⟨areaIndex (4,5,7),false,(500151/1000000)⟩⟩, ⟨.polynomial 4,[262, 64, 278],⟨areaIndex (0,1,6),false,(438867/1000000)⟩⟩,
    ⟨.polynomial 40,[318, 312, 24],⟨areaIndex (0,4,6),true,(288577/1000000)⟩⟩, ⟨.polynomial 41,[313, 17, 10],⟨areaIndex (0,6,9),true,(32161/100000)⟩⟩,
    ⟨.polynomial 76,[23, 300, 25],⟨areaIndex (2,4,8),true,(331733/1000000)⟩⟩, ⟨.polynomial 43,[18, 301, 22],⟨areaIndex (2,5,8),true,(344129/500000)⟩⟩,
    ⟨.polynomial 44,[18, 302, 26],⟨areaIndex (2,1,8),true,(724453/1000000)⟩⟩, ⟨.polynomial 45,[18, 303, 25],⟨areaIndex (2,6,8),true,(490241/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(490241/1000000)⟩, ⟨areaIndex (2,1,8),true,(724453/1000000)⟩, ⟨areaIndex (2,5,8),true,(344129/500000)⟩,
    ⟨areaIndex (2,4,8),true,(331733/1000000)⟩, ⟨areaIndex (0,6,9),true,(32161/100000)⟩, ⟨areaIndex (0,4,6),true,(288577/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(438867/1000000)⟩, ⟨areaIndex (4,5,7),false,(500151/1000000)⟩, ⟨areaIndex (0,5,6),false,(5609/15625)⟩,
    ⟨areaIndex (0,4,6),false,(96317/200000)⟩, ⟨areaIndex (0,3,8),true,(87671/200000)⟩, ⟨areaIndex (0,3,6),true,(86639/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 46,[37, 298, 35],⟨areaIndex (3,4,5),true,(15779/31250)⟩⟩, ⟨.polynomial 77,[263, 295, 60],⟨areaIndex (3,4,7),false,(117161/200000)⟩⟩,
    ⟨.polynomial 47,[20, 291, 27],⟨areaIndex (3,5,8),true,(575377/1000000)⟩⟩, ⟨.polynomial 5,[43, 292, 31],⟨areaIndex (3,1,8),true,(25763/40000)⟩⟩,
    ⟨.polynomial 48,[21, 293, 30],⟨areaIndex (3,6,8),true,(413287/1000000)⟩⟩, ⟨.polynomial 49,[21, 294, 283],⟨areaIndex (3,7,8),true,(352359/1000000)⟩⟩,
    ⟨.polynomial 69,[41, 36, 288],⟨areaIndex (4,5,7),true,(306999/1000000)⟩⟩, ⟨.polynomial 70,[292, 37, 288],⟨areaIndex (4,1,7),true,(288577/1000000)⟩⟩,
    ⟨.polynomial 6,[344, 334, 343, 58, 285],⟨areaIndex (0,3,1),true,(165291/1000000)⟩⟩, ⟨.polynomial 7,[65, 331, 344, 336, 278],⟨areaIndex (0,2,5),true,(128233/1000000)⟩⟩,
    ⟨.polynomial 8,[0, 46, 23, 337, 278],⟨areaIndex (0,2,4),true,(450061/1000000)⟩⟩, ⟨.polynomial 50,[288, 17, 287, 20, 337],⟨areaIndex (0,2,6),false,(560323/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,6),false,(560323/1000000)⟩, ⟨areaIndex (0,2,4),true,(450061/1000000)⟩, ⟨areaIndex (0,2,5),true,(128233/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(165291/1000000)⟩, ⟨areaIndex (4,1,7),true,(288577/1000000)⟩, ⟨areaIndex (4,5,7),true,(306999/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(352359/1000000)⟩, ⟨areaIndex (3,6,8),true,(413287/1000000)⟩, ⟨areaIndex (3,1,8),true,(25763/40000)⟩,
    ⟨areaIndex (3,5,8),true,(575377/1000000)⟩, ⟨areaIndex (3,4,7),false,(117161/200000)⟩, ⟨areaIndex (3,4,5),true,(15779/31250)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 9,[347, 48, 25, 338, 289],⟨areaIndex (0,1,8),true,(528811/1000000)⟩⟩, ⟨.polynomial 51,[2, 331, 27, 337, 22],⟨areaIndex (0,2,7),true,(75373/500000)⟩⟩,
    ⟨.polynomial 64,[28, 50, 27, 19, 291],⟨areaIndex (0,6,8),true,(358981/1000000)⟩⟩, ⟨.polynomial 52,[27, 51, 25, 342, 283],⟨areaIndex (0,3,4),true,(535769/1000000)⟩⟩,
    ⟨.polynomial 52,[28, 52, 26, 343, 290],⟨areaIndex (0,5,8),true,(554623/1000000)⟩⟩, ⟨.polynomial 53,[1, 335, 28, 341, 26],⟨areaIndex (0,3,7),true,(170387/1000000)⟩⟩,
    ⟨.polynomial 10,[345, 336, 342, 50, 27],⟨areaIndex (0,5,7),true,(20711/125000)⟩⟩, ⟨.polynomial 54,[343, 2, 55, 0, 289],⟨areaIndex (0,7,8),true,(34639/250000)⟩⟩,
    ⟨.polynomial 71,[347, 334, 56, 43, 288],⟨areaIndex (0,4,9),true,(140391/500000)⟩⟩, ⟨.polynomial 65,[357, 40, 35, 332, 272],⟨areaIndex (2,3,6),true,(137813/1000000)⟩⟩,
    ⟨.polynomial 13,[358, 40, 34, 333, 272],⟨areaIndex (2,3,5),true,(7151/40000)⟩⟩, ⟨.polynomial 66,[359, 19, 14, 335, 294],⟨areaIndex (2,3,1),true,(136499/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(136499/1000000)⟩, ⟨areaIndex (2,3,5),true,(7151/40000)⟩, ⟨areaIndex (2,3,6),true,(137813/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(140391/500000)⟩, ⟨areaIndex (0,7,8),true,(34639/250000)⟩, ⟨areaIndex (0,5,7),true,(20711/125000)⟩,
    ⟨areaIndex (0,3,7),true,(170387/1000000)⟩, ⟨areaIndex (0,5,8),true,(554623/1000000)⟩, ⟨areaIndex (0,3,4),true,(535769/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(358981/1000000)⟩, ⟨areaIndex (0,2,7),true,(75373/500000)⟩, ⟨areaIndex (0,1,8),true,(528811/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 55,[8, 313, 34, 323, 285],⟨areaIndex (0,3,9),true,(26567/100000)⟩⟩, ⟨.polynomial 18,[327, 314, 324, 21, 286],⟨areaIndex (3,1,9),true,(364929/1000000)⟩⟩,
    ⟨.polynomial 78,[324, 20, 323, 21, 286],⟨areaIndex (3,6,7),true,(23667/250000)⟩⟩, ⟨.polynomial 21,[16, 312, 32, 337, 296],⟨areaIndex (2,4,6),true,(295831/1000000)⟩⟩,
    ⟨.polynomial 79,[17, 237, 354, 31, 294],⟨areaIndex (0,4,8),true,(166639/500000)⟩⟩, ⟨.polynomial 72,[13, 22, 353, 28, 299],⟨areaIndex (3,4,7),true,(17457/62500)⟩⟩,
    ⟨.polynomial 23,[14, 315, 35, 332, 299],⟨areaIndex (3,4,6),true,(30557/100000)⟩⟩, ⟨.polynomial 25,[358, 316, 36, 319, 300],⟨areaIndex (4,5,6),true,(111647/1000000)⟩⟩,
    ⟨.polynomial 67,[22, 318, 359, 34, 300],⟨areaIndex (2,4,5),true,(598163/1000000)⟩⟩, ⟨.polynomial 73,[45, 319, 360, 30, 301],⟨areaIndex (3,4,5),true,(267653/500000)⟩⟩,
    ⟨.polynomial 28,[361, 316, 15, 2, 41],⟨areaIndex (0,5,6),true,(16603/100000)⟩⟩, ⟨.polynomial 59,[353, 35, 20, 341, 23],⟨areaIndex (6,7,8),true,(2819/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(2819/20000)⟩, ⟨areaIndex (0,5,6),true,(16603/100000)⟩, ⟨areaIndex (3,4,5),true,(267653/500000)⟩,
    ⟨areaIndex (2,4,5),true,(598163/1000000)⟩, ⟨areaIndex (4,5,6),true,(111647/1000000)⟩, ⟨areaIndex (3,4,6),true,(30557/100000)⟩,
    ⟨areaIndex (3,4,7),true,(17457/62500)⟩, ⟨areaIndex (0,4,8),true,(166639/500000)⟩, ⟨areaIndex (2,4,6),true,(295831/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(23667/250000)⟩, ⟨areaIndex (3,1,9),true,(364929/1000000)⟩, ⟨areaIndex (0,3,9),true,(26567/100000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 31,[41, 318, 354, 4, 44],⟨areaIndex (4,6,7),true,(51843/500000)⟩⟩, ⟨.polynomial 80,[334, 29, 331, 30, 35],⟨areaIndex (5,1,7),true,(94551/1000000)⟩⟩,
    ⟨.polynomial 32,[9, 342, 352, 41, 313],⟨areaIndex (4,8,9),true,(104941/1000000)⟩⟩, ⟨.polynomial 74,[26, 328, 353, 35, 310],⟨areaIndex (1,8,9),true,(98903/500000)⟩⟩,
    ⟨.polynomial 75,[64, 339, 19, 351, 290],⟨areaIndex (2,4,9),true,(36017/250000)⟩⟩, ⟨.polynomial 81,[64, 345, 355, 62, 292],⟨areaIndex (5,8,9),true,(105103/500000)⟩⟩,
    ⟨.polynomial 68,[46, 346, 356, 61, 293],⟨areaIndex (6,8,9),true,(543/4000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[379, 32, 56, 298, 297, 296, 295],⟨areaIndex (0,2,9),true,(293561/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[56, 371, 27, 299, 298, 297, 296],⟨areaIndex (0,5,9),true,(530261/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[27, 369, 25, 300, 299, 298, 297],⟨areaIndex (0,7,9),true,(126529/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[23, 13, 48, 301, 300, 299, 298],⟨areaIndex (2,5,9),true,(432103/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[23, 357, 48, 302, 301, 300, 299],⟨areaIndex (2,1,9),true,(89779/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(89779/200000)⟩, ⟨areaIndex (2,5,9),true,(432103/1000000)⟩, ⟨areaIndex (0,7,9),true,(126529/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(530261/1000000)⟩, ⟨areaIndex (0,2,9),true,(293561/1000000)⟩, ⟨areaIndex (6,8,9),true,(543/4000)⟩,
    ⟨areaIndex (5,8,9),true,(105103/500000)⟩, ⟨areaIndex (2,4,9),true,(36017/250000)⟩, ⟨areaIndex (1,8,9),true,(98903/500000)⟩,
    ⟨areaIndex (4,8,9),true,(104941/1000000)⟩, ⟨areaIndex (5,1,7),true,(94551/1000000)⟩, ⟨areaIndex (4,6,7),true,(51843/500000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[26, 20, 48, 303, 302, 301, 300],⟨areaIndex (2,6,9),true,(11081/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[15, 46, 304, 303, 302, 301],⟨areaIndex (3,5,9),true,(302913/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[19, 45, 305, 304, 303, 302],⟨areaIndex (3,6,9),true,(196051/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[21, 45, 306, 305, 304, 303],⟨areaIndex (3,7,9),true,(172273/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[25, 15, 16, 307, 306, 305, 304],⟨areaIndex (6,7,9),true,(109749/1000000)⟩⟩, ⟨.polynomial 61,[39, 371, 359],⟨areaIndex (0,2,6),true,(168373/500000)⟩⟩,
    ⟨.polynomial 0,[10, 368, 358],⟨areaIndex (0,2,8),true,(479561/1000000)⟩⟩, ⟨.polynomial 39,[37, 36, 352],⟨areaIndex (0,3,5),true,(17163/40000)⟩⟩,
    ⟨.polynomial 39,[329, 38, 353],⟨areaIndex (0,5,7),false,(352613/1000000)⟩⟩, ⟨.polynomial 62,[39, 375, 30],⟨areaIndex (0,3,6),true,(71611/200000)⟩⟩,
    ⟨.polynomial 1,[33, 372, 347],⟨areaIndex (0,3,8),true,(45167/100000)⟩⟩, ⟨.polynomial 2,[329, 24, 27],⟨areaIndex (0,4,6),false,(11983/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(11983/25000)⟩, ⟨areaIndex (0,3,8),true,(45167/100000)⟩, ⟨areaIndex (0,3,6),true,(71611/200000)⟩,
    ⟨areaIndex (0,5,7),false,(352613/1000000)⟩, ⟨areaIndex (0,3,5),true,(17163/40000)⟩, ⟨areaIndex (0,2,8),true,(479561/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(168373/500000)⟩, ⟨areaIndex (6,7,9),true,(109749/1000000)⟩, ⟨areaIndex (3,7,9),true,(172273/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(196051/1000000)⟩, ⟨areaIndex (3,5,9),true,(302913/1000000)⟩, ⟨areaIndex (2,6,9),true,(11081/40000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 3,[330, 384, 41],⟨areaIndex (4,5,7),false,(498309/1000000)⟩⟩, ⟨.polynomial 4,[330, 66, 346],⟨areaIndex (0,1,6),false,(436889/1000000)⟩⟩,
    ⟨.polynomial 40,[386, 380, 25],⟨areaIndex (0,4,6),true,(144843/500000)⟩⟩, ⟨.polynomial 82,[381, 43, 27],⟨areaIndex (0,6,8),true,(186253/500000)⟩⟩,
    ⟨.polynomial 41,[382, 18, 11],⟨areaIndex (0,6,9),true,(164639/500000)⟩⟩, ⟨.polynomial 76,[24, 369, 26],⟨areaIndex (2,4,8),true,(342009/1000000)⟩⟩,
    ⟨.polynomial 43,[19, 370, 24],⟨areaIndex (2,5,8),true,(735309/1000000)⟩⟩, ⟨.polynomial 44,[19, 371, 27],⟨areaIndex (2,1,8),true,(739701/1000000)⟩⟩,
    ⟨.polynomial 45,[19, 372, 25],⟨areaIndex (2,6,8),true,(20231/40000)⟩⟩, ⟨.polynomial 77,[331, 363, 61],⟨areaIndex (3,4,7),false,(583827/1000000)⟩⟩,
    ⟨.polynomial 83,[367, 364, 32],⟨areaIndex (3,5,1),true,(280551/1000000)⟩⟩, ⟨.polynomial 47,[21, 360, 29],⟨areaIndex (3,5,8),true,(606119/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(606119/1000000)⟩, ⟨areaIndex (3,5,1),true,(280551/1000000)⟩, ⟨areaIndex (3,4,7),false,(583827/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(20231/40000)⟩, ⟨areaIndex (2,1,8),true,(739701/1000000)⟩, ⟨areaIndex (2,5,8),true,(735309/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(342009/1000000)⟩, ⟨areaIndex (0,6,9),true,(164639/500000)⟩, ⟨areaIndex (0,6,8),true,(186253/500000)⟩,
    ⟨areaIndex (0,4,6),true,(144843/500000)⟩, ⟨areaIndex (0,1,6),false,(436889/1000000)⟩, ⟨areaIndex (4,5,7),false,(498309/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 5,[46, 361, 32],⟨areaIndex (3,1,8),true,(131147/200000)⟩⟩, ⟨.polynomial 48,[22, 362, 30],⟨areaIndex (3,6,8),true,(424801/1000000)⟩⟩,
    ⟨.polynomial 49,[22, 363, 352],⟨areaIndex (3,7,8),true,(358273/1000000)⟩⟩, ⟨.polynomial 69,[43, 38, 357],⟨areaIndex (4,5,7),true,(308333/1000000)⟩⟩,
    ⟨.polynomial 70,[361, 39, 357],⟨areaIndex (4,1,7),true,(144843/500000)⟩⟩, ⟨.polynomial 7,[66, 399, 412, 404, 346],⟨areaIndex (0,2,5),true,(32499/250000)⟩⟩,
    ⟨.polynomial 8,[0, 49, 23, 405, 346],⟨areaIndex (0,2,4),true,(459567/1000000)⟩⟩, ⟨.polynomial 50,[356, 17, 355, 19, 405],⟨areaIndex (0,2,6),false,(139443/250000)⟩⟩,
    ⟨.polynomial 52,[24, 51, 21, 407, 348],⟨areaIndex (0,3,4),true,(278851/500000)⟩⟩, ⟨.polynomial 52,[25, 52, 22, 408, 355],⟨areaIndex (0,5,8),true,(36083/62500)⟩⟩,
    ⟨.polynomial 53,[1, 400, 24, 406, 22],⟨areaIndex (0,3,7),true,(177679/1000000)⟩⟩, ⟨.polynomial 10,[410, 401, 407, 48, 23],⟨areaIndex (0,5,7),true,(166867/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(166867/1000000)⟩, ⟨areaIndex (0,3,7),true,(177679/1000000)⟩, ⟨areaIndex (0,5,8),true,(36083/62500)⟩,
    ⟨areaIndex (0,3,4),true,(278851/500000)⟩, ⟨areaIndex (0,2,6),false,(139443/250000)⟩, ⟨areaIndex (0,2,4),true,(459567/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(32499/250000)⟩, ⟨areaIndex (4,1,7),true,(144843/500000)⟩, ⟨areaIndex (4,5,7),true,(308333/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(358273/1000000)⟩, ⟨areaIndex (3,6,8),true,(424801/1000000)⟩, ⟨areaIndex (3,1,8),true,(131147/200000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 54,[408, 2, 55, 0, 354],⟨areaIndex (0,7,8),true,(18049/125000)⟩⟩, ⟨.polynomial 71,[412, 399, 56, 40, 353],⟨areaIndex (0,4,9),true,(147389/500000)⟩⟩,
    ⟨.polynomial 65,[422, 37, 32, 397, 337],⟨areaIndex (2,3,6),true,(1769/12500)⟩⟩, ⟨.polynomial 13,[423, 37, 31, 398, 337],⟨areaIndex (2,3,5),true,(186281/1000000)⟩⟩,
    ⟨.polynomial 55,[7, 377, 29, 387, 349],⟨areaIndex (0,3,9),true,(275283/1000000)⟩⟩, ⟨.polynomial 18,[391, 378, 388, 16, 350],⟨areaIndex (3,1,9),true,(368109/1000000)⟩⟩,
    ⟨.polynomial 78,[388, 15, 387, 16, 350],⟨areaIndex (3,6,7),true,(96823/1000000)⟩⟩, ⟨.polynomial 21,[12, 376, 28, 401, 360],⟨areaIndex (2,4,6),true,(74463/250000)⟩⟩,
    ⟨.polynomial 79,[13, 301, 418, 26, 358],⟨areaIndex (0,4,8),true,(342609/1000000)⟩⟩, ⟨.polynomial 72,[12, 17, 417, 59, 363],⟨areaIndex (3,4,7),true,(146461/500000)⟩⟩,
    ⟨.polynomial 23,[13, 379, 31, 396, 363],⟨areaIndex (3,4,6),true,(309003/1000000)⟩⟩, ⟨.polynomial 25,[422, 380, 32, 383, 364],⟨areaIndex (4,5,6),true,(111773/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(111773/1000000)⟩, ⟨areaIndex (3,4,6),true,(309003/1000000)⟩, ⟨areaIndex (3,4,7),true,(146461/500000)⟩,
    ⟨areaIndex (0,4,8),true,(342609/1000000)⟩, ⟨areaIndex (2,4,6),true,(74463/250000)⟩, ⟨areaIndex (3,6,7),true,(96823/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(368109/1000000)⟩, ⟨areaIndex (0,3,9),true,(275283/1000000)⟩, ⟨areaIndex (2,3,5),true,(186281/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(1769/12500)⟩, ⟨areaIndex (0,4,9),true,(147389/500000)⟩, ⟨areaIndex (0,7,8),true,(18049/125000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 67,[18, 382, 423, 29, 363],⟨areaIndex (0,5,8),true,(582833/1000000)⟩⟩, ⟨.polynomial 67,[19, 383, 424, 30, 365],⟨areaIndex (2,4,5),true,(31913/50000)⟩⟩,
    ⟨.polynomial 73,[42, 384, 425, 26, 366],⟨areaIndex (3,4,5),true,(562699/1000000)⟩⟩, ⟨.polynomial 28,[426, 381, 15, 3, 38],⟨areaIndex (0,5,6),true,(166951/1000000)⟩⟩,
    ⟨.polynomial 84,[435, 309, 426, 32, 366],⟨areaIndex (0,1,8),true,(539183/1000000)⟩⟩, ⟨.polynomial 85,[30, 310, 28, 389, 363],⟨areaIndex (5,1,8),true,(31909/250000)⟩⟩,
    ⟨.polynomial 59,[420, 33, 38, 408, 22],⟨areaIndex (6,7,8),true,(3661/25000)⟩⟩, ⟨.polynomial 86,[427, 385, 421, 27, 46],⟨areaIndex (4,6,7),true,(105849/1000000)⟩⟩,
    ⟨.polynomial 80,[401, 27, 398, 28, 34],⟨areaIndex (5,1,7),true,(4763/50000)⟩⟩, ⟨.polynomial 32,[12, 409, 419, 39, 380],⟨areaIndex (4,8,9),true,(21607/200000)⟩⟩,
    ⟨.polynomial 87,[5, 410, 420, 38, 381],⟨areaIndex (1,8,9),true,(201813/1000000)⟩⟩, ⟨.polynomial 75,[63, 406, 21, 418, 357],⟨areaIndex (2,4,9),true,(5989/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5989/40000)⟩, ⟨areaIndex (1,8,9),true,(201813/1000000)⟩, ⟨areaIndex (4,8,9),true,(21607/200000)⟩,
    ⟨areaIndex (5,1,7),true,(4763/50000)⟩, ⟨areaIndex (4,6,7),true,(105849/1000000)⟩, ⟨areaIndex (6,7,8),true,(3661/25000)⟩,
    ⟨areaIndex (5,1,8),true,(31909/250000)⟩, ⟨areaIndex (0,1,8),true,(539183/1000000)⟩, ⟨areaIndex (0,5,6),true,(166951/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(562699/1000000)⟩, ⟨areaIndex (2,4,5),true,(31913/50000)⟩, ⟨areaIndex (0,5,8),true,(582833/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 81,[63, 412, 422, 61, 359],⟨areaIndex (5,8,9),true,(221897/1000000)⟩⟩, ⟨.polynomial 68,[44, 413, 423, 60, 360],⟨areaIndex (6,8,9),true,(69899/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[446, 31, 55, 365, 364, 363, 362],⟨areaIndex (0,2,9),true,(149199/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[55, 438, 14, 366, 365, 364, 363],⟨areaIndex (0,5,9),true,(543261/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[29, 436, 27, 367, 366, 365, 364],⟨areaIndex (0,7,9),true,(13011/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[25, 15, 46, 368, 367, 366, 365],⟨areaIndex (2,5,9),true,(229641/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[27, 22, 45, 369, 368, 367, 366],⟨areaIndex (2,6,9),true,(141749/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[16, 43, 370, 369, 368, 367],⟨areaIndex (3,5,9),true,(19923/62500)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[21, 42, 371, 370, 369, 368],⟨areaIndex (3,6,9),true,(3127/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[23, 42, 372, 371, 370, 369],⟨areaIndex (3,7,9),true,(88799/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[27, 14, 15, 373, 372, 371, 370],⟨areaIndex (6,7,9),true,(7051/62500)⟩⟩, ⟨.polynomial 0,[8, 433, 423],⟨areaIndex (0,2,8),true,(242199/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(242199/500000)⟩, ⟨areaIndex (6,7,9),true,(7051/62500)⟩, ⟨areaIndex (3,7,9),true,(88799/500000)⟩,
    ⟨areaIndex (3,6,9),true,(3127/15625)⟩, ⟨areaIndex (3,5,9),true,(19923/62500)⟩, ⟨areaIndex (2,6,9),true,(141749/500000)⟩,
    ⟨areaIndex (2,5,9),true,(229641/500000)⟩, ⟨areaIndex (0,7,9),true,(13011/100000)⟩, ⟨areaIndex (0,5,9),true,(543261/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(149199/500000)⟩, ⟨areaIndex (6,8,9),true,(69899/500000)⟩, ⟨areaIndex (5,8,9),true,(221897/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 39,[37, 36, 417],⟨areaIndex (0,3,5),true,(218773/500000)⟩⟩, ⟨.polynomial 39,[394, 38, 418],⟨areaIndex (0,5,7),false,(345321/1000000)⟩⟩,
    ⟨.polynomial 62,[39, 440, 31],⟨areaIndex (0,3,6),true,(183751/500000)⟩⟩, ⟨.polynomial 1,[34, 437, 412],⟨areaIndex (0,3,8),true,(461283/1000000)⟩⟩,
    ⟨.polynomial 2,[394, 24, 28],⟨areaIndex (0,4,6),false,(478273/1000000)⟩⟩, ⟨.polynomial 3,[395, 449, 41],⟨areaIndex (4,5,7),false,(49713/100000)⟩⟩,
    ⟨.polynomial 40,[450, 444, 22],⟨areaIndex (0,4,6),true,(291849/1000000)⟩⟩, ⟨.polynomial 41,[445, 14, 8],⟨areaIndex (0,6,9),true,(167963/500000)⟩⟩,
    ⟨.polynomial 76,[20, 432, 22],⟨areaIndex (2,4,8),true,(8769/25000)⟩⟩, ⟨.polynomial 43,[15, 433, 20],⟨areaIndex (2,5,8),true,(774179/1000000)⟩⟩,
    ⟨.polynomial 63,[429, 419, 24],⟨areaIndex (3,4,8),true,(58807/200000)⟩⟩, ⟨.polynomial 83,[428, 425, 26],⟨areaIndex (3,5,1),true,(14063/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,1),true,(14063/50000)⟩, ⟨areaIndex (3,4,8),true,(58807/200000)⟩, ⟨areaIndex (2,5,8),true,(774179/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(8769/25000)⟩, ⟨areaIndex (0,6,9),true,(167963/500000)⟩, ⟨areaIndex (0,4,6),true,(291849/1000000)⟩,
    ⟨areaIndex (4,5,7),false,(49713/100000)⟩, ⟨areaIndex (0,4,6),false,(478273/1000000)⟩, ⟨areaIndex (0,3,8),true,(461283/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(183751/500000)⟩, ⟨areaIndex (0,5,7),false,(345321/1000000)⟩, ⟨areaIndex (0,3,5),true,(218773/500000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 47,[16, 421, 23],⟨areaIndex (3,5,8),true,(126733/200000)⟩⟩, ⟨.polynomial 5,[43, 422, 26],⟨areaIndex (3,1,8),true,(331461/500000)⟩⟩,
    ⟨.polynomial 48,[17, 423, 24],⟨areaIndex (3,6,8),true,(216463/500000)⟩⟩, ⟨.polynomial 49,[17, 424, 413],⟨areaIndex (3,7,8),true,(181799/500000)⟩⟩,
    ⟨.polynomial 69,[40, 32, 418],⟨areaIndex (4,5,7),true,(155311/500000)⟩⟩, ⟨.polynomial 7,[58, 459, 472, 464, 406],⟨areaIndex (0,2,5),true,(32769/250000)⟩⟩,
    ⟨.polynomial 8,[0, 45, 18, 465, 406],⟨areaIndex (0,2,4),true,(232801/500000)⟩⟩, ⟨.polynomial 52,[18, 46, 15, 466, 407],⟨areaIndex (0,3,4),true,(574291/1000000)⟩⟩,
    ⟨.polynomial 53,[0, 458, 17, 464, 15],⟨areaIndex (0,3,7),true,(183131/1000000)⟩⟩, ⟨.polynomial 10,[468, 459, 465, 41, 16],⟨areaIndex (0,5,7),true,(167411/1000000)⟩⟩,
    ⟨.polynomial 71,[469, 456, 49, 30, 410],⟨areaIndex (0,4,9),true,(61253/200000)⟩⟩, ⟨.polynomial 13,[479, 27, 22, 454, 393],⟨areaIndex (2,3,5),true,(24059/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(24059/125000)⟩, ⟨areaIndex (0,4,9),true,(61253/200000)⟩, ⟨areaIndex (0,5,7),true,(167411/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(183131/1000000)⟩, ⟨areaIndex (0,3,4),true,(574291/1000000)⟩, ⟨areaIndex (0,2,4),true,(232801/500000)⟩,
    ⟨areaIndex (0,2,5),true,(32769/250000)⟩, ⟨areaIndex (4,5,7),true,(155311/500000)⟩, ⟨areaIndex (3,7,8),true,(181799/500000)⟩,
    ⟨areaIndex (3,6,8),true,(216463/500000)⟩, ⟨areaIndex (3,1,8),true,(331461/500000)⟩, ⟨areaIndex (3,5,8),true,(126733/200000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 55,[4, 433, 20, 443, 405],⟨areaIndex (0,3,9),true,(282429/1000000)⟩⟩, ⟨.polynomial 56,[46, 9, 14, 442, 405],⟨areaIndex (3,4,7),true,(30837/100000)⟩⟩,
    ⟨.polynomial 57,[0, 435, 445, 10, 407],⟨areaIndex (3,7,9),true,(5727/31250)⟩⟩, ⟨.polynomial 78,[445, 11, 444, 12, 407],⟨areaIndex (3,6,7),true,(49243/500000)⟩⟩,
    ⟨.polynomial 79,[9, 357, 474, 19, 414],⟨areaIndex (0,4,8),true,(350093/1000000)⟩⟩, ⟨.polynomial 23,[9, 434, 22, 451, 418],⟨areaIndex (3,4,6),true,(156361/500000)⟩⟩,
    ⟨.polynomial 25,[477, 435, 23, 438, 419],⟨areaIndex (4,5,6),true,(112019/1000000)⟩⟩, ⟨.polynomial 67,[13, 437, 478, 21, 418],⟨areaIndex (0,5,8),true,(306521/500000)⟩⟩,
    ⟨.polynomial 67,[14, 438, 479, 22, 420],⟨areaIndex (2,4,5),true,(671341/1000000)⟩⟩, ⟨.polynomial 88,[15, 51, 475, 23, 421],⟨areaIndex (2,5,1),true,(13551/125000)⟩⟩,
    ⟨.polynomial 73,[33, 440, 481, 21, 422],⟨areaIndex (3,4,5),true,(587019/1000000)⟩⟩, ⟨.polynomial 28,[482, 437, 13, 4, 29],⟨areaIndex (0,5,6),true,(2618/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(2618/15625)⟩, ⟨areaIndex (3,4,5),true,(587019/1000000)⟩, ⟨areaIndex (2,5,1),true,(13551/125000)⟩,
    ⟨areaIndex (2,4,5),true,(671341/1000000)⟩, ⟨areaIndex (0,5,8),true,(306521/500000)⟩, ⟨areaIndex (4,5,6),true,(112019/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156361/500000)⟩, ⟨areaIndex (0,4,8),true,(350093/1000000)⟩, ⟨areaIndex (3,6,7),true,(49243/500000)⟩,
    ⟨areaIndex (3,7,9),true,(5727/31250)⟩, ⟨areaIndex (3,4,7),true,(30837/100000)⟩, ⟨areaIndex (0,3,9),true,(282429/1000000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 85,[24, 365, 22, 444, 418],⟨areaIndex (5,1,8),true,(32123/250000)⟩⟩, ⟨.polynomial 86,[481, 439, 475, 20, 35],⟨areaIndex (4,6,7),true,(108701/1000000)⟩⟩,
    ⟨.polynomial 32,[9, 462, 472, 29, 433],⟨areaIndex (4,8,9),true,(110597/1000000)⟩⟩, ⟨.polynomial 75,[48, 458, 16, 470, 409],⟨areaIndex (2,4,9),true,(153879/1000000)⟩⟩,
    ⟨.polynomial 81,[48, 464, 474, 46, 411],⟨areaIndex (5,8,9),true,(115581/500000)⟩⟩, ⟨.polynomial 68,[33, 465, 475, 46, 412],⟨areaIndex (6,8,9),true,(17853/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[498, 23, 42, 417, 416, 415, 414],⟨areaIndex (0,2,9),true,(301363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[42, 490, 11, 418, 417, 416, 415],⟨areaIndex (0,5,9),true,(11107/20000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[20, 11, 34, 419, 418, 417, 416],⟨areaIndex (2,5,9),true,(12043/25000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[10, 32, 420, 419, 418, 417],⟨areaIndex (3,5,9),true,(332913/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[16, 31, 421, 420, 419, 418],⟨areaIndex (3,6,9),true,(101679/500000)⟩⟩, ⟨.polynomial 0,[4, 481, 471],⟨areaIndex (0,2,8),true,(487363/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(487363/1000000)⟩, ⟨areaIndex (3,6,9),true,(101679/500000)⟩, ⟨areaIndex (3,5,9),true,(332913/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(12043/25000)⟩, ⟨areaIndex (0,5,9),true,(11107/20000)⟩, ⟨areaIndex (0,2,9),true,(301363/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(17853/125000)⟩, ⟨areaIndex (5,8,9),true,(115581/500000)⟩, ⟨areaIndex (2,4,9),true,(153879/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(110597/1000000)⟩, ⟨areaIndex (4,6,7),true,(108701/1000000)⟩, ⟨areaIndex (5,1,8),true,(32123/250000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 39,[27, 26, 465],⟨areaIndex (0,3,5),true,(221771/500000)⟩⟩, ⟨.polynomial 62,[28, 487, 21],⟨areaIndex (0,3,6),true,(374617/1000000)⟩⟩,
    ⟨.polynomial 1,[25, 484, 459],⟨areaIndex (0,3,8),true,(468429/1000000)⟩⟩, ⟨.polynomial 2,[441, 15, 20],⟨areaIndex (0,4,6),false,(238713/500000)⟩⟩,
    ⟨.polynomial 3,[442, 496, 30],⟨areaIndex (4,5,7),false,(248293/500000)⟩⟩, ⟨.polynomial 40,[497, 491, 15],⟨areaIndex (0,4,6),true,(294701/1000000)⟩⟩,
    ⟨.polynomial 76,[14, 478, 15],⟨areaIndex (2,4,8),true,(89369/250000)⟩⟩, ⟨.polynomial 43,[10, 479, 14],⟨areaIndex (2,5,8),true,(402941/500000)⟩⟩,
    ⟨.polynomial 43,[441, 480, 15],⟨areaIndex (2,5,9),false,(286069/500000)⟩⟩, ⟨.polynomial 47,[11, 466, 16],⟨areaIndex (3,5,8),true,(26283/40000)⟩⟩,
    ⟨.polynomial 48,[11, 467, 16],⟨areaIndex (3,6,8),true,(219591/500000)⟩⟩, ⟨.polynomial 49,[32, 468, 457],⟨areaIndex (3,7,8),true,(23079/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23079/62500)⟩, ⟨areaIndex (3,6,8),true,(219591/500000)⟩, ⟨areaIndex (3,5,8),true,(26283/40000)⟩,
    ⟨areaIndex (2,5,9),false,(286069/500000)⟩, ⟨areaIndex (2,5,8),true,(402941/500000)⟩, ⟨areaIndex (2,4,8),true,(89369/250000)⟩,
    ⟨areaIndex (0,4,6),true,(294701/1000000)⟩, ⟨areaIndex (4,5,7),false,(248293/500000)⟩, ⟨areaIndex (0,4,6),false,(238713/500000)⟩,
    ⟨areaIndex (0,3,8),true,(468429/1000000)⟩, ⟨areaIndex (0,3,6),true,(374617/1000000)⟩, ⟨areaIndex (0,3,5),true,(221771/500000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 7,[41, 502, 515, 507, 449],⟨areaIndex (0,2,5),true,(65881/500000)⟩⟩, ⟨.polynomial 8,[0, 32, 13, 508, 449],⟨areaIndex (0,2,4),true,(58701/125000)⟩⟩,
    ⟨.polynomial 52,[13, 33, 11, 509, 450],⟨areaIndex (0,3,4),true,(146729/250000)⟩⟩, ⟨.polynomial 53,[0, 501, 13, 507, 11],⟨areaIndex (0,3,7),true,(187301/1000000)⟩⟩,
    ⟨.polynomial 10,[511, 502, 508, 28, 12],⟨areaIndex (0,5,7),true,(6713/40000)⟩⟩, ⟨.polynomial 89,[520, 9, 17, 31, 449],⟨areaIndex (0,2,5),true,(3383/25000)⟩⟩,
    ⟨.polynomial 13,[522, 20, 17, 497, 436],⟨areaIndex (2,3,5),true,(98799/500000)⟩⟩, ⟨.polynomial 55,[4, 476, 16, 486, 448],⟨areaIndex (0,3,9),true,(287821/1000000)⟩⟩,
    ⟨.polynomial 17,[33, 477, 487, 10, 449],⟨areaIndex (3,5,9),true,(169649/500000)⟩⟩, ⟨.polynomial 78,[487, 9, 486, 10, 449],⟨areaIndex (3,6,7),true,(2499/25000)⟩⟩,
    ⟨.polynomial 79,[8, 399, 516, 15, 456],⟨areaIndex (0,4,8),true,(355697/1000000)⟩⟩, ⟨.polynomial 25,[518, 476, 17, 479, 460],⟨areaIndex (4,5,6),true,(112343/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(112343/1000000)⟩, ⟨areaIndex (0,4,8),true,(355697/1000000)⟩, ⟨areaIndex (3,6,7),true,(2499/25000)⟩,
    ⟨areaIndex (3,5,9),true,(169649/500000)⟩, ⟨areaIndex (0,3,9),true,(287821/1000000)⟩, ⟨areaIndex (2,3,5),true,(98799/500000)⟩,
    ⟨areaIndex (0,2,5),true,(3383/25000)⟩, ⟨areaIndex (0,5,7),true,(6713/40000)⟩, ⟨areaIndex (0,3,7),true,(187301/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(146729/250000)⟩, ⟨areaIndex (0,2,4),true,(58701/125000)⟩, ⟨areaIndex (0,2,5),true,(65881/500000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 67,[6, 478, 519, 16, 459],⟨areaIndex (0,5,8),true,(63803/100000)⟩⟩, ⟨.polynomial 67,[7, 479, 520, 17, 461],⟨areaIndex (2,4,5),true,(139741/200000)⟩⟩,
    ⟨.polynomial 88,[8, 37, 516, 18, 462],⟨areaIndex (2,5,1),true,(56407/500000)⟩⟩, ⟨.polynomial 73,[26, 481, 522, 17, 463],⟨areaIndex (3,4,5),true,(12151/20000)⟩⟩,
    ⟨.polynomial 28,[523, 478, 11, 4, 23],⟨areaIndex (0,5,6),true,(83969/500000)⟩⟩, ⟨.polynomial 81,[33, 501, 511, 32, 394],⟨areaIndex (0,2,9),true,(76177/250000)⟩⟩,
    ⟨.polynomial 81,[34, 502, 512, 33, 449],⟨areaIndex (5,8,9),true,(239123/1000000)⟩⟩, ⟨.polynomial 90,[510, 0, 503, 10, 22],⟨areaIndex (3,8,9),true,(94021/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[31, 527, 7, 455, 454, 453, 452],⟨areaIndex (0,5,9),true,(56489/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[14, 7, 25, 456, 455, 454, 453],⟨areaIndex (2,5,9),true,(500159/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[6, 24, 457, 456, 455, 454],⟨areaIndex (3,5,9),true,(344897/1000000)⟩⟩, ⟨.polynomial 0,[5, 517, 507],⟨areaIndex (0,2,8),true,(122677/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(122677/250000)⟩, ⟨areaIndex (3,5,9),true,(344897/1000000)⟩, ⟨areaIndex (2,5,9),true,(500159/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(56489/100000)⟩, ⟨areaIndex (3,8,9),true,(94021/1000000)⟩, ⟨areaIndex (5,8,9),true,(239123/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(76177/250000)⟩, ⟨areaIndex (0,5,6),true,(83969/500000)⟩, ⟨areaIndex (3,4,5),true,(12151/20000)⟩,
    ⟨areaIndex (2,5,1),true,(56407/500000)⟩, ⟨areaIndex (2,4,5),true,(139741/200000)⟩, ⟨areaIndex (0,5,8),true,(63803/100000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 39,[20, 19, 501],⟨areaIndex (0,3,5),true,(224063/500000)⟩⟩, ⟨.polynomial 62,[21, 523, 15],⟨areaIndex (0,3,6),true,(380261/1000000)⟩⟩,
    ⟨.polynomial 1,[18, 520, 6],⟨areaIndex (0,3,8),true,(237421/500000)⟩⟩, ⟨.polynomial 1,[478, 521, 7],⟨areaIndex (0,3,9),false,(364419/1000000)⟩⟩,
    ⟨.polynomial 2,[478, 11, 16],⟨areaIndex (0,4,6),false,(119179/250000)⟩⟩, ⟨.polynomial 43,[7, 513, 10],⟨areaIndex (2,5,8),true,(416141/500000)⟩⟩,
    ⟨.polynomial 43,[475, 514, 11],⟨areaIndex (2,5,9),false,(564177/1000000)⟩⟩, ⟨.polynomial 47,[8, 11, 12],⟨areaIndex (3,5,8),true,(678041/1000000)⟩⟩,
    ⟨.polynomial 52,[7, 21, 5, 539, 480],⟨areaIndex (0,3,4),true,(298691/500000)⟩⟩, ⟨.polynomial 53,[0, 531, 7, 537, 4],⟨areaIndex (0,3,7),true,(190723/1000000)⟩⟩,
    ⟨.polynomial 10,[541, 532, 538, 17, 5],⟨areaIndex (0,5,7),true,(3363/20000)⟩⟩, ⟨.polynomial 89,[550, 5, 11, 20, 479],⟨areaIndex (0,2,5),true,(70297/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(70297/500000)⟩, ⟨areaIndex (0,5,7),true,(3363/20000)⟩, ⟨areaIndex (0,3,7),true,(190723/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(298691/500000)⟩, ⟨areaIndex (3,5,8),true,(678041/1000000)⟩, ⟨areaIndex (2,5,9),false,(564177/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(416141/500000)⟩, ⟨areaIndex (0,4,6),false,(119179/250000)⟩, ⟨areaIndex (0,3,9),false,(364419/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(237421/500000)⟩, ⟨areaIndex (0,3,6),true,(380261/1000000)⟩, ⟨areaIndex (0,3,5),true,(224063/500000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 13,[552, 13, 11, 527, 8],⟨areaIndex (2,3,5),true,(10119/50000)⟩⟩, ⟨.polynomial 17,[21, 17, 516, 5, 478],⟨areaIndex (3,5,9),true,(176217/500000)⟩⟩,
    ⟨.polynomial 67,[2, 504, 545, 8, 485],⟨areaIndex (0,5,8),true,(659019/1000000)⟩⟩, ⟨.polynomial 67,[3, 505, 546, 9, 487],⟨areaIndex (2,4,5),true,(72169/100000)⟩⟩,
    ⟨.polynomial 73,[15, 506, 547, 8, 488],⟨areaIndex (3,4,5),true,(625849/1000000)⟩⟩, ⟨.polynomial 81,[20, 525, 535, 19, 472],⟨areaIndex (5,8,9),true,(122787/500000)⟩⟩,
    ⟨.polynomial 90,[533, 0, 526, 4, 11],⟨areaIndex (3,8,9),true,(6161/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[18, 550, 4, 478, 477, 476, 475],⟨areaIndex (0,5,9),true,(286349/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[7, 4, 14, 479, 478, 477, 476],⟨areaIndex (2,5,9),true,(515801/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[4, 13, 480, 479, 478, 477],⟨areaIndex (3,5,9),true,(177803/500000)⟩⟩,
    ⟨.polynomial 39,[12, 11, 523],⟨areaIndex (0,3,5),true,(451873/1000000)⟩⟩, ⟨.polynomial 1,[498, 541, 4],⟨areaIndex (0,3,9),false,(44983/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(44983/125000)⟩, ⟨areaIndex (0,3,5),true,(451873/1000000)⟩, ⟨areaIndex (3,5,9),true,(177803/500000)⟩,
    ⟨areaIndex (2,5,9),true,(515801/1000000)⟩, ⟨areaIndex (0,5,9),true,(286349/500000)⟩, ⟨areaIndex (3,8,9),true,(6161/62500)⟩,
    ⟨areaIndex (5,8,9),true,(122787/500000)⟩, ⟨areaIndex (3,4,5),true,(625849/1000000)⟩, ⟨areaIndex (2,4,5),true,(72169/100000)⟩,
    ⟨areaIndex (0,5,8),true,(659019/1000000)⟩, ⟨areaIndex (3,5,9),true,(176217/500000)⟩, ⟨areaIndex (2,3,5),true,(10119/50000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 43,[493, 532, 6],⟨areaIndex (2,5,9),false,(278863/500000)⟩⟩, ⟨.polynomial 47,[3, 6, 7],⟨areaIndex (3,5,8),true,(174939/250000)⟩⟩,
    ⟨.polynomial 17,[9, 7, 529, 0, 491],⟨areaIndex (3,5,9),true,(185881/500000)⟩⟩, ⟨.polynomial 73,[4, 517, 558, 1, 499],⟨areaIndex (3,4,5),true,(644687/1000000)⟩⟩,
    ⟨.polynomial 91,[4, 3, 8, 543, 1],⟨areaIndex (0,2,9),false,(396611/1000000)⟩⟩, ⟨.polynomial 81,[9, 537, 547, 8, 0],⟨areaIndex (5,8,9),true,(127619/500000)⟩⟩,
    ⟨.polynomial 90,[545, 0, 538, 3, 5],⟨areaIndex (3,8,9),true,(104551/1000000)⟩⟩, ⟨.polynomial 47,[4, 0, 1],⟨areaIndex (3,5,8),true,(731551/1000000)⟩⟩,
    ⟨.polynomial 47,[496, 1, 2],⟨areaIndex (3,5,9),false,(392363/1000000)⟩⟩, ⟨.polynomial 17,[5, 2, 536, 1, 0],⟨areaIndex (3,4,8),true,(172591/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(172591/500000)⟩, ⟨areaIndex (3,5,9),false,(392363/1000000)⟩, ⟨areaIndex (3,5,8),true,(731551/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(104551/1000000)⟩, ⟨areaIndex (5,8,9),true,(127619/500000)⟩, ⟨areaIndex (0,2,9),false,(396611/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(644687/1000000)⟩, ⟨areaIndex (3,5,9),true,(185881/500000)⟩, ⟨areaIndex (3,5,8),true,(174939/250000)⟩,
    ⟨areaIndex (2,5,9),false,(278863/500000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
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
  exact false_of_endpoints (l := 0) (u := 499)
    (index := areaIndex (3,4,8)) (low := (172591/500000)) (high := (341/1000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmmpmmppp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
