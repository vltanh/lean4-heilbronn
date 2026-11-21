module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmppmpmmpppp

/-! Scalar-area row `rmmppmpmmpppp` of the six-contact IIRR proof. -/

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


namespace rmmppmpmmpppp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (5,8,9),false,(30693425739761/88474210000000)⟩, ⟨areaIndex (5,1,8),false,(678253387/1147936225)⟩,
    ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,5,1),false,(77/125)⟩,
    ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,5,1),false,(322861/640375)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩, ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩,
    ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩,
    ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
    ⟨areaIndex (5,7,8),true,(279/1000)⟩, ⟨areaIndex (5,6,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (5,1,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,8),true,(93/1000)⟩, ⟨areaIndex (4,1,7),true,(279/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,1,6),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(347/500)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(347/500)⟩,
    ⟨areaIndex (2,5,1),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,1),true,(93/1000)⟩,
    ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (5,8,9) false ((30693425739761/88474210000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC033 p),
    cap_seed hs (5,1,8) true ((678253387/1147936225)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC038 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (3,4,5) true ((8713481/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC023 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,5,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC020 p),
    cap_seed hs (0,5,1) true ((322861/640375)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC035 p),
    cap_seed hs (0,4,1) true ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC019 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,7,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [6, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,6,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,3,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,4,1) 7)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (3,4,1) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,5,8) 9)

def clause3 : Clause := [(rel3.index facts false).getD []]

def rel4 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,3,5,1,8⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨3,0,2,5,8⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause14 : Clause := [(rel14.index facts false).getD []]

def rel15 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,0,2,1,7⟩)

def clause17 : Clause := [(rel17.index facts false).getD []]

def rel18 : Relation := (.plucker ⟨4,0,3,1,7⟩)

def clause18 : Clause := [(rel18.index facts false).getD []]

def rel19 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨4,2,1,6,7⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨4,3,1,6,7⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨5,0,2,7,8⟩)

def clause25 : Clause := [(rel25.index facts false).getD []]

def rel26 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨5,2,3,7,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨5,3,6,8,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨1,0,3,4,7⟩)

def clause30 : Clause := [(rel30.index facts true).getD []]

def rel31 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.plucker ⟨1,2,3,4,7⟩)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.plucker ⟨7,0,4,5,1⟩)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause35 : Clause := [(rel35.index facts true).getD []]

def rel36 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause36 : Clause := [(rel36.index facts true).getD []]

def rel37 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause37 : Clause := [(rel37.index facts false).getD []]

def rel38 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.plucker ⟨9,3,5,7,8⟩)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.quad (2,8,5,1) [6, 7, 9] true)

def clause40 : Clause := [(rel40.index facts true).getD []]

def rel41 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.quad (3,8,5,1) [6, 7, 9] true)

def clause43 : Clause := [(rel43.index facts true).getD []]

def rel44 : Relation := (.fan (0,2,8) 9)

def clause44 : Clause := [(rel44.index facts true).getD []]

def rel45 : Relation := (.fan (0,4,5) 6)

def clause45 : Clause := [(rel45.index facts true).getD []]

def rel46 : Relation := (.fan (0,5,1) 7)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.fan (0,5,9) 6)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (0,1,6) 7)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (2,4,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (2,5,1) 7)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.fan (2,1,8) 9)

def clause51 : Clause := [(rel51.index facts false).getD []]

def rel52 : Relation := (.fan (2,6,8) 9)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.fan (2,7,8) 9)

def clause53 : Clause := [(rel53.index facts false).getD []]

def rel54 : Relation := (.fan (3,5,1) 7)

def clause54 : Clause := [(rel54.index facts true).getD []]

def rel55 : Relation := (.fan (3,5,9) 6)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (3,1,8) 9)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.fan (3,6,8) 9)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (3,7,8) 9)

def clause58 : Clause := [(rel58.index facts false).getD []]

def rel59 : Relation := (.fan (5,7,8) 6)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨0,4,1,6,8⟩)

def clause60 : Clause := [(rel60.index facts false).getD []]

def rel61 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨3,5,6,7,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause64 : Clause := [(rel64.index facts false).getD []]

def rel65 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨5,0,3,6,9⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨5,0,3,7,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨5,3,4,6,9⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨7,3,4,5,1⟩)

def clause70 : Clause := [(rel70.index facts true).getD []]

def rel71 : Relation := (.fan (3,4,8) 9)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (3,1,6) 7)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (4,5,7) 6)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.fan (5,7,9) 6)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.plucker ⟨0,5,1,7,8⟩)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.plucker ⟨4,3,5,8,9⟩)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.plucker ⟨5,2,3,6,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨5,3,6,7,9⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨8,0,2,7,9⟩)

def clause80 : Clause := [(rel80.index facts true).getD []]

def rel81 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨8,2,3,5,9⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨8,3,4,5,7⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.fan (2,4,1) 7)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.fan (2,5,9) 6)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨2,5,6,7,8⟩)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨5,0,4,8,9⟩)

def clause87 : Clause := [(rel87.index facts true).getD []]

def rel88 : Relation := (.plucker ⟨7,2,4,6,8⟩)

def clause88 : Clause := [(rel88.index facts false).getD []]

def rel89 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.fan (2,5,8) 9)

def clause90 : Clause := [(rel90.index facts false).getD []]

def rel91 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨3,4,5,1,7⟩)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause93 : Clause := [(rel93.index facts true).getD []]

def rel94 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause94 : Clause := [(rel94.index facts true).getD []]

def rel95 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause95 : Clause := [(rel95.index facts true).getD []]

def rel96 : Relation := (.plucker ⟨8,0,2,3,5⟩)

def clause96 : Clause := [(rel96.index facts true).getD []]

def rel97 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨8,0,5,7,9⟩)

def clause98 : Clause := [(rel98.index facts false).getD []]

def rel99 : Relation := (.plucker ⟨3,2,5,1,9⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨5,2,3,4,7⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨5,3,4,7,8⟩)

def clause101 : Clause := [(rel101.index facts true).getD []]

def rel102 : Relation := (.plucker ⟨5,4,6,7,8⟩)

def clause102 : Clause := [(rel102.index facts false).getD []]

def rel103 : Relation := (.plucker ⟨1,0,2,3,5⟩)

def clause103 : Clause := [(rel103.index facts false).getD []]

def rel104 : Relation := (.plucker ⟨1,2,3,5,7⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨7,4,5,6,8⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.plucker ⟨8,3,5,6,7⟩)

def clause107 : Clause := [(rel107.index facts true).getD []]

def rel108 : Relation := (.plucker ⟨3,0,2,5,1⟩)

def clause108 : Clause := [(rel108.index facts false).getD []]

def rel109 : Relation := (.plucker ⟨3,4,5,7,8⟩)

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.plucker ⟨4,0,3,5,7⟩)

def clause110 : Clause := [(rel110.index facts false).getD []]

def rel111 : Relation := (.plucker ⟨5,0,2,3,4⟩)

def clause111 : Clause := [(rel111.index facts false).getD []]

def rel112 : Relation := (.plucker ⟨5,0,2,3,1⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨5,0,2,4,7⟩)

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨5,0,3,4,1⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 false (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 false (by decide) (by decide +kernel),
    equation_clause hs rel6 false (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 true (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 false (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 false (by decide) (by decide +kernel),
    equation_clause hs rel18 false (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 false (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 true (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    equation_clause hs rel32 true (by decide) (by decide +kernel),
    equation_clause hs rel33 true (by decide) (by decide +kernel),
    equation_clause hs rel34 true (by decide) (by decide +kernel),
    equation_clause hs rel35 true (by decide) (by decide +kernel),
    equation_clause hs rel36 true (by decide) (by decide +kernel),
    equation_clause hs rel37 false (by decide) (by decide +kernel),
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,5,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,5,1) [6, 7, 9] true (by decide +kernel),
    equation_clause hs rel44 true (by decide) (by decide +kernel),
    equation_clause hs rel45 true (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 false (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 false (by decide) (by decide +kernel),
    equation_clause hs rel54 true (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 false (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 false (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 false (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 true (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 true (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 true (by decide) (by decide +kernel),
    equation_clause hs rel88 false (by decide) (by decide +kernel),
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 false (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 true (by decide) (by decide +kernel),
    equation_clause hs rel94 true (by decide) (by decide +kernel),
    equation_clause hs rel95 true (by decide) (by decide +kernel),
    equation_clause hs rel96 true (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 false (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 true (by decide) (by decide +kernel),
    equation_clause hs rel102 false (by decide) (by decide +kernel),
    equation_clause hs rel103 false (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 true (by decide) (by decide +kernel),
    equation_clause hs rel108 false (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 false (by decide) (by decide +kernel),
    equation_clause hs rel111 false (by decide) (by decide +kernel),
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[24, 68, 46],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 1,[23, 72, 41],⟨areaIndex (0,4,7),false,(223233/500000)⟩⟩,
    ⟨.polynomial 1,[24, 79, 73],⟨areaIndex (4,1,7),false,(316233/500000)⟩⟩, ⟨.polynomial 2,[16, 51, 43],⟨areaIndex (3,4,7),false,(148351/250000)⟩⟩,
    ⟨.polynomial 3,[14, 50, 35],⟨areaIndex (3,5,9),false,(70769/125000)⟩⟩, ⟨.polynomial 4,[89, 83, 88, 86, 31],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 5,[89, 82, 88, 84, 25],⟨areaIndex (0,2,4),true,(247139/1000000)⟩⟩, ⟨.polynomial 5,[90, 83, 89, 85, 33],⟨areaIndex (0,1,8),true,(299601/1000000)⟩⟩,
    ⟨.polynomial 6,[2, 80, 88, 83, 27],⟨areaIndex (0,3,5),true,(132059/1000000)⟩⟩, ⟨.polynomial 7,[88, 80, 87, 82, 30],⟨areaIndex (0,4,7),true,(179479/1000000)⟩⟩,
    ⟨.polynomial 8,[94, 72, 93, 77, 36],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩, ⟨.polynomial 9,[94, 70, 93, 71, 26],⟨areaIndex (0,2,5),true,(150783/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(150783/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,4,7),true,(179479/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(132059/1000000)⟩, ⟨areaIndex (0,1,8),true,(299601/1000000)⟩, ⟨areaIndex (0,2,4),true,(247139/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(108407/1000000)⟩, ⟨areaIndex (3,5,9),false,(70769/125000)⟩, ⟨areaIndex (3,4,7),false,(148351/250000)⟩,
    ⟨areaIndex (4,1,7),false,(316233/500000)⟩, ⟨areaIndex (0,4,7),false,(223233/500000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 10,[96, 62, 3, 76, 36],⟨areaIndex (2,3,5),true,(69657/500000)⟩⟩, ⟨.polynomial 11,[7, 67, 93, 68, 22],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩,
    ⟨.polynomial 12,[8, 64, 94, 66, 23],⟨areaIndex (0,3,5),true,(191311/1000000)⟩⟩, ⟨.polynomial 13,[9, 62, 95, 64, 24],⟨areaIndex (0,3,6),true,(27017/200000)⟩⟩,
    ⟨.polynomial 14,[71, 66, 28, 27, 25],⟨areaIndex (3,4,5),true,(339417/1000000)⟩⟩, ⟨.polynomial 14,[72, 67, 29, 28, 31],⟨areaIndex (3,1,8),true,(311677/1000000)⟩⟩,
    ⟨.polynomial 15,[1, 64, 71, 68, 30],⟨areaIndex (3,5,9),true,(281841/1000000)⟩⟩, ⟨.polynomial 16,[74, 65, 72, 1, 31],⟨areaIndex (3,1,9),true,(10971/40000)⟩⟩,
    ⟨.polynomial 17,[13, 60, 10, 82, 42],⟨areaIndex (2,4,7),true,(23643/100000)⟩⟩, ⟨.polynomial 18,[7, 61, 11, 76, 43],⟨areaIndex (3,4,7),true,(6189/25000)⟩⟩,
    ⟨.polynomial 19,[8, 61, 100, 76, 35],⟨areaIndex (0,4,8),true,(227517/1000000)⟩⟩, ⟨.polynomial 20,[101, 65, 0, 68, 46],⟨areaIndex (4,1,8),true,(113211/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(113211/1000000)⟩, ⟨areaIndex (0,4,8),true,(227517/1000000)⟩, ⟨areaIndex (3,4,7),true,(6189/25000)⟩,
    ⟨areaIndex (2,4,7),true,(23643/100000)⟩, ⟨areaIndex (3,1,9),true,(10971/40000)⟩, ⟨areaIndex (3,5,9),true,(281841/1000000)⟩,
    ⟨areaIndex (3,1,8),true,(311677/1000000)⟩, ⟨areaIndex (3,4,5),true,(339417/1000000)⟩, ⟨areaIndex (0,3,6),true,(27017/200000)⟩,
    ⟨areaIndex (0,3,5),true,(191311/1000000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩, ⟨areaIndex (2,3,5),true,(69657/500000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 21,[102, 62, 14, 65, 21],⟨areaIndex (0,4,6),true,(128439/1000000)⟩⟩, ⟨.polynomial 22,[87, 63, 4, 66, 22],⟨areaIndex (2,4,6),true,(136813/1000000)⟩⟩,
    ⟨.polynomial 23,[81, 64, 4, 67, 23],⟨areaIndex (3,4,6),true,(2769/20000)⟩⟩, ⟨.polynomial 24,[82, 64, 80, 3, 39],⟨areaIndex (4,1,9),true,(55037/250000)⟩⟩,
    ⟨.polynomial 25,[16, 61, 101, 87, 48],⟨areaIndex (2,5,7),true,(8141/62500)⟩⟩, ⟨.polynomial 26,[14, 65, 104, 79, 40],⟨areaIndex (0,5,8),true,(34321/100000)⟩⟩,
    ⟨.polynomial 27,[17, 63, 1, 80, 46],⟨areaIndex (3,5,7),true,(72111/500000)⟩⟩, ⟨.polynomial 28,[82, 62, 81, 65, 26],⟨areaIndex (5,6,8),true,(64639/500000)⟩⟩,
    ⟨.polynomial 29,[115, 87, 110, 21, 50],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 30,[0, 73, 111, 81, 46],⟨areaIndex (0,1,7),true,(107643/1000000)⟩⟩,
    ⟨.polynomial 31,[1, 6, 112, 14, 47],⟨areaIndex (0,1,9),true,(28669/125000)⟩⟩, ⟨.polynomial 32,[24, 75, 97, 83, 48],⟨areaIndex (2,1,7),true,(12273/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(12273/125000)⟩, ⟨areaIndex (0,1,9),true,(28669/125000)⟩, ⟨areaIndex (0,1,7),true,(107643/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(141137/1000000)⟩, ⟨areaIndex (5,6,8),true,(64639/500000)⟩, ⟨areaIndex (3,5,7),true,(72111/500000)⟩,
    ⟨areaIndex (0,5,8),true,(34321/100000)⟩, ⟨areaIndex (2,5,7),true,(8141/62500)⟩, ⟨areaIndex (4,1,9),true,(55037/250000)⟩,
    ⟨areaIndex (3,4,6),true,(2769/20000)⟩, ⟨areaIndex (2,4,6),true,(136813/1000000)⟩, ⟨areaIndex (0,4,6),true,(128439/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 33,[109, 76, 2, 79, 34],⟨areaIndex (5,1,7),true,(125383/1000000)⟩⟩, ⟨.polynomial 34,[14, 93, 105, 98, 43],⟨areaIndex (0,2,8),true,(30391/100000)⟩⟩,
    ⟨.polynomial 35,[15, 84, 106, 92, 44],⟨areaIndex (0,3,8),true,(30391/100000)⟩⟩, ⟨.polynomial 36,[9, 85, 107, 89, 63],⟨areaIndex (5,8,9),true,(43731/250000)⟩⟩,
    ⟨.polynomial 37,[5, 86, 108, 20, 39],⟨areaIndex (1,8,9),true,(64083/500000)⟩⟩, ⟨.polynomial 38,[104, 78, 97, 94, 49],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩,
    ⟨.polynomial 39,[23, 69, 88, 74, 46],⟨areaIndex (3,7,9),true,(75173/500000)⟩⟩, ⟨.polynomial 40,[48],⟨areaIndex (2,1,8),true,(107783/250000)⟩⟩,
    ⟨.polynomial 41,[56],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 42,[54],⟨areaIndex (4,1,8),true,(221841/1000000)⟩⟩,
    ⟨.polynomial 43,[51],⟨areaIndex (3,1,8),true,(107783/250000)⟩⟩, ⟨.polynomial 43,[56],⟨areaIndex (5,1,8),true,(221841/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(221841/1000000)⟩, ⟨areaIndex (3,1,8),true,(107783/250000)⟩, ⟨areaIndex (4,1,8),true,(221841/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(403/1000)⟩, ⟨areaIndex (2,1,8),true,(107783/250000)⟩, ⟨areaIndex (3,7,9),true,(75173/500000)⟩,
    ⟨areaIndex (2,4,9),true,(279/2500)⟩, ⟨areaIndex (1,8,9),true,(64083/500000)⟩, ⟨areaIndex (5,8,9),true,(43731/250000)⟩,
    ⟨areaIndex (0,3,8),true,(30391/100000)⟩, ⟨areaIndex (0,2,8),true,(30391/100000)⟩, ⟨areaIndex (5,1,7),true,(125383/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[132, 41, 10, 51, 50, 49, 48],⟨areaIndex (0,2,9),true,(96279/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,3, false⟩,[35, 10, 52, 51, 50, 49],⟨areaIndex (0,3,9),true,(159191/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[17, 128, 42, 53, 52, 51, 50],⟨areaIndex (0,1,9),true,(67027/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[35, 26, 120, 54, 53, 52, 51],⟨areaIndex (0,6,9),true,(57071/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[41, 114, 8, 55, 54, 53, 52],⟨areaIndex (2,1,9),true,(35613/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[119, 27, 111, 56, 55, 54, 53],⟨areaIndex (2,6,9),true,(38919/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[119, 33, 111, 57, 56, 55, 54],⟨areaIndex (2,7,9),true,(45711/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[110, 8, 58, 57, 56, 55],⟨areaIndex (3,1,9),true,(153427/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[29, 103, 59, 58, 57, 56],⟨areaIndex (3,6,9),true,(2277/20000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,5, false⟩,[12, 99, 60, 59, 58, 57],⟨areaIndex (4,5,9),true,(16909/125000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,8, false⟩,[68, 100, 61, 60, 59, 58],⟨areaIndex (5,8,9),false,(79131/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[68, 13, 62, 61, 60, 59],⟨areaIndex (1,8,9),false,(303197/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(303197/1000000)⟩, ⟨areaIndex (5,8,9),false,(79131/250000)⟩, ⟨areaIndex (4,5,9),true,(16909/125000)⟩,
    ⟨areaIndex (3,6,9),true,(2277/20000)⟩, ⟨areaIndex (3,1,9),true,(153427/500000)⟩, ⟨areaIndex (2,7,9),true,(45711/250000)⟩,
    ⟨areaIndex (2,6,9),true,(38919/250000)⟩, ⟨areaIndex (2,1,9),true,(35613/100000)⟩, ⟨areaIndex (0,6,9),true,(57071/500000)⟩,
    ⟨areaIndex (0,1,9),true,(67027/200000)⟩, ⟨areaIndex (0,3,9),true,(159191/1000000)⟩, ⟨areaIndex (0,2,9),true,(96279/500000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 44,[11, 128, 116],⟨areaIndex (0,2,8),true,(189279/500000)⟩⟩, ⟨.polynomial 0,[11, 129, 107],⟨areaIndex (0,3,8),true,(345191/1000000)⟩⟩,
    ⟨.polynomial 45,[37, 136, 106],⟨areaIndex (0,4,5),true,(314439/1000000)⟩⟩, ⟨.polynomial 1,[85, 53, 29],⟨areaIndex (4,1,7),false,(33209/62500)⟩⟩,
    ⟨.polynomial 46,[137, 30, 27],⟨areaIndex (0,5,1),true,(163013/500000)⟩⟩, ⟨.polynomial 47,[139, 13, 99],⟨areaIndex (0,5,9),true,(150071/500000)⟩⟩,
    ⟨.polynomial 48,[32, 136, 96],⟨areaIndex (0,1,6),true,(293643/1000000)⟩⟩, ⟨.polynomial 49,[25, 123, 104],⟨areaIndex (2,4,8),true,(186/625)⟩⟩,
    ⟨.polynomial 50,[39, 32, 31],⟨areaIndex (2,5,1),true,(353823/1000000)⟩⟩, ⟨.polynomial 51,[16, 125, 28],⟨areaIndex (2,1,8),true,(36081/62500)⟩⟩,
    ⟨.polynomial 52,[16, 126, 98],⟨areaIndex (2,6,8),true,(85419/250000)⟩⟩, ⟨.polynomial 53,[16, 127, 98],⟨areaIndex (2,7,8),true,(92211/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(92211/250000)⟩, ⟨areaIndex (2,6,8),true,(85419/250000)⟩, ⟨areaIndex (2,1,8),true,(36081/62500)⟩,
    ⟨areaIndex (2,5,1),true,(353823/1000000)⟩, ⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (0,1,6),true,(293643/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(150071/500000)⟩, ⟨areaIndex (0,5,1),true,(163013/500000)⟩, ⟨areaIndex (4,1,7),false,(33209/62500)⟩,
    ⟨areaIndex (0,4,5),true,(314439/1000000)⟩, ⟨areaIndex (0,3,8),true,(345191/1000000)⟩, ⟨areaIndex (0,2,8),true,(189279/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 54,[41, 120, 35],⟨areaIndex (3,5,1),true,(72521/200000)⟩⟩, ⟨.polynomial 3,[83, 119, 33],⟨areaIndex (3,5,9),false,(121057/250000)⟩⟩,
    ⟨.polynomial 55,[125, 17, 108],⟨areaIndex (3,5,9),true,(5997/20000)⟩⟩, ⟨.polynomial 56,[19, 121, 34],⟨areaIndex (3,1,8),true,(26401/50000)⟩⟩,
    ⟨.polynomial 56,[85, 122, 35],⟨areaIndex (3,1,9),false,(578971/1000000)⟩⟩, ⟨.polynomial 57,[20, 123, 105],⟨areaIndex (3,6,8),true,(5997/20000)⟩⟩,
    ⟨.polynomial 58,[35, 124, 105],⟨areaIndex (3,7,8),true,(168173/500000)⟩⟩, ⟨.polynomial 59,[114, 47, 108],⟨areaIndex (5,7,8),true,(157639/500000)⟩⟩,
    ⟨.polynomial 5,[163, 57, 19, 158, 99],⟨areaIndex (0,2,4),true,(173421/500000)⟩⟩, ⟨.polynomial 5,[164, 58, 20, 159, 107],⟨areaIndex (0,1,8),true,(420469/1000000)⟩⟩,
    ⟨.polynomial 7,[19, 48, 160, 155, 103],⟨areaIndex (0,4,7),true,(48787/250000)⟩⟩, ⟨.polynomial 60,[58, 1, 60, 16, 105],⟨areaIndex (0,6,8),true,(147609/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(147609/1000000)⟩, ⟨areaIndex (0,4,7),true,(48787/250000)⟩, ⟨areaIndex (0,1,8),true,(420469/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(173421/500000)⟩, ⟨areaIndex (5,7,8),true,(157639/500000)⟩, ⟨areaIndex (3,7,8),true,(168173/500000)⟩,
    ⟨areaIndex (3,6,8),true,(5997/20000)⟩, ⟨areaIndex (3,1,9),false,(578971/1000000)⟩, ⟨areaIndex (3,1,8),true,(26401/50000)⟩,
    ⟨areaIndex (3,5,9),true,(5997/20000)⟩, ⟨areaIndex (3,5,9),false,(121057/250000)⟩, ⟨areaIndex (3,5,1),true,(72521/200000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 9,[167, 143, 23, 15, 99],⟨areaIndex (0,2,5),true,(42039/200000)⟩⟩, ⟨.polynomial 61,[169, 29, 52, 148, 84],⟨areaIndex (2,3,1),true,(14251/125000)⟩⟩,
    ⟨.polynomial 11,[53, 140, 24, 141, 95],⟨areaIndex (0,3,4),true,(69723/200000)⟩⟩, ⟨.polynomial 12,[54, 137, 25, 14, 96],⟨areaIndex (0,3,5),true,(4357/15625)⟩⟩,
    ⟨.polynomial 13,[55, 10, 26, 137, 97],⟨areaIndex (0,3,6),true,(34651/200000)⟩⟩, ⟨.polynomial 62,[3, 142, 152, 144, 12],⟨areaIndex (2,3,4),true,(12979/100000)⟩⟩,
    ⟨.polynomial 16,[145, 136, 143, 14, 102],⟨areaIndex (3,1,9),true,(166639/500000)⟩⟩, ⟨.polynomial 63,[142, 12, 60, 13, 101],⟨areaIndex (3,6,7),true,(49541/500000)⟩⟩,
    ⟨.polynomial 17,[11, 132, 9, 154, 114],⟨areaIndex (2,4,7),true,(283703/1000000)⟩⟩, ⟨.polynomial 64,[12, 47, 171, 25, 111],⟨areaIndex (0,4,8),true,(143119/500000)⟩⟩,
    ⟨.polynomial 18,[7, 134, 11, 149, 116],⟨areaIndex (3,4,7),true,(284307/1000000)⟩⟩, ⟨.polynomial 21,[173, 133, 12, 136, 31],⟨areaIndex (0,4,6),true,(249/1600)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(249/1600)⟩, ⟨areaIndex (3,4,7),true,(284307/1000000)⟩, ⟨areaIndex (0,4,8),true,(143119/500000)⟩,
    ⟨areaIndex (2,4,7),true,(283703/1000000)⟩, ⟨areaIndex (3,6,7),true,(49541/500000)⟩, ⟨areaIndex (3,1,9),true,(166639/500000)⟩,
    ⟨areaIndex (2,3,4),true,(12979/100000)⟩, ⟨areaIndex (0,3,6),true,(34651/200000)⟩, ⟨areaIndex (0,3,5),true,(4357/15625)⟩,
    ⟨areaIndex (0,3,4),true,(69723/200000)⟩, ⟨areaIndex (2,3,1),true,(14251/125000)⟩, ⟨areaIndex (0,2,5),true,(42039/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 65,[6, 133, 28, 149, 108],⟨areaIndex (2,4,9),true,(1457/12500)⟩⟩, ⟨.polynomial 22,[159, 135, 4, 138, 33],⟨areaIndex (2,4,6),true,(1369/8000)⟩⟩,
    ⟨.polynomial 23,[153, 136, 3, 139, 34],⟨areaIndex (3,4,6),true,(17123/100000)⟩⟩, ⟨.polynomial 25,[14, 19, 172, 158, 119],⟨areaIndex (2,5,7),true,(6393/40000)⟩⟩,
    ⟨.polynomial 26,[12, 52, 35, 150, 111],⟨areaIndex (0,5,8),true,(46773/100000)⟩⟩, ⟨.polynomial 66,[13, 135, 35, 152, 27],⟨areaIndex (0,5,6),true,(111199/1000000)⟩⟩,
    ⟨.polynomial 67,[14, 22, 175, 152, 122],⟨areaIndex (3,5,7),true,(186271/1000000)⟩⟩, ⟨.polynomial 68,[58, 137, 154, 45, 29],⟨areaIndex (4,5,6),true,(103379/1000000)⟩⟩,
    ⟨.polynomial 28,[155, 64, 154, 138, 30],⟨areaIndex (5,6,8),true,(41721/250000)⟩⟩, ⟨.polynomial 29,[188, 160, 183, 19, 123],⟨areaIndex (0,3,1),true,(72531/500000)⟩⟩,
    ⟨.polynomial 69,[189, 60, 184, 36, 124],⟨areaIndex (0,1,8),true,(425377/1000000)⟩⟩, ⟨.polynomial 30,[1, 147, 185, 155, 120],⟨areaIndex (0,1,7),true,(108777/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(108777/1000000)⟩, ⟨areaIndex (0,1,8),true,(425377/1000000)⟩, ⟨areaIndex (0,3,1),true,(72531/500000)⟩,
    ⟨areaIndex (5,6,8),true,(41721/250000)⟩, ⟨areaIndex (4,5,6),true,(103379/1000000)⟩, ⟨areaIndex (3,5,7),true,(186271/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(111199/1000000)⟩, ⟨areaIndex (0,5,8),true,(46773/100000)⟩, ⟨areaIndex (2,5,7),true,(6393/40000)⟩,
    ⟨areaIndex (3,4,6),true,(17123/100000)⟩, ⟨areaIndex (2,4,6),true,(1369/8000)⟩, ⟨areaIndex (2,4,9),true,(1457/12500)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 32,[22, 148, 170, 156, 121],⟨areaIndex (2,1,7),true,(99803/1000000)⟩⟩, ⟨.polynomial 70,[6, 149, 157, 152, 105],⟨areaIndex (5,1,7),true,(16413/125000)⟩⟩,
    ⟨.polynomial 35,[16, 156, 178, 164, 134],⟨areaIndex (4,8,9),true,(95327/1000000)⟩⟩, ⟨.polynomial 36,[10, 157, 179, 161, 135],⟨areaIndex (5,8,9),true,(7837/40000)⟩⟩,
    ⟨.polynomial 37,[61, 158, 180, 21, 52],⟨areaIndex (0,3,9),true,(205023/1000000)⟩⟩, ⟨.polynomial 37,[62, 159, 181, 22, 112],⟨areaIndex (1,8,9),true,(85051/500000)⟩⟩,
    ⟨.polynomial 39,[39, 141, 160, 146, 55],⟨areaIndex (3,7,9),true,(6803/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[199, 34, 54, 118, 117, 116, 115],⟨areaIndex (0,2,9),true,(240109/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[10, 194, 9, 119, 118, 117, 116],⟨areaIndex (0,1,9),true,(371221/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[28, 21, 33, 120, 119, 118, 117],⟨areaIndex (0,6,9),true,(156789/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[32, 180, 48, 121, 120, 119, 118],⟨areaIndex (2,1,9),true,(199269/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[185, 21, 48, 122, 121, 120, 119],⟨areaIndex (2,6,9),true,(182127/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(182127/1000000)⟩, ⟨areaIndex (2,1,9),true,(199269/500000)⟩, ⟨areaIndex (0,6,9),true,(156789/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(371221/1000000)⟩, ⟨areaIndex (0,2,9),true,(240109/1000000)⟩, ⟨areaIndex (3,7,9),true,(6803/40000)⟩,
    ⟨areaIndex (1,8,9),true,(85051/500000)⟩, ⟨areaIndex (0,3,9),true,(205023/1000000)⟩, ⟨areaIndex (5,8,9),true,(7837/40000)⟩,
    ⟨areaIndex (4,8,9),true,(95327/1000000)⟩, ⟨areaIndex (5,1,7),true,(16413/125000)⟩, ⟨areaIndex (2,1,7),true,(99803/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[185, 27, 48, 123, 122, 121, 120],⟨areaIndex (2,7,9),true,(2753/12500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[22, 43, 124, 123, 122, 121],⟨areaIndex (3,6,9),true,(32119/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[30, 160, 151, 125, 124, 123, 122],⟨areaIndex (6,7,9),true,(47329/500000)⟩⟩, ⟨.polynomial 44,[7, 191, 179],⟨areaIndex (0,2,8),true,(426109/1000000)⟩⟩,
    ⟨.polynomial 0,[11, 192, 170],⟨areaIndex (0,3,8),true,(391023/1000000)⟩⟩, ⟨.polynomial 45,[29, 23, 21],⟨areaIndex (0,4,5),true,(370203/1000000)⟩⟩,
    ⟨.polynomial 1,[148, 43, 18],⟨areaIndex (4,1,7),false,(514541/1000000)⟩⟩, ⟨.polynomial 47,[25, 9, 161],⟨areaIndex (0,5,9),true,(90247/250000)⟩⟩,
    ⟨.polynomial 48,[20, 198, 158],⟨areaIndex (0,1,6),true,(294777/1000000)⟩⟩, ⟨.polynomial 49,[32, 185, 18],⟨areaIndex (2,4,8),true,(304887/1000000)⟩⟩,
    ⟨.polynomial 50,[30, 21, 20],⟨areaIndex (2,5,1),true,(97733/250000)⟩⟩, ⟨.polynomial 51,[12, 187, 17],⟨areaIndex (2,1,8),true,(16541/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,1,8),true,(16541/25000)⟩, ⟨areaIndex (2,5,1),true,(97733/250000)⟩, ⟨areaIndex (2,4,8),true,(304887/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(294777/1000000)⟩, ⟨areaIndex (0,5,9),true,(90247/250000)⟩, ⟨areaIndex (4,1,7),false,(514541/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(370203/1000000)⟩, ⟨areaIndex (0,3,8),true,(391023/1000000)⟩, ⟨areaIndex (0,2,8),true,(426109/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(47329/500000)⟩, ⟨areaIndex (3,6,9),true,(32119/250000)⟩, ⟨areaIndex (2,7,9),true,(2753/12500)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 52,[12, 188, 160],⟨areaIndex (2,6,8),true,(368127/1000000)⟩⟩, ⟨.polynomial 53,[12, 189, 160],⟨areaIndex (2,7,8),true,(2539/6250)⟩⟩,
    ⟨.polynomial 71,[187, 180, 23],⟨areaIndex (3,4,8),true,(281327/1000000)⟩⟩, ⟨.polynomial 54,[32, 183, 25],⟨areaIndex (3,5,1),true,(16423/40000)⟩⟩,
    ⟨.polynomial 3,[146, 182, 24],⟨areaIndex (3,5,9),false,(463227/1000000)⟩⟩, ⟨.polynomial 72,[185, 45, 167],⟨areaIndex (3,1,6),true,(142541/500000)⟩⟩,
    ⟨.polynomial 56,[47, 184, 24],⟨areaIndex (3,1,8),true,(29819/50000)⟩⟩, ⟨.polynomial 56,[148, 185, 25],⟨areaIndex (3,1,9),false,(107407/200000)⟩⟩,
    ⟨.polynomial 57,[18, 186, 168],⟨areaIndex (3,6,8),true,(78619/250000)⟩⟩, ⟨.polynomial 58,[26, 187, 168],⟨areaIndex (3,7,8),true,(14243/40000)⟩⟩,
    ⟨.polynomial 73,[38, 180, 177],⟨areaIndex (4,5,7),true,(289379/1000000)⟩⟩, ⟨.polynomial 59,[178, 38, 172],⟨areaIndex (5,7,8),true,(88221/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(88221/250000)⟩, ⟨areaIndex (4,5,7),true,(289379/1000000)⟩, ⟨areaIndex (3,7,8),true,(14243/40000)⟩,
    ⟨areaIndex (3,6,8),true,(78619/250000)⟩, ⟨areaIndex (3,1,9),false,(107407/200000)⟩, ⟨areaIndex (3,1,8),true,(29819/50000)⟩,
    ⟨areaIndex (3,1,6),true,(142541/500000)⟩, ⟨areaIndex (3,5,9),false,(463227/1000000)⟩, ⟨areaIndex (3,5,1),true,(16423/40000)⟩,
    ⟨areaIndex (3,4,8),true,(281327/1000000)⟩, ⟨areaIndex (2,7,8),true,(2539/6250)⟩, ⟨areaIndex (2,6,8),true,(368127/1000000)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 74,[179, 178, 21],⟨areaIndex (5,7,9),true,(140329/500000)⟩⟩, ⟨.polynomial 5,[228, 51, 21, 223, 164],⟨areaIndex (0,2,4),true,(196917/500000)⟩⟩,
    ⟨.polynomial 5,[229, 52, 22, 224, 172],⟨areaIndex (0,1,8),true,(477437/1000000)⟩⟩, ⟨.polynomial 7,[21, 39, 225, 220, 168],⟨areaIndex (0,4,7),true,(207887/1000000)⟩⟩,
    ⟨.polynomial 60,[52, 1, 54, 19, 170],⟨areaIndex (0,6,8),true,(193871/1000000)⟩⟩, ⟨.polynomial 75,[222, 2, 48, 41, 170],⟨areaIndex (0,7,8),true,(188981/1000000)⟩⟩,
    ⟨.polynomial 9,[233, 209, 26, 19, 165],⟨areaIndex (0,2,5),true,(122379/500000)⟩⟩, ⟨.polynomial 10,[235, 201, 63, 215, 175],⟨areaIndex (2,3,5),true,(16407/100000)⟩⟩,
    ⟨.polynomial 76,[236, 13, 46, 216, 176],⟨areaIndex (2,3,1),true,(125043/1000000)⟩⟩, ⟨.polynomial 11,[47, 18, 28, 208, 162],⟨areaIndex (0,3,4),true,(195079/500000)⟩⟩,
    ⟨.polynomial 12,[48, 204, 29, 18, 163],⟨areaIndex (0,3,5),true,(65293/200000)⟩⟩, ⟨.polynomial 13,[49, 14, 30, 17, 164],⟨areaIndex (0,3,6),true,(196331/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(196331/1000000)⟩, ⟨areaIndex (0,3,5),true,(65293/200000)⟩, ⟨areaIndex (0,3,4),true,(195079/500000)⟩,
    ⟨areaIndex (2,3,1),true,(125043/1000000)⟩, ⟨areaIndex (2,3,5),true,(16407/100000)⟩, ⟨areaIndex (0,2,5),true,(122379/500000)⟩,
    ⟨areaIndex (0,7,8),true,(188981/1000000)⟩, ⟨areaIndex (0,6,8),true,(193871/1000000)⟩, ⟨areaIndex (0,4,7),true,(207887/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(477437/1000000)⟩, ⟨areaIndex (0,2,4),true,(196917/500000)⟩, ⟨areaIndex (5,7,9),true,(140329/500000)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 62,[3, 209, 219, 211, 16],⟨areaIndex (2,3,4),true,(35459/250000)⟩⟩, ⟨.polynomial 16,[212, 203, 210, 18, 169],⟨areaIndex (3,1,9),true,(351921/1000000)⟩⟩,
    ⟨.polynomial 63,[209, 16, 55, 17, 168],⟨areaIndex (3,6,7),true,(121907/1000000)⟩⟩, ⟨.polynomial 17,[13, 199, 11, 221, 181],⟨areaIndex (2,4,7),true,(77631/250000)⟩⟩,
    ⟨.polynomial 64,[14, 114, 238, 30, 178],⟨areaIndex (0,4,8),true,(301871/1000000)⟩⟩, ⟨.polynomial 18,[7, 201, 13, 216, 183],⟨areaIndex (3,4,7),true,(30927/100000)⟩⟩,
    ⟨.polynomial 21,[240, 200, 14, 203, 35],⟨areaIndex (0,4,6),true,(16301/100000)⟩⟩, ⟨.polynomial 65,[6, 52, 33, 216, 175],⟨areaIndex (2,4,9),true,(122801/1000000)⟩⟩,
    ⟨.polynomial 22,[226, 202, 4, 205, 37],⟨areaIndex (2,4,6),true,(181561/1000000)⟩⟩, ⟨.polynomial 77,[120, 54, 218, 207, 177],⟨areaIndex (4,5,9),true,(69011/500000)⟩⟩,
    ⟨.polynomial 23,[221, 204, 4, 207, 39],⟨areaIndex (3,4,6),true,(90667/500000)⟩⟩, ⟨.polynomial 25,[16, 23, 240, 226, 187],⟨areaIndex (2,5,7),true,(36877/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(36877/200000)⟩, ⟨areaIndex (3,4,6),true,(90667/500000)⟩, ⟨areaIndex (4,5,9),true,(69011/500000)⟩,
    ⟨areaIndex (2,4,6),true,(181561/1000000)⟩, ⟨areaIndex (2,4,9),true,(122801/1000000)⟩, ⟨areaIndex (0,4,6),true,(16301/100000)⟩,
    ⟨areaIndex (3,4,7),true,(30927/100000)⟩, ⟨areaIndex (0,4,8),true,(301871/1000000)⟩, ⟨areaIndex (2,4,7),true,(77631/250000)⟩,
    ⟨areaIndex (3,6,7),true,(121907/1000000)⟩, ⟨areaIndex (3,1,9),true,(351921/1000000)⟩, ⟨areaIndex (2,3,4),true,(35459/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 66,[13, 202, 40, 219, 31],⟨areaIndex (0,5,6),true,(4313/31250)⟩⟩, ⟨.polynomial 67,[14, 25, 242, 219, 189],⟨areaIndex (3,5,7),true,(219613/1000000)⟩⟩,
    ⟨.polynomial 78,[18, 65, 229, 221, 180],⟨areaIndex (2,5,6),true,(122213/1000000)⟩⟩, ⟨.polynomial 68,[126, 205, 222, 5, 34],⟨areaIndex (4,5,6),true,(54309/500000)⟩⟩,
    ⟨.polynomial 79,[223, 27, 2, 206, 35],⟨areaIndex (5,6,7),true,(100437/1000000)⟩⟩, ⟨.polynomial 28,[224, 61, 223, 207, 36],⟨areaIndex (5,6,8),true,(89333/500000)⟩⟩,
    ⟨.polynomial 29,[257, 229, 252, 21, 192],⟨areaIndex (0,3,1),true,(30559/200000)⟩⟩, ⟨.polynomial 69,[258, 129, 253, 43, 193],⟨areaIndex (0,1,8),true,(484481/1000000)⟩⟩,
    ⟨.polynomial 30,[1, 216, 254, 224, 189],⟨areaIndex (0,1,7),true,(27753/250000)⟩⟩, ⟨.polynomial 32,[24, 217, 239, 225, 190],⟨areaIndex (2,1,7),true,(6437/62500)⟩⟩,
    ⟨.polynomial 70,[8, 218, 226, 35, 174],⟨areaIndex (5,1,7),true,(148607/1000000)⟩⟩, ⟨.polynomial 80,[29, 235, 247, 45, 204],⟨areaIndex (7,8,9),true,(11741/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(11741/125000)⟩, ⟨areaIndex (5,1,7),true,(148607/1000000)⟩, ⟨areaIndex (2,1,7),true,(6437/62500)⟩,
    ⟨areaIndex (0,1,7),true,(27753/250000)⟩, ⟨areaIndex (0,1,8),true,(484481/1000000)⟩, ⟨areaIndex (0,3,1),true,(30559/200000)⟩,
    ⟨areaIndex (5,6,8),true,(89333/500000)⟩, ⟨areaIndex (5,6,7),true,(100437/1000000)⟩, ⟨areaIndex (4,5,6),true,(54309/500000)⟩,
    ⟨areaIndex (2,5,6),true,(122213/1000000)⟩, ⟨areaIndex (3,5,7),true,(219613/1000000)⟩, ⟨areaIndex (0,5,6),true,(4313/31250)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 35,[19, 226, 248, 45, 204],⟨areaIndex (4,8,9),true,(24589/250000)⟩⟩, ⟨.polynomial 81,[56, 133, 5, 231, 190],⟨areaIndex (0,5,8),true,(132157/250000)⟩⟩,
    ⟨.polynomial 36,[0, 228, 250, 232, 206],⟨areaIndex (5,8,9),true,(41239/200000)⟩⟩, ⟨.polynomial 82,[247, 0, 239, 233, 199],⟨areaIndex (3,8,9),true,(23351/250000)⟩⟩,
    ⟨.polynomial 83,[49, 40, 42, 226, 194],⟨areaIndex (4,7,8),true,(11001/62500)⟩⟩, ⟨.polynomial 37,[68, 1, 253, 27, 125],⟨areaIndex (0,3,9),true,(6947/31250)⟩⟩,
    ⟨.polynomial 37,[69, 2, 254, 28, 185],⟨areaIndex (1,8,9),true,(184441/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[271, 41, 63, 190, 189, 188, 187],⟨areaIndex (0,2,9),true,(265893/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[13, 266, 12, 191, 190, 189, 188],⟨areaIndex (0,1,9),true,(48857/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[33, 26, 40, 192, 191, 190, 189],⟨areaIndex (0,6,9),true,(90257/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[37, 252, 58, 193, 192, 191, 190],⟨areaIndex (2,1,9),true,(426557/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[257, 26, 58, 194, 193, 192, 191],⟨areaIndex (2,6,9),true,(192187/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(192187/1000000)⟩, ⟨areaIndex (2,1,9),true,(426557/1000000)⟩, ⟨areaIndex (0,6,9),true,(90257/500000)⟩,
    ⟨areaIndex (0,1,9),true,(48857/125000)⟩, ⟨areaIndex (0,2,9),true,(265893/1000000)⟩, ⟨areaIndex (1,8,9),true,(184441/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(6947/31250)⟩, ⟨areaIndex (4,7,8),true,(11001/62500)⟩, ⟨areaIndex (3,8,9),true,(23351/250000)⟩,
    ⟨areaIndex (5,8,9),true,(41239/200000)⟩, ⟨areaIndex (0,5,8),true,(132157/250000)⟩, ⟨areaIndex (4,8,9),true,(24589/250000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[257, 32, 58, 195, 194, 193, 192],⟨areaIndex (2,7,9),true,(237753/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[26, 52, 196, 195, 194, 193],⟨areaIndex (3,6,9),true,(6761/50000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[32, 52, 197, 196, 195, 194],⟨areaIndex (3,7,9),true,(181457/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[36, 233, 224, 198, 197, 196, 195],⟨areaIndex (6,7,9),true,(100883/1000000)⟩⟩,
    ⟨.polynomial 44,[8, 264, 252],⟨areaIndex (0,2,8),true,(451893/1000000)⟩⟩, ⟨.polynomial 0,[11, 265, 13],⟨areaIndex (0,3,8),true,(102177/250000)⟩⟩,
    ⟨.polynomial 45,[35, 29, 26],⟨areaIndex (0,4,5),true,(102411/250000)⟩⟩, ⟨.polynomial 1,[221, 51, 22],⟨areaIndex (4,1,7),false,(499567/1000000)⟩⟩,
    ⟨.polynomial 47,[31, 10, 234],⟨areaIndex (0,5,9),true,(41153/100000)⟩⟩, ⟨.polynomial 48,[24, 271, 231],⟨areaIndex (0,1,6),true,(74253/250000)⟩⟩,
    ⟨.polynomial 84,[220, 24, 242],⟨areaIndex (2,4,7),false,(152091/250000)⟩⟩, ⟨.polynomial 49,[39, 259, 22],⟨areaIndex (2,4,8),true,(314157/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(314157/1000000)⟩, ⟨areaIndex (2,4,7),false,(152091/250000)⟩, ⟨areaIndex (0,1,6),true,(74253/250000)⟩,
    ⟨areaIndex (0,5,9),true,(41153/100000)⟩, ⟨areaIndex (4,1,7),false,(499567/1000000)⟩, ⟨areaIndex (0,4,5),true,(102411/250000)⟩,
    ⟨areaIndex (0,3,8),true,(102177/250000)⟩, ⟨areaIndex (0,2,8),true,(451893/1000000)⟩, ⟨areaIndex (6,7,9),true,(100883/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(181457/1000000)⟩, ⟨areaIndex (3,6,9),true,(6761/50000)⟩, ⟨areaIndex (2,7,9),true,(237753/1000000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 50,[36, 26, 25],⟨areaIndex (2,5,1),true,(27249/62500)⟩⟩, ⟨.polynomial 85,[34, 13, 239],⟨areaIndex (2,5,9),true,(2037/5000)⟩⟩,
    ⟨.polynomial 51,[15, 262, 19],⟨areaIndex (2,1,8),true,(351999/500000)⟩⟩, ⟨.polynomial 52,[15, 263, 235],⟨areaIndex (2,6,8),true,(378187/1000000)⟩⟩,
    ⟨.polynomial 53,[15, 264, 28],⟨areaIndex (2,7,8),true,(424681/1000000)⟩⟩, ⟨.polynomial 71,[262, 25, 28],⟨areaIndex (3,4,8),true,(7119/25000)⟩⟩,
    ⟨.polynomial 54,[40, 258, 31],⟨areaIndex (3,5,1),true,(23061/50000)⟩⟩, ⟨.polynomial 3,[221, 27, 28],⟨areaIndex (3,5,9),false,(452553/1000000)⟩⟩,
    ⟨.polynomial 72,[260, 53, 242],⟨areaIndex (3,1,6),true,(307907/1000000)⟩⟩, ⟨.polynomial 56,[55, 29, 26],⟨areaIndex (3,1,8),true,(314883/500000)⟩⟩,
    ⟨.polynomial 56,[223, 30, 27],⟨areaIndex (3,1,9),false,(130573/250000)⟩⟩, ⟨.polynomial 57,[21, 31, 243],⟨areaIndex (3,6,8),true,(40203/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(40203/125000)⟩, ⟨areaIndex (3,1,9),false,(130573/250000)⟩, ⟨areaIndex (3,1,8),true,(314883/500000)⟩,
    ⟨areaIndex (3,1,6),true,(307907/1000000)⟩, ⟨areaIndex (3,5,9),false,(452553/1000000)⟩, ⟨areaIndex (3,5,1),true,(23061/50000)⟩,
    ⟨areaIndex (3,4,8),true,(7119/25000)⟩, ⟨areaIndex (2,7,8),true,(424681/1000000)⟩, ⟨areaIndex (2,6,8),true,(378187/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(351999/500000)⟩, ⟨areaIndex (2,5,9),true,(2037/5000)⟩, ⟨areaIndex (2,5,1),true,(27249/62500)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 58,[21, 32, 36],⟨areaIndex (3,7,8),true,(368789/1000000)⟩⟩, ⟨.polynomial 73,[45, 255, 44],⟨areaIndex (4,5,7),true,(60411/200000)⟩⟩,
    ⟨.polynomial 59,[45, 44, 247],⟨areaIndex (5,7,8),true,(372103/1000000)⟩⟩, ⟨.polynomial 74,[46, 253, 23],⟨areaIndex (5,7,9),true,(3679/12500)⟩⟩,
    ⟨.polynomial 5,[303, 59, 23, 298, 239],⟨areaIndex (0,2,4),true,(417473/1000000)⟩⟩, ⟨.polynomial 5,[304, 60, 24, 299, 247],⟨areaIndex (0,1,8),true,(253047/500000)⟩⟩,
    ⟨.polynomial 7,[23, 45, 300, 295, 243],⟨areaIndex (0,4,7),true,(54553/250000)⟩⟩, ⟨.polynomial 60,[60, 1, 62, 21, 245],⟨areaIndex (0,6,8),true,(210341/1000000)⟩⟩,
    ⟨.polynomial 75,[297, 2, 42, 47, 245],⟨areaIndex (0,7,8),true,(839/4000)⟩⟩, ⟨.polynomial 9,[308, 284, 28, 20, 240],⟨areaIndex (0,2,5),true,(4328/15625)⟩⟩,
    ⟨.polynomial 86,[55, 17, 58, 18, 242],⟨areaIndex (2,6,7),true,(67853/500000)⟩⟩, ⟨.polynomial 10,[311, 277, 72, 291, 251],⟨areaIndex (2,3,5),true,(1721/10000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(1721/10000)⟩, ⟨areaIndex (2,6,7),true,(67853/500000)⟩, ⟨areaIndex (0,2,5),true,(4328/15625)⟩,
    ⟨areaIndex (0,7,8),true,(839/4000)⟩, ⟨areaIndex (0,6,8),true,(210341/1000000)⟩, ⟨areaIndex (0,4,7),true,(54553/250000)⟩,
    ⟨areaIndex (0,1,8),true,(253047/500000)⟩, ⟨areaIndex (0,2,4),true,(417473/1000000)⟩, ⟨areaIndex (5,7,9),true,(3679/12500)⟩,
    ⟨areaIndex (5,7,8),true,(372103/1000000)⟩, ⟨areaIndex (4,5,7),true,(60411/200000)⟩, ⟨areaIndex (3,7,8),true,(368789/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 76,[312, 14, 53, 292, 252],⟨areaIndex (2,3,1),true,(65989/500000)⟩⟩, ⟨.polynomial 11,[54, 19, 31, 284, 238],⟨areaIndex (0,3,4),true,(408871/1000000)⟩⟩,
    ⟨.polynomial 12,[55, 280, 32, 19, 239],⟨areaIndex (0,3,5),true,(368117/1000000)⟩⟩, ⟨.polynomial 13,[56, 15, 33, 18, 240],⟨areaIndex (0,3,6),true,(43739/200000)⟩⟩,
    ⟨.polynomial 62,[3, 285, 295, 287, 17],⟨areaIndex (2,3,4),true,(73537/500000)⟩⟩, ⟨.polynomial 16,[288, 49, 286, 19, 245],⟨areaIndex (3,1,9),true,(361849/1000000)⟩⟩,
    ⟨.polynomial 63,[285, 17, 64, 18, 244],⟨areaIndex (3,6,7),true,(69753/500000)⟩⟩, ⟨.polynomial 17,[14, 275, 12, 297, 257],⟨areaIndex (2,4,7),true,(40917/125000)⟩⟩,
    ⟨.polynomial 64,[15, 190, 314, 32, 254],⟨areaIndex (0,4,8),true,(156831/500000)⟩⟩, ⟨.polynomial 18,[7, 277, 14, 292, 259],⟨areaIndex (3,4,7),true,(81101/250000)⟩⟩,
    ⟨.polynomial 21,[316, 276, 15, 279, 38],⟨areaIndex (0,4,6),true,(84909/500000)⟩⟩, ⟨.polynomial 65,[6, 58, 35, 292, 251],⟨areaIndex (2,4,9),true,(1281/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1281/10000)⟩, ⟨areaIndex (0,4,6),true,(84909/500000)⟩, ⟨areaIndex (3,4,7),true,(81101/250000)⟩,
    ⟨areaIndex (0,4,8),true,(156831/500000)⟩, ⟨areaIndex (2,4,7),true,(40917/125000)⟩, ⟨areaIndex (3,6,7),true,(69753/500000)⟩,
    ⟨areaIndex (3,1,9),true,(361849/1000000)⟩, ⟨areaIndex (2,3,4),true,(73537/500000)⟩, ⟨areaIndex (0,3,6),true,(43739/200000)⟩,
    ⟨areaIndex (0,3,5),true,(368117/1000000)⟩, ⟨areaIndex (0,3,4),true,(408871/1000000)⟩, ⟨areaIndex (2,3,1),true,(65989/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 22,[302, 278, 4, 281, 40],⟨areaIndex (2,4,6),true,(190133/1000000)⟩⟩, ⟨.polynomial 23,[296, 279, 3, 282, 41],⟨areaIndex (3,4,6),true,(189587/1000000)⟩⟩,
    ⟨.polynomial 25,[16, 23, 315, 301, 262],⟨areaIndex (2,5,7),true,(204787/1000000)⟩⟩, ⟨.polynomial 66,[12, 277, 42, 294, 31],⟨areaIndex (0,5,6),true,(80109/500000)⟩⟩,
    ⟨.polynomial 67,[13, 25, 317, 294, 264],⟨areaIndex (3,5,7),true,(30777/125000)⟩⟩, ⟨.polynomial 87,[46, 62, 44, 287, 265],⟨areaIndex (4,5,9),true,(74981/500000)⟩⟩,
    ⟨.polynomial 78,[18, 72, 305, 297, 256],⟨areaIndex (2,5,6),true,(12669/100000)⟩⟩, ⟨.polynomial 68,[202, 281, 298, 1, 35],⟨areaIndex (4,5,6),true,(56817/500000)⟩⟩,
    ⟨.polynomial 79,[299, 28, 3, 282, 36],⟨areaIndex (5,6,7),true,(2777/25000)⟩⟩, ⟨.polynomial 28,[300, 66, 299, 283, 37],⟨areaIndex (5,6,8),true,(18499/100000)⟩⟩,
    ⟨.polynomial 29,[333, 305, 328, 21, 268],⟨areaIndex (0,3,1),true,(31531/200000)⟩⟩, ⟨.polynomial 69,[334, 205, 329, 44, 269],⟨areaIndex (0,1,8),true,(128541/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(128541/250000)⟩, ⟨areaIndex (0,3,1),true,(31531/200000)⟩, ⟨areaIndex (5,6,8),true,(18499/100000)⟩,
    ⟨areaIndex (5,6,7),true,(2777/25000)⟩, ⟨areaIndex (4,5,6),true,(56817/500000)⟩, ⟨areaIndex (2,5,6),true,(12669/100000)⟩,
    ⟨areaIndex (4,5,9),true,(74981/500000)⟩, ⟨areaIndex (3,5,7),true,(30777/125000)⟩, ⟨areaIndex (0,5,6),true,(80109/500000)⟩,
    ⟨areaIndex (2,5,7),true,(204787/1000000)⟩, ⟨areaIndex (3,4,6),true,(189587/1000000)⟩, ⟨areaIndex (2,4,6),true,(190133/1000000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 30,[1, 292, 330, 300, 265],⟨areaIndex (0,1,7),true,(3513/31250)⟩⟩, ⟨.polynomial 32,[24, 293, 315, 301, 266],⟨areaIndex (2,1,7),true,(26249/250000)⟩⟩,
    ⟨.polynomial 88,[27, 69, 45, 292, 51],⟨areaIndex (6,7,8),true,(104183/1000000)⟩⟩, ⟨.polynomial 70,[10, 295, 303, 37, 251],⟨areaIndex (5,1,7),true,(163101/1000000)⟩⟩,
    ⟨.polynomial 80,[31, 312, 324, 47, 281],⟨areaIndex (7,8,9),true,(20023/200000)⟩⟩, ⟨.polynomial 35,[20, 73, 325, 47, 281],⟨areaIndex (4,8,9),true,(101153/1000000)⟩⟩,
    ⟨.polynomial 81,[60, 210, 6, 308, 267],⟨areaIndex (0,5,8),true,(559277/1000000)⟩⟩, ⟨.polynomial 81,[279, 268, 61, 211, 309],⟨areaIndex (0,1,8),false,(12703/15625)⟩⟩,
    ⟨.polynomial 36,[1, 76, 328, 310, 284],⟨areaIndex (5,8,9),true,(105887/500000)⟩⟩, ⟨.polynomial 89,[9, 77, 329, 47, 285],⟨areaIndex (1,8,9),true,(193299/1000000)⟩⟩,
    ⟨.polynomial 82,[326, 1, 318, 312, 278],⟨areaIndex (3,8,9),true,(93983/1000000)⟩⟩, ⟨.polynomial 83,[53, 44, 46, 305, 273],⟨areaIndex (4,7,8),true,(7459/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7459/40000)⟩, ⟨areaIndex (3,8,9),true,(93983/1000000)⟩, ⟨areaIndex (1,8,9),true,(193299/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(105887/500000)⟩, ⟨areaIndex (0,1,8),false,(12703/15625)⟩, ⟨areaIndex (0,5,8),true,(559277/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(101153/1000000)⟩, ⟨areaIndex (7,8,9),true,(20023/200000)⟩, ⟨areaIndex (5,1,7),true,(163101/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(104183/1000000)⟩, ⟨areaIndex (2,1,7),true,(26249/250000)⟩, ⟨areaIndex (0,1,7),true,(3513/31250)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 37,[75, 1, 332, 30, 204],⟨areaIndex (0,3,9),true,(46429/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[349, 44, 68, 268, 267, 266, 265],⟨areaIndex (0,2,9),true,(69843/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[15, 344, 14, 269, 268, 267, 266],⟨areaIndex (0,1,9),true,(10029/25000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,6, true⟩,[35, 28, 43, 270, 269, 268, 267],⟨areaIndex (0,6,9),true,(194199/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[39, 330, 61, 271, 270, 269, 268],⟨areaIndex (2,1,9),true,(220631/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[335, 28, 61, 272, 271, 270, 269],⟨areaIndex (2,6,9),true,(197269/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[335, 34, 61, 273, 272, 271, 270],⟨areaIndex (2,7,9),true,(30921/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[29, 55, 274, 273, 272, 271],⟨areaIndex (3,6,9),true,(139421/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[34, 55, 275, 274, 273, 272],⟨areaIndex (3,7,9),true,(47263/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[38, 311, 18, 276, 275, 274, 273],⟨areaIndex (6,7,9),true,(108733/1000000)⟩⟩,
    ⟨.polynomial 44,[8, 342, 330],⟨areaIndex (0,2,8),true,(116343/250000)⟩⟩, ⟨.polynomial 0,[10, 343, 12],⟨areaIndex (0,3,8),true,(52391/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(52391/125000)⟩, ⟨areaIndex (0,2,8),true,(116343/250000)⟩, ⟨areaIndex (6,7,9),true,(108733/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(47263/250000)⟩, ⟨areaIndex (3,6,9),true,(139421/1000000)⟩, ⟨areaIndex (2,7,9),true,(30921/125000)⟩,
    ⟨areaIndex (2,6,9),true,(197269/1000000)⟩, ⟨areaIndex (2,1,9),true,(220631/500000)⟩, ⟨areaIndex (0,6,9),true,(194199/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(10029/25000)⟩, ⟨areaIndex (0,2,9),true,(69843/250000)⟩, ⟨areaIndex (0,3,9),true,(46429/200000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 45,[37, 32, 28],⟨areaIndex (0,4,5),true,(44367/100000)⟩⟩, ⟨.polynomial 1,[299, 54, 24],⟨areaIndex (4,1,7),false,(243919/500000)⟩⟩,
    ⟨.polynomial 47,[34, 10, 312],⟨areaIndex (0,5,9),true,(447417/1000000)⟩⟩, ⟨.polynomial 84,[43, 25, 319],⟨areaIndex (2,4,1),true,(177833/250000)⟩⟩,
    ⟨.polynomial 84,[298, 26, 320],⟨areaIndex (2,4,7),false,(15159/25000)⟩⟩, ⟨.polynomial 49,[41, 337, 23],⟨areaIndex (2,4,8),true,(322253/1000000)⟩⟩,
    ⟨.polynomial 50,[39, 28, 26],⟨areaIndex (2,5,1),true,(118221/250000)⟩⟩, ⟨.polynomial 90,[77, 339, 22],⟨areaIndex (2,5,8),true,(356087/500000)⟩⟩,
    ⟨.polynomial 85,[37, 14, 318],⟨areaIndex (2,5,9),true,(416959/1000000)⟩⟩, ⟨.polynomial 51,[16, 341, 23],⟨areaIndex (2,1,8),true,(727561/1000000)⟩⟩,
    ⟨.polynomial 52,[16, 342, 314],⟨areaIndex (2,6,8),true,(383269/1000000)⟩⟩, ⟨.polynomial 53,[16, 343, 30],⟨areaIndex (2,7,8),true,(440483/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(440483/1000000)⟩, ⟨areaIndex (2,6,8),true,(383269/1000000)⟩, ⟨areaIndex (2,1,8),true,(727561/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(416959/1000000)⟩, ⟨areaIndex (2,5,8),true,(356087/500000)⟩, ⟨areaIndex (2,5,1),true,(118221/250000)⟩,
    ⟨areaIndex (2,4,8),true,(322253/1000000)⟩, ⟨areaIndex (2,4,7),false,(15159/25000)⟩, ⟨areaIndex (2,4,1),true,(177833/250000)⟩,
    ⟨areaIndex (0,5,9),true,(447417/1000000)⟩, ⟨areaIndex (4,1,7),false,(243919/500000)⟩, ⟨areaIndex (0,4,5),true,(44367/100000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 2,[50, 336, 328],⟨areaIndex (3,4,1),true,(174101/250000)⟩⟩, ⟨.polynomial 71,[342, 26, 31],⟨areaIndex (3,4,8),true,(36017/125000)⟩⟩,
    ⟨.polynomial 54,[45, 338, 34],⟨areaIndex (3,5,1),true,(502317/1000000)⟩⟩, ⟨.polynomial 54,[302, 339, 35],⟨areaIndex (3,5,7),false,(359899/1000000)⟩⟩,
    ⟨.polynomial 54,[303, 47, 340],⟨areaIndex (5,1,7),false,(17299/62500)⟩⟩, ⟨.polynomial 3,[303, 30, 32],⟨areaIndex (3,5,9),false,(89279/200000)⟩⟩,
    ⟨.polynomial 56,[60, 31, 32],⟨areaIndex (3,1,8),true,(649131/1000000)⟩⟩, ⟨.polynomial 57,[23, 32, 323],⟨areaIndex (3,6,8),true,(81601/250000)⟩⟩,
    ⟨.polynomial 58,[23, 33, 39],⟨areaIndex (3,7,8),true,(7663/20000)⟩⟩, ⟨.polynomial 73,[49, 335, 48],⟨areaIndex (4,5,7),true,(158857/500000)⟩⟩,
    ⟨.polynomial 59,[49, 48, 43],⟨areaIndex (5,7,8),true,(400253/1000000)⟩⟩, ⟨.polynomial 74,[50, 333, 25],⟨areaIndex (5,7,9),true,(312813/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(312813/1000000)⟩, ⟨areaIndex (5,7,8),true,(400253/1000000)⟩, ⟨areaIndex (4,5,7),true,(158857/500000)⟩,
    ⟨areaIndex (3,7,8),true,(7663/20000)⟩, ⟨areaIndex (3,6,8),true,(81601/250000)⟩, ⟨areaIndex (3,1,8),true,(649131/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(89279/200000)⟩, ⟨areaIndex (5,1,7),false,(17299/62500)⟩, ⟨areaIndex (3,5,7),false,(359899/1000000)⟩,
    ⟨areaIndex (3,5,1),true,(502317/1000000)⟩, ⟨areaIndex (3,4,8),true,(36017/125000)⟩, ⟨areaIndex (3,4,1),true,(174101/250000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 5,[383, 63, 25, 378, 40],⟨areaIndex (0,2,4),true,(433139/1000000)⟩⟩, ⟨.polynomial 7,[24, 48, 379, 374, 322],⟨areaIndex (0,4,7),true,(11347/50000)⟩⟩,
    ⟨.polynomial 9,[385, 18, 27, 19, 317],⟨areaIndex (0,2,5),true,(303191/1000000)⟩⟩, ⟨.polynomial 86,[56, 15, 60, 16, 319],⟨areaIndex (2,6,7),true,(14983/100000)⟩⟩,
    ⟨.polynomial 76,[388, 9, 53, 368, 328],⟨areaIndex (2,3,1),true,(2126/15625)⟩⟩, ⟨.polynomial 12,[54, 355, 29, 14, 314],⟨areaIndex (0,3,5),true,(199933/500000)⟩⟩,
    ⟨.polynomial 91,[55, 9, 30, 354, 315],⟨areaIndex (0,3,7),true,(124209/1000000)⟩⟩, ⟨.polynomial 92,[262, 355, 18, 62, 318],⟨areaIndex (3,4,7),true,(84799/250000)⟩⟩,
    ⟨.polynomial 16,[19, 45, 361, 13, 320],⟨areaIndex (3,1,9),true,(368971/1000000)⟩⟩, ⟨.polynomial 63,[360, 12, 64, 13, 319],⟨areaIndex (3,6,7),true,(77111/500000)⟩⟩,
    ⟨.polynomial 64,[9, 264, 388, 28, 328],⟨areaIndex (0,4,8),true,(64569/200000)⟩⟩, ⟨.polynomial 23,[22, 349, 3, 352, 33],⟨areaIndex (3,4,6),true,(197423/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(197423/1000000)⟩, ⟨areaIndex (0,4,8),true,(64569/200000)⟩, ⟨areaIndex (3,6,7),true,(77111/500000)⟩,
    ⟨areaIndex (3,1,9),true,(368971/1000000)⟩, ⟨areaIndex (3,4,7),true,(84799/250000)⟩, ⟨areaIndex (0,3,7),true,(124209/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(199933/500000)⟩, ⟨areaIndex (2,3,1),true,(2126/15625)⟩, ⟨areaIndex (2,6,7),true,(14983/100000)⟩,
    ⟨areaIndex (0,2,5),true,(303191/1000000)⟩, ⟨areaIndex (0,4,7),true,(11347/50000)⟩, ⟨areaIndex (0,2,4),true,(433139/1000000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 25,[9, 13, 385, 28, 332],⟨areaIndex (2,5,7),true,(229191/1000000)⟩⟩, ⟨.polynomial 93,[7, 15, 386, 268, 21],⟨areaIndex (0,4,5),true,(457133/1000000)⟩⟩,
    ⟨.polynomial 94,[8, 356, 0, 364, 334],⟨areaIndex (3,4,5),true,(433051/1000000)⟩⟩, ⟨.polynomial 67,[9, 16, 388, 365, 23],⟨areaIndex (0,5,8),true,(312017/500000)⟩⟩,
    ⟨.polynomial 67,[10, 17, 389, 366, 336],⟨areaIndex (3,5,7),true,(274403/1000000)⟩⟩, ⟨.polynomial 87,[3, 56, 38, 359, 337],⟨areaIndex (4,5,9),true,(169119/1000000)⟩⟩,
    ⟨.polynomial 68,[3, 352, 369, 0, 24],⟨areaIndex (4,5,6),true,(125453/1000000)⟩⟩, ⟨.polynomial 79,[370, 19, 2, 353, 25],⟨areaIndex (5,6,7),true,(61169/500000)⟩⟩,
    ⟨.polynomial 28,[371, 59, 370, 354, 26],⟨areaIndex (5,6,8),true,(37741/200000)⟩⟩, ⟨.polynomial 29,[404, 32, 399, 16, 339],⟨areaIndex (0,3,1),true,(20093/125000)⟩⟩,
    ⟨.polynomial 69,[405, 276, 400, 36, 340],⟨areaIndex (0,1,8),true,(132669/250000)⟩⟩, ⟨.polynomial 30,[1, 363, 401, 371, 336],⟨areaIndex (0,1,7),true,(113309/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(113309/1000000)⟩, ⟨areaIndex (0,1,8),true,(132669/250000)⟩, ⟨areaIndex (0,3,1),true,(20093/125000)⟩,
    ⟨areaIndex (5,6,8),true,(37741/200000)⟩, ⟨areaIndex (5,6,7),true,(61169/500000)⟩, ⟨areaIndex (4,5,6),true,(125453/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(169119/1000000)⟩, ⟨areaIndex (3,5,7),true,(274403/1000000)⟩, ⟨areaIndex (0,5,8),true,(312017/500000)⟩,
    ⟨areaIndex (3,4,5),true,(433051/1000000)⟩, ⟨areaIndex (0,4,5),true,(457133/1000000)⟩, ⟨areaIndex (2,5,7),true,(229191/1000000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 32,[19, 364, 44, 372, 337],⟨areaIndex (2,1,7),true,(53923/500000)⟩⟩, ⟨.polynomial 95,[18, 26, 398, 28, 33],⟨areaIndex (0,7,8),true,(29643/125000)⟩⟩,
    ⟨.polynomial 88,[22, 62, 38, 364, 45],⟨areaIndex (6,7,8),true,(28409/250000)⟩⟩, ⟨.polynomial 70,[10, 367, 375, 29, 34],⟨areaIndex (3,4,7),true,(47919/125000)⟩⟩,
    ⟨.polynomial 70,[11, 368, 376, 30, 324],⟨areaIndex (5,1,7),true,(22351/125000)⟩⟩, ⟨.polynomial 96,[54, 379, 13, 393, 345],⟨areaIndex (0,3,8),true,(106271/250000)⟩⟩,
    ⟨.polynomial 35,[19, 67, 398, 40, 354],⟨areaIndex (4,8,9),true,(103617/1000000)⟩⟩, ⟨.polynomial 81,[351, 340, 1, 283, 381],⟨areaIndex (0,1,8),false,(807757/1000000)⟩⟩,
    ⟨.polynomial 97,[2, 33, 6, 382, 352],⟨areaIndex (3,7,8),true,(408959/1000000)⟩⟩, ⟨.polynomial 36,[17, 70, 401, 383, 357],⟨areaIndex (5,8,9),true,(111699/500000)⟩⟩,
    ⟨.polynomial 89,[11, 71, 402, 39, 358],⟨areaIndex (1,8,9),true,(199919/1000000)⟩⟩, ⟨.polynomial 98,[9, 1, 403, 36, 355],⟨areaIndex (7,8,9),true,(110207/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(110207/1000000)⟩, ⟨areaIndex (1,8,9),true,(199919/1000000)⟩, ⟨areaIndex (5,8,9),true,(111699/500000)⟩,
    ⟨areaIndex (3,7,8),true,(408959/1000000)⟩, ⟨areaIndex (0,1,8),false,(807757/1000000)⟩, ⟨areaIndex (4,8,9),true,(103617/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(106271/250000)⟩, ⟨areaIndex (5,1,7),true,(22351/125000)⟩, ⟨areaIndex (3,4,7),true,(47919/125000)⟩,
    ⟨areaIndex (6,7,8),true,(28409/250000)⟩, ⟨areaIndex (0,7,8),true,(29643/125000)⟩, ⟨areaIndex (2,1,7),true,(53923/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 82,[400, 2, 392, 386, 352],⟨areaIndex (3,8,9),true,(95189/1000000)⟩⟩, ⟨.polynomial 83,[47, 38, 4, 379, 347],⟨areaIndex (4,7,8),true,(40779/200000)⟩⟩,
    ⟨.polynomial 37,[71, 1, 406, 29, 278],⟨areaIndex (0,3,9),true,(239119/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[423, 38, 64, 342, 341, 340, 339],⟨areaIndex (0,2,9),true,(287321/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[18, 418, 17, 343, 342, 341, 340],⟨areaIndex (0,1,9),true,(101767/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[29, 45, 344, 343, 342, 341],⟨areaIndex (3,6,9),true,(142861/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[14, 9, 345, 344, 343, 342],⟨areaIndex (3,7,9),true,(54021/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 6,7, false⟩,[33, 381, 16, 346, 345, 344, 343],⟨areaIndex (6,7,9),true,(28831/250000)⟩⟩,
    ⟨.polynomial 44,[4, 412, 400],⟨areaIndex (0,2,8),true,(473321/1000000)⟩⟩, ⟨.polynomial 0,[6, 413, 8],⟨areaIndex (0,3,8),true,(106827/250000)⟩⟩,
    ⟨.polynomial 0,[370, 414, 9],⟨areaIndex (0,3,9),false,(363251/1000000)⟩⟩, ⟨.polynomial 1,[369, 45, 23],⟨areaIndex (4,1,7),false,(478217/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,1,7),false,(478217/1000000)⟩, ⟨areaIndex (0,3,9),false,(363251/1000000)⟩, ⟨areaIndex (0,3,8),true,(106827/250000)⟩,
    ⟨areaIndex (0,2,8),true,(473321/1000000)⟩, ⟨areaIndex (6,7,9),true,(28831/250000)⟩, ⟨areaIndex (3,7,9),true,(54021/250000)⟩,
    ⟨areaIndex (3,6,9),true,(142861/1000000)⟩, ⟨areaIndex (0,1,9),true,(101767/250000)⟩, ⟨areaIndex (0,2,9),true,(287321/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(239119/1000000)⟩, ⟨areaIndex (4,7,8),true,(40779/200000)⟩, ⟨areaIndex (3,8,9),true,(95189/1000000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 46,[421, 24, 19],⟨areaIndex (0,5,1),true,(385117/1000000)⟩⟩, ⟨.polynomial 50,[36, 24, 20],⟨areaIndex (2,5,1),true,(103169/200000)⟩⟩,
    ⟨.polynomial 90,[65, 406, 16],⟨areaIndex (2,5,8),true,(733357/1000000)⟩⟩, ⟨.polynomial 2,[23, 399, 391],⟨areaIndex (3,4,1),true,(94419/125000)⟩⟩,
    ⟨.polynomial 71,[405, 15, 21],⟨areaIndex (3,4,8),true,(145903/500000)⟩⟩, ⟨.polynomial 54,[36, 401, 24],⟨areaIndex (3,5,1),true,(546211/1000000)⟩⟩,
    ⟨.polynomial 54,[365, 402, 25],⟨areaIndex (3,5,7),false,(5378/15625)⟩⟩, ⟨.polynomial 54,[366, 38, 403],⟨areaIndex (5,1,7),false,(248597/1000000)⟩⟩,
    ⟨.polynomial 3,[366, 19, 22],⟨areaIndex (3,5,9),false,(86713/200000)⟩⟩, ⟨.polynomial 55,[408, 15, 391],⟨areaIndex (3,5,9),true,(328861/1000000)⟩⟩,
    ⟨.polynomial 56,[49, 21, 23],⟨areaIndex (3,1,8),true,(664079/1000000)⟩⟩, ⟨.polynomial 56,[368, 22, 24],⟨areaIndex (3,1,9),false,(505029/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,1,9),false,(505029/1000000)⟩, ⟨areaIndex (3,1,8),true,(664079/1000000)⟩, ⟨areaIndex (3,5,9),true,(328861/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(86713/200000)⟩, ⟨areaIndex (5,1,7),false,(248597/1000000)⟩, ⟨areaIndex (3,5,7),false,(5378/15625)⟩,
    ⟨areaIndex (3,5,1),true,(546211/1000000)⟩, ⟨areaIndex (3,4,8),true,(145903/500000)⟩, ⟨areaIndex (3,4,1),true,(94419/125000)⟩,
    ⟨areaIndex (2,5,8),true,(733357/1000000)⟩, ⟨areaIndex (2,5,1),true,(103169/200000)⟩, ⟨areaIndex (0,5,1),true,(385117/1000000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 58,[17, 23, 24],⟨areaIndex (3,7,8),true,(10537/25000)⟩⟩, ⟨.polynomial 73,[42, 399, 41],⟨areaIndex (4,5,7),true,(340791/1000000)⟩⟩,
    ⟨.polynomial 59,[42, 41, 35],⟨areaIndex (5,7,8),true,(424679/1000000)⟩⟩, ⟨.polynomial 74,[43, 397, 19],⟨areaIndex (5,7,9),true,(165331/500000)⟩⟩,
    ⟨.polynomial 5,[447, 53, 19, 442, 32],⟨areaIndex (0,2,4),true,(443833/1000000)⟩⟩, ⟨.polynomial 9,[448, 14, 20, 15, 380],⟨areaIndex (0,2,5),true,(41349/125000)⟩⟩,
    ⟨.polynomial 76,[450, 7, 44, 430, 390],⟨areaIndex (2,3,1),true,(27821/200000)⟩⟩, ⟨.polynomial 12,[45, 417, 21, 13, 376],⟨areaIndex (0,3,5),true,(215561/500000)⟩⟩,
    ⟨.polynomial 91,[46, 7, 22, 416, 377],⟨areaIndex (0,3,7),true,(134339/1000000)⟩⟩, ⟨.polynomial 99,[2, 11, 432, 15, 9],⟨areaIndex (2,3,5),true,(47791/250000)⟩⟩,
    ⟨.polynomial 92,[55, 418, 18, 53, 381],⟨areaIndex (3,4,7),true,(200929/500000)⟩⟩, ⟨.polynomial 16,[19, 34, 424, 12, 383],⟨areaIndex (3,1,9),true,(195983/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(195983/500000)⟩, ⟨areaIndex (3,4,7),true,(200929/500000)⟩, ⟨areaIndex (2,3,5),true,(47791/250000)⟩,
    ⟨areaIndex (0,3,7),true,(134339/1000000)⟩, ⟨areaIndex (0,3,5),true,(215561/500000)⟩, ⟨areaIndex (2,3,1),true,(27821/200000)⟩,
    ⟨areaIndex (0,2,5),true,(41349/125000)⟩, ⟨areaIndex (0,2,4),true,(443833/1000000)⟩, ⟨areaIndex (5,7,9),true,(165331/500000)⟩,
    ⟨areaIndex (5,7,8),true,(424679/1000000)⟩, ⟨areaIndex (4,5,7),true,(340791/1000000)⟩, ⟨areaIndex (3,7,8),true,(10537/25000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 23,[20, 410, 1, 413, 24],⟨areaIndex (3,4,6),true,(45009/200000)⟩⟩, ⟨.polynomial 25,[7, 10, 446, 22, 393],⟨areaIndex (2,5,7),true,(31871/125000)⟩⟩,
    ⟨.polynomial 93,[6, 12, 447, 59, 19],⟨areaIndex (0,4,5),true,(543871/1000000)⟩⟩, ⟨.polynomial 93,[398, 20, 448, 60, 7],⟨areaIndex (4,5,7),false,(510943/1000000)⟩⟩,
    ⟨.polynomial 94,[8, 418, 1, 426, 396],⟨areaIndex (3,4,5),true,(10203/20000)⟩⟩, ⟨.polynomial 67,[9, 14, 450, 427, 22],⟨areaIndex (0,5,8),true,(359727/500000)⟩⟩,
    ⟨.polynomial 67,[10, 15, 451, 428, 398],⟨areaIndex (3,5,7),true,(151277/500000)⟩⟩, ⟨.polynomial 67,[399, 24, 452, 429, 16],⟨areaIndex (0,3,5),false,(511369/1000000)⟩⟩,
    ⟨.polynomial 67,[400, 25, 453, 430, 12],⟨areaIndex (5,7,8),false,(503727/1000000)⟩⟩, ⟨.polynomial 100,[11, 19, 7, 4, 26],⟨areaIndex (2,4,5),true,(28359/50000)⟩⟩,
    ⟨.polynomial 27,[12, 19, 8, 432, 27],⟨areaIndex (2,5,8),true,(374981/500000)⟩⟩, ⟨.polynomial 101,[4, 425, 433, 21, 2],⟨areaIndex (3,4,5),true,(8209/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(8209/15625)⟩, ⟨areaIndex (2,5,8),true,(374981/500000)⟩, ⟨areaIndex (2,4,5),true,(28359/50000)⟩,
    ⟨areaIndex (5,7,8),false,(503727/1000000)⟩, ⟨areaIndex (0,3,5),false,(511369/1000000)⟩, ⟨areaIndex (3,5,7),true,(151277/500000)⟩,
    ⟨areaIndex (0,5,8),true,(359727/500000)⟩, ⟨areaIndex (3,4,5),true,(10203/20000)⟩, ⟨areaIndex (4,5,7),false,(510943/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(543871/1000000)⟩, ⟨areaIndex (2,5,7),true,(31871/125000)⟩, ⟨areaIndex (3,4,6),true,(45009/200000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 79,[435, 20, 5, 418, 27],⟨areaIndex (5,6,7),true,(5433/40000)⟩⟩, ⟨.polynomial 28,[436, 51, 435, 419, 28],⟨areaIndex (5,6,8),true,(98391/500000)⟩⟩,
    ⟨.polynomial 102,[24, 0, 428, 1, 5],⟨areaIndex (4,5,6),true,(158207/1000000)⟩⟩, ⟨.polynomial 103,[470, 33, 38, 20, 404],⟨areaIndex (0,3,1),true,(16943/100000)⟩⟩,
    ⟨.polynomial 30,[0, 428, 466, 436, 401],⟨areaIndex (0,1,7),true,(115819/1000000)⟩⟩, ⟨.polynomial 104,[22, 60, 39, 437, 400],⟨areaIndex (2,1,7),true,(118257/1000000)⟩⟩,
    ⟨.polynomial 95,[21, 27, 463, 29, 35],⟨areaIndex (0,7,8),true,(69909/250000)⟩⟩, ⟨.polynomial 33,[464, 431, 2, 29, 35],⟨areaIndex (0,4,7),true,(52629/200000)⟩⟩,
    ⟨.polynomial 70,[13, 432, 440, 30, 36],⟨areaIndex (3,4,7),true,(93409/200000)⟩⟩, ⟨.polynomial 70,[14, 433, 441, 31, 389],⟨areaIndex (5,1,7),true,(195661/1000000)⟩⟩,
    ⟨.polynomial 105,[432, 31, 56, 9, 18],⟨areaIndex (6,7,8),true,(263/2000)⟩⟩, ⟨.polynomial 96,[50, 445, 17, 459, 411],⟨areaIndex (0,3,8),true,(22057/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(22057/50000)⟩, ⟨areaIndex (6,7,8),true,(263/2000)⟩, ⟨areaIndex (5,1,7),true,(195661/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(93409/200000)⟩, ⟨areaIndex (0,4,7),true,(52629/200000)⟩, ⟨areaIndex (0,7,8),true,(69909/250000)⟩,
    ⟨areaIndex (2,1,7),true,(118257/1000000)⟩, ⟨areaIndex (0,1,7),true,(115819/1000000)⟩, ⟨areaIndex (0,3,1),true,(16943/100000)⟩,
    ⟨areaIndex (4,5,6),true,(158207/1000000)⟩, ⟨areaIndex (5,6,8),true,(98391/500000)⟩, ⟨areaIndex (5,6,7),true,(5433/40000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 106,[0, 438, 18, 43, 406],⟨areaIndex (0,4,8),true,(66733/200000)⟩⟩, ⟨.polynomial 35,[0, 60, 465, 44, 421],⟨areaIndex (4,8,9),true,(106809/1000000)⟩⟩,
    ⟨.polynomial 97,[2, 35, 7, 448, 418],⟨areaIndex (3,7,8),true,(233003/500000)⟩⟩, ⟨.polynomial 36,[21, 62, 467, 449, 423],⟨areaIndex (5,8,9),true,(120617/500000)⟩⟩,
    ⟨.polynomial 98,[9, 0, 468, 37, 420],⟨areaIndex (7,8,9),true,(65337/500000)⟩⟩, ⟨.polynomial 82,[465, 1, 457, 451, 417],⟨areaIndex (3,8,9),true,(97039/1000000)⟩⟩,
    ⟨.polynomial 107,[452, 7, 3, 16, 21],⟨areaIndex (3,6,8),true,(363217/1000000)⟩⟩, ⟨.polynomial 37,[62, 1, 471, 31, 56],⟨areaIndex (1,8,9),true,(41819/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[488, 39, 59, 407, 406, 405, 404],⟨areaIndex (0,2,9),true,(58481/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[35, 23, 22, 408, 407, 406, 405],⟨areaIndex (2,5,9),true,(446113/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,6, true⟩,[33, 3, 409, 408, 407, 406],⟨areaIndex (3,6,9),true,(32087/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,7, true⟩,[14, 8, 410, 409, 408, 407],⟨areaIndex (3,7,9),true,(63617/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63617/250000)⟩, ⟨areaIndex (3,6,9),true,(32087/200000)⟩, ⟨areaIndex (2,5,9),true,(446113/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(58481/200000)⟩, ⟨areaIndex (1,8,9),true,(41819/200000)⟩, ⟨areaIndex (3,6,8),true,(363217/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(97039/1000000)⟩, ⟨areaIndex (7,8,9),true,(65337/500000)⟩, ⟨areaIndex (5,8,9),true,(120617/500000)⟩,
    ⟨areaIndex (3,7,8),true,(233003/500000)⟩, ⟨areaIndex (4,8,9),true,(106809/1000000)⟩, ⟨areaIndex (0,4,8),true,(66733/200000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 44,[3, 476, 464],⟨areaIndex (0,2,8),true,(95681/200000)⟩⟩, ⟨.polynomial 46,[482, 20, 15],⟨areaIndex (0,5,1),true,(1264/3125)⟩⟩,
    ⟨.polynomial 50,[36, 20, 16],⟨areaIndex (2,5,1),true,(284443/500000)⟩⟩, ⟨.polynomial 50,[428, 21, 17],⟨areaIndex (2,5,7),false,(151041/500000)⟩⟩,
    ⟨.polynomial 90,[6, 468, 12],⟨areaIndex (2,5,8),true,(780347/1000000)⟩⟩, ⟨.polynomial 2,[20, 461, 453],⟨areaIndex (3,4,1),true,(167809/200000)⟩⟩,
    ⟨.polynomial 71,[467, 12, 16],⟨areaIndex (3,4,8),true,(18553/62500)⟩⟩, ⟨.polynomial 54,[36, 463, 21],⟨areaIndex (3,5,1),true,(118243/200000)⟩⟩,
    ⟨.polynomial 54,[427, 464, 22],⟨areaIndex (3,5,7),false,(327339/1000000)⟩⟩, ⟨.polynomial 55,[468, 10, 451],⟨areaIndex (3,5,9),true,(69287/200000)⟩⟩,
    ⟨.polynomial 56,[427, 16, 14],⟨areaIndex (3,1,9),false,(494003/1000000)⟩⟩, ⟨.polynomial 58,[11, 17, 18],⟨areaIndex (3,7,8),true,(482181/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(482181/1000000)⟩, ⟨areaIndex (3,1,9),false,(494003/1000000)⟩, ⟨areaIndex (3,5,9),true,(69287/200000)⟩,
    ⟨areaIndex (3,5,7),false,(327339/1000000)⟩, ⟨areaIndex (3,5,1),true,(118243/200000)⟩, ⟨areaIndex (3,4,8),true,(18553/62500)⟩,
    ⟨areaIndex (3,4,1),true,(167809/200000)⟩, ⟨areaIndex (2,5,8),true,(780347/1000000)⟩, ⟨areaIndex (2,5,7),false,(151041/500000)⟩,
    ⟨areaIndex (2,5,1),true,(284443/500000)⟩, ⟨areaIndex (0,5,1),true,(1264/3125)⟩, ⟨areaIndex (0,2,8),true,(95681/200000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 73,[33, 458, 35],⟨areaIndex (4,5,7),true,(48379/125000)⟩⟩, ⟨.polynomial 9,[504, 8, 12, 10, 436],⟨areaIndex (0,2,5),true,(365069/1000000)⟩⟩,
    ⟨.polynomial 108,[506, 6, 34, 52, 42],⟨areaIndex (2,3,1),true,(85429/500000)⟩⟩, ⟨.polynomial 11,[35, 8, 27, 9, 432],⟨areaIndex (0,3,4),true,(525449/1000000)⟩⟩,
    ⟨.polynomial 99,[1, 6, 487, 8, 5],⟨areaIndex (2,3,5),true,(2889/12500)⟩⟩, ⟨.polynomial 109,[421, 435, 10, 46, 5],⟨areaIndex (3,4,5),false,(147877/200000)⟩⟩,
    ⟨.polynomial 110,[2, 5, 34, 42, 422],⟨areaIndex (0,4,5),true,(71961/125000)⟩⟩, ⟨.polynomial 111,[5, 43, 0, 2, 47],⟨areaIndex (2,4,5),true,(317629/500000)⟩⟩,
    ⟨.polynomial 112,[6, 12, 18, 3, 445],⟨areaIndex (0,3,5),true,(502139/1000000)⟩⟩, ⟨.polynomial 112,[49, 446, 7, 13, 4],⟨areaIndex (0,5,1),false,(429081/1000000)⟩⟩,
    ⟨.polynomial 113,[8, 9, 503, 2, 18],⟨areaIndex (0,4,5),true,(82913/125000)⟩⟩, ⟨.polynomial 114,[51, 438, 1, 5, 15],⟨areaIndex (0,4,5),false,(731841/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(731841/1000000)⟩, ⟨areaIndex (0,4,5),true,(82913/125000)⟩, ⟨areaIndex (0,5,1),false,(429081/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(502139/1000000)⟩, ⟨areaIndex (2,4,5),true,(317629/500000)⟩, ⟨areaIndex (0,4,5),true,(71961/125000)⟩,
    ⟨areaIndex (3,4,5),false,(147877/200000)⟩, ⟨areaIndex (2,3,5),true,(2889/12500)⟩, ⟨areaIndex (0,3,4),true,(525449/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(85429/500000)⟩, ⟨areaIndex (0,2,5),true,(365069/1000000)⟩, ⟨areaIndex (4,5,7),true,(48379/125000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 114,[1, 16, 52, 439, 2],⟨areaIndex (3,4,5),true,(644951/1000000)⟩⟩, ⟨.polynomial 93,[4, 12, 506, 0, 16],⟨areaIndex (0,4,5),true,(48559/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(48559/62500)⟩, ⟨areaIndex (3,4,5),true,(644951/1000000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,4,5)) (low := (48559/62500)) (high := (731841/1000000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmppmpmmpppp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
