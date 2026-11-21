module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmppmm

/-! Scalar-area row `rmmpmpmmppmm` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmppmm

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,7,8),false,(13812825666721/21480739000000)⟩,
    ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩,
    ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩, ⟨areaIndex (3,5,1),false,(77/125)⟩, ⟨areaIndex (3,4,8),false,(341/1000)⟩,
    ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩,
    ⟨areaIndex (2,5,1),false,(77/125)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩, ⟨areaIndex (0,1,8),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (0,2,5),false,(2063683/4437500)⟩, ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,1,8),true,(93/1000)⟩, ⟨areaIndex (5,1,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,9),true,(279/1000)⟩, ⟨areaIndex (4,1,8),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
    ⟨areaIndex (3,1,8),true,(347/500)⟩, ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,1),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,1,8),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,1),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(279/1000)⟩,
    ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,1),true,(279/1000)⟩,
    ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,1),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,1),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(93/1000)⟩]

theorem seeds_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (4,8,9) false ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC014 p),
    cap_seed hs (4,7,8) true ((13812825666721/21480739000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC025 p),
    cap_seed hs (4,1,8) true ((751411663/1024600000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC002 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,1,8) false ((31405357/39250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC013 p),
    cap_seed hs (3,5,8) false ((1180877267/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC012 p),
    cap_seed hs (3,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC037 p),
    cap_seed hs (3,4,8) false ((341/1000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC011 p),
    cap_seed hs (3,4,1) true ((241351/250000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC024 p),
    cap_seed hs (2,1,8) false ((1482528013/1570000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC010 p),
    cap_seed hs (2,5,8) false ((8963/10000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC022 p),
    cap_seed hs (2,5,1) true ((77/125)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC029 p),
    cap_seed hs (2,4,1) true ((9903559/10000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC021 p),
    cap_seed hs (0,1,8) false ((4193/5123)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC036 p),
    cap_seed hs (0,4,5) true ((34759349289/45917449000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC008 p),
    cap_seed hs (0,3,8) true ((768362207/1393375000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC007 p),
    cap_seed hs (0,2,8) true ((8211687447/13933750000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC015 p),
    cap_seed hs (0,2,5) true ((2063683/4437500)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC030 p),
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,6,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (5,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,9) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,6,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,1,8) false [7, 9] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,8) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,1,6) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,9) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,4) 6)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,2,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,3,8) 9)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (3,5,1) 7)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause5 : Clause := [(rel5.index facts true).getD []]

def rel6 : Relation := (.plucker ⟨3,0,5,1,8⟩)

def clause6 : Clause := [(rel6.index facts true).getD []]

def rel7 : Relation := (.plucker ⟨3,2,4,1,8⟩)

def clause7 : Clause := [(rel7.index facts true).getD []]

def rel8 : Relation := (.plucker ⟨3,4,5,1,8⟩)

def clause8 : Clause := [(rel8.index facts true).getD []]

def rel9 : Relation := (.plucker ⟨4,0,2,1,6⟩)

def clause9 : Clause := [(rel9.index facts true).getD []]

def rel10 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨5,0,3,1,8⟩)

def clause11 : Clause := [(rel11.index facts false).getD []]

def rel12 : Relation := (.plucker ⟨5,0,4,1,8⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨1,0,2,3,8⟩)

def clause13 : Clause := [(rel13.index facts false).getD []]

def rel14 : Relation := (.plucker ⟨1,0,3,5,8⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨1,3,4,7,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨1,3,7,8,9⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨8,0,3,1,6⟩)

def clause19 : Clause := [(rel19.index facts true).getD []]

def rel20 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause20 : Clause := [(rel20.index facts true).getD []]

def rel21 : Relation := (.plucker ⟨8,0,4,5,1⟩)

def clause21 : Clause := [(rel21.index facts true).getD []]

def rel22 : Relation := (.plucker ⟨8,3,4,5,1⟩)

def clause22 : Clause := [(rel22.index facts true).getD []]

def rel23 : Relation := (.plucker ⟨8,3,4,1,9⟩)

def clause23 : Clause := [(rel23.index facts true).getD []]

def rel24 : Relation := (.plucker ⟨8,3,4,7,9⟩)

def clause24 : Clause := [(rel24.index facts true).getD []]

def rel25 : Relation := (.plucker ⟨8,3,5,1,6⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨8,3,1,6,7⟩)

def clause26 : Clause := [(rel26.index facts false).getD []]

def rel27 : Relation := (.plucker ⟨9,0,2,4,8⟩)

def clause27 : Clause := [(rel27.index facts false).getD []]

def rel28 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,3,4,6,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.quad (0,9,8,4) [6] true)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,6) [9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,4,7) [6, 9] false)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (4,5,9,8) [6] false)

def clause34 : Clause := [(rel34.index facts true).getD []]

def rel35 : Relation := (.quad (4,7,9,8) [6] false)

def clause35 : Clause := [(rel35.index facts true).getD []]

def terms36 : SignedPoly := [(-5,[(0,8,3)]), (-3,[(0,8,4)]), (11,[(0,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply signed_clause hs terms36 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 0) (W 8)).1
  change min (3*sarea (W 0) (W 8) (W 3)) (5*sarea (W 0) (W 8) (W 3)) + min (3*sarea (W 0) (W 8) (W 4)) (5*sarea (W 0) (W 8) (W 4)) + min (3*sarea (W 0) (W 8) (W 8)) (5*sarea (W 0) (W 8) (W 8)) ≤ 11*sarea (W 0) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 0) (W 8) (W 3) ≤ 3*sarea (W 0) (W 8) (W 3) := by
    have hd : sarea (W 0) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 0) (W 8) (W 4) ≤ 5*sarea (W 0) (W 8) (W 4) := by
    have hd : 0 < sarea (W 0) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms37 : SignedPoly := [(-5,[(0,9,3)]), (-3,[(0,9,4)]), (-3,[(0,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms38 : SignedPoly := [(-5,[(5,9,3)]), (-3,[(5,9,4)]), (-3,[(5,9,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply signed_clause hs terms38 _ (by decide +kernel)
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
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms39 : SignedPoly := [(-5,[(1,8,3)]), (-3,[(1,8,4)]), (11,[(1,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply signed_clause hs terms39 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 1) (W 8)).1
  change min (3*sarea (W 1) (W 8) (W 3)) (5*sarea (W 1) (W 8) (W 3)) + min (3*sarea (W 1) (W 8) (W 4)) (5*sarea (W 1) (W 8) (W 4)) + min (3*sarea (W 1) (W 8) (W 8)) (5*sarea (W 1) (W 8) (W 8)) ≤ 11*sarea (W 1) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 1) (W 8) (W 3) ≤ 3*sarea (W 1) (W 8) (W 3) := by
    have hd : sarea (W 1) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (1,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 1) (W 8) (W 4) ≤ 5*sarea (W 1) (W 8) (W 4) := by
    have hd : 0 < sarea (W 1) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (1,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def terms40 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply signed_clause hs terms40 _ (by decide +kernel)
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
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel41 : Relation := (.fan (0,4,1) 7)

def clause41 : Clause := [(rel41.index facts true).getD []]

def rel42 : Relation := (.fan (0,4,8) 6)

def clause42 : Clause := [(rel42.index facts false).getD []]

def rel43 : Relation := (.fan (2,1,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (2,6,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.fan (3,4,8) 9)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.fan (3,5,8) 9)

def clause46 : Clause := [(rel46.index facts false).getD []]

def rel47 : Relation := (.fan (3,1,9) 7)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.fan (3,6,8) 9)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.fan (3,7,8) 9)

def clause49 : Clause := [(rel49.index facts false).getD []]

def rel50 : Relation := (.fan (4,1,8) 6)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨0,2,3,1,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨0,2,5,7,8⟩)

def clause52 : Clause := [(rel52.index facts false).getD []]

def rel53 : Relation := (.plucker ⟨0,2,1,6,8⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨3,0,1,7,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨4,5,1,7,9⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.plucker ⟨1,2,3,7,8⟩)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.plucker ⟨1,3,4,6,8⟩)

def clause57 : Clause := [(rel57.index facts true).getD []]

def rel58 : Relation := (.plucker ⟨1,3,6,8,9⟩)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause59 : Clause := [(rel59.index facts false).getD []]

def rel60 : Relation := (.plucker ⟨7,3,4,1,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨7,3,4,6,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨8,0,3,5,1⟩)

def clause62 : Clause := [(rel62.index facts false).getD []]

def rel63 : Relation := (.plucker ⟨8,0,3,5,9⟩)

def clause63 : Clause := [(rel63.index facts true).getD []]

def rel64 : Relation := (.plucker ⟨8,3,5,1,7⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause66 : Clause := [(rel66.index facts false).getD []]

def rel67 : Relation := (.plucker ⟨9,0,1,6,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨9,2,3,4,7⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨9,3,4,5,8⟩)

def clause69 : Clause := [(rel69.index facts false).getD []]

def rel70 : Relation := (.fan (0,4,9) 6)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.fan (0,1,8) 7)

def clause71 : Clause := [(rel71.index facts false).getD []]

def rel72 : Relation := (.fan (0,1,9) 7)

def clause72 : Clause := [(rel72.index facts false).getD []]

def rel73 : Relation := (.fan (2,4,8) 9)

def clause73 : Clause := [(rel73.index facts false).getD []]

def rel74 : Relation := (.fan (2,5,1) 7)

def clause74 : Clause := [(rel74.index facts true).getD []]

def rel75 : Relation := (.fan (2,1,9) 7)

def clause75 : Clause := [(rel75.index facts false).getD []]

def rel76 : Relation := (.fan (2,7,8) 9)

def clause76 : Clause := [(rel76.index facts false).getD []]

def rel77 : Relation := (.fan (3,1,6) 7)

def clause77 : Clause := [(rel77.index facts false).getD []]

def rel78 : Relation := (.fan (3,1,8) 7)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨0,2,4,6,8⟩)

def clause79 : Clause := [(rel79.index facts true).getD []]

def rel80 : Relation := (.plucker ⟨1,2,4,5,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨6,0,2,4,8⟩)

def clause81 : Clause := [(rel81.index facts false).getD []]

def rel82 : Relation := (.plucker ⟨6,3,4,7,8⟩)

def clause82 : Clause := [(rel82.index facts false).getD []]

def rel83 : Relation := (.plucker ⟨7,0,2,5,8⟩)

def clause83 : Clause := [(rel83.index facts true).getD []]

def rel84 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨8,0,3,6,7⟩)

def clause85 : Clause := [(rel85.index facts false).getD []]

def rel86 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause86 : Clause := [(rel86.index facts true).getD []]

def rel87 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def terms88 : SignedPoly := [(-5,[(7,8,3)]), (-3,[(7,8,4)]), (11,[(7,8,9)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply signed_clause hs terms88 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 7) (W 8)).1
  change min (3*sarea (W 7) (W 8) (W 3)) (5*sarea (W 7) (W 8) (W 3)) + min (3*sarea (W 7) (W 8) (W 4)) (5*sarea (W 7) (W 8) (W 4)) + min (3*sarea (W 7) (W 8) (W 8)) (5*sarea (W 7) (W 8) (W 8)) ≤ 11*sarea (W 7) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 7) (W 8) (W 3) ≤ 3*sarea (W 7) (W 8) (W 3) := by
    have hd : sarea (W 7) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (7,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 7) (W 8) (W 4) ≤ 5*sarea (W 7) (W 8) (W 4) := by
    have hd : 0 < sarea (W 7) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (7,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel89 : Relation := (.fan (4,1,9) 6)

def clause89 : Clause := [(rel89.index facts true).getD []]

def rel90 : Relation := (.fan (4,7,8) 6)

def clause90 : Clause := [(rel90.index facts true).getD []]

def rel91 : Relation := (.plucker ⟨2,0,1,7,8⟩)

def clause91 : Clause := [(rel91.index facts false).getD []]

def rel92 : Relation := (.plucker ⟨3,0,2,1,9⟩)

def clause92 : Clause := [(rel92.index facts true).getD []]

def rel93 : Relation := (.plucker ⟨3,5,1,7,8⟩)

def clause93 : Clause := [(rel93.index facts false).getD []]

def rel94 : Relation := (.plucker ⟨4,0,5,1,9⟩)

def clause94 : Clause := [(rel94.index facts false).getD []]

def rel95 : Relation := (.plucker ⟨0,2,4,5,7⟩)

def clause95 : Clause := [(rel95.index facts false).getD []]

def rel96 : Relation := (.plucker ⟨3,0,1,6,8⟩)

def clause96 : Clause := [(rel96.index facts false).getD []]

def rel97 : Relation := (.plucker ⟨3,2,1,6,8⟩)

def clause97 : Clause := [(rel97.index facts false).getD []]

def rel98 : Relation := (.plucker ⟨4,0,2,6,8⟩)

def clause98 : Clause := [(rel98.index facts true).getD []]

def rel99 : Relation := (.plucker ⟨4,0,5,6,9⟩)

def clause99 : Clause := [(rel99.index facts true).getD []]

def rel100 : Relation := (.plucker ⟨8,0,2,7,9⟩)

def clause100 : Clause := [(rel100.index facts true).getD []]

def rel101 : Relation := (.plucker ⟨8,0,4,7,9⟩)

def clause101 : Clause := [(rel101.index facts false).getD []]

def rel102 : Relation := (.fan (0,3,4) 6)

def clause102 : Clause := [(rel102.index facts true).getD []]

def rel103 : Relation := (.fan (4,5,8) 6)

def clause103 : Clause := [(rel103.index facts true).getD []]

def rel104 : Relation := (.plucker ⟨0,3,4,6,8⟩)

def clause104 : Clause := [(rel104.index facts true).getD []]

def rel105 : Relation := (.plucker ⟨2,0,3,6,9⟩)

def clause105 : Clause := [(rel105.index facts false).getD []]

def rel106 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause106 : Clause := [(rel106.index facts false).getD []]

def rel107 : Relation := (.plucker ⟨1,3,6,7,9⟩)

def clause107 : Clause := [(rel107.index facts false).getD []]

def rel108 : Relation := (.plucker ⟨7,0,3,5,8⟩)

def clause108 : Clause := [(rel108.index facts true).getD []]

def rel109 : Relation := (.plucker ⟨8,0,2,1,6⟩)

def clause109 : Clause := [(rel109.index facts true).getD []]

def rel110 : Relation := (.plucker ⟨8,0,2,6,9⟩)

def clause110 : Clause := [(rel110.index facts true).getD []]

def terms111 : SignedPoly := [(-5,[(5,8,3)]), (-3,[(5,8,4)]), (11,[(5,8,9)])]

def clause111 : Clause := [(terms111.index facts).getD []]

theorem clause111_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause111).Holds (areaVars W) := by
  apply signed_clause hs terms111 _ (by decide +kernel)
  have hb := (p.barycentric_line (W 5) (W 8)).1
  change min (3*sarea (W 5) (W 8) (W 3)) (5*sarea (W 5) (W 8) (W 3)) + min (3*sarea (W 5) (W 8) (W 4)) (5*sarea (W 5) (W 8) (W 4)) + min (3*sarea (W 5) (W 8) (W 8)) (5*sarea (W 5) (W 8) (W 8)) ≤ 11*sarea (W 5) (W 8) (W 9) at hb
  have hhC : 5*sarea (W 5) (W 8) (W 3) ≤ 3*sarea (W 5) (W 8) (W 3) := by
    have hd : sarea (W 5) (W 8) (W 3) < 0 := (show OrientHolds false (Bracket.eval W (5,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  have hhE : 3*sarea (W 5) (W 8) (W 4) ≤ 5*sarea (W 5) (W 8) (W 4) := by
    have hd : 0 < sarea (W 5) (W 8) (W 4) := (show OrientHolds true (Bracket.eval W (5,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_right hhC, min_eq_left hhE] at hb
  norm_num [terms111,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel112 : Relation := (.plucker ⟨4,0,5,6,8⟩)

def clause112 : Clause := [(rel112.index facts true).getD []]

def rel113 : Relation := (.plucker ⟨4,0,1,6,8⟩)

def clause113 : Clause := [(rel113.index facts true).getD []]

def rel114 : Relation := (.plucker ⟨1,2,4,5,9⟩)

def clause114 : Clause := [(rel114.index facts false).getD []]

def rel115 : Relation := (.plucker ⟨1,3,5,7,9⟩)

def clause115 : Clause := [(rel115.index facts false).getD []]

def rel116 : Relation := (.plucker ⟨9,2,4,6,8⟩)

def clause116 : Clause := [(rel116.index facts false).getD []]

def rel117 : Relation := (.plucker ⟨9,1,6,7,8⟩)

def clause117 : Clause := [(rel117.index facts false).getD []]

def rel118 : Relation := (.fan (3,4,1) 7)

def clause118 : Clause := [(rel118.index facts true).getD []]

def rel119 : Relation := (.fan (4,7,9) 6)

def clause119 : Clause := [(rel119.index facts true).getD []]

def rel120 : Relation := (.plucker ⟨0,4,5,6,8⟩)

def clause120 : Clause := [(rel120.index facts true).getD []]

def rel121 : Relation := (.plucker ⟨4,5,1,7,8⟩)

def clause121 : Clause := [(rel121.index facts false).getD []]

def rel122 : Relation := (.plucker ⟨6,0,5,8,9⟩)

def clause122 : Clause := [(rel122.index facts false).getD []]

def rel123 : Relation := (.plucker ⟨8,3,4,5,9⟩)

def clause123 : Clause := [(rel123.index facts true).getD []]

def rel124 : Relation := (.plucker ⟨9,0,2,1,8⟩)

def clause124 : Clause := [(rel124.index facts false).getD []]

def rel125 : Relation := (.plucker ⟨9,2,3,1,8⟩)

def clause125 : Clause := [(rel125.index facts true).getD []]

def rel126 : Relation := (.plucker ⟨9,2,4,5,8⟩)

def clause126 : Clause := [(rel126.index facts false).getD []]

def rel127 : Relation := (.fan (2,5,8) 9)

def clause127 : Clause := [(rel127.index facts false).getD []]

def rel128 : Relation := (.fan (4,5,9) 6)

def clause128 : Clause := [(rel128.index facts true).getD []]

def rel129 : Relation := (.plucker ⟨0,2,4,7,8⟩)

def clause129 : Clause := [(rel129.index facts false).getD []]

def rel130 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause130 : Clause := [(rel130.index facts false).getD []]

def rel131 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause131 : Clause := [(rel131.index facts false).getD []]

def rel132 : Relation := (.plucker ⟨1,2,3,7,9⟩)

def clause132 : Clause := [(rel132.index facts false).getD []]

def rel133 : Relation := (.plucker ⟨7,3,5,1,9⟩)

def clause133 : Clause := [(rel133.index facts true).getD []]

def rel134 : Relation := (.plucker ⟨8,0,2,5,1⟩)

def clause134 : Clause := [(rel134.index facts false).getD []]

def rel135 : Relation := (.plucker ⟨8,0,3,4,5⟩)

def clause135 : Clause := [(rel135.index facts false).getD []]

def rel136 : Relation := (.plucker ⟨8,0,4,5,9⟩)

def clause136 : Clause := [(rel136.index facts false).getD []]

def rel137 : Relation := (.plucker ⟨8,0,4,1,9⟩)

def clause137 : Clause := [(rel137.index facts false).getD []]

def rel138 : Relation := (.plucker ⟨8,2,4,7,9⟩)

def clause138 : Clause := [(rel138.index facts true).getD []]

def rel139 : Relation := (.fan (0,5,1) 7)

def clause139 : Clause := [(rel139.index facts true).getD []]

def rel140 : Relation := (.fan (2,4,1) 7)

def clause140 : Clause := [(rel140.index facts true).getD []]

def rel141 : Relation := (.fan (2,1,8) 7)

def clause141 : Clause := [(rel141.index facts false).getD []]

def rel142 : Relation := (.plucker ⟨0,2,5,1,8⟩)

def clause142 : Clause := [(rel142.index facts false).getD []]

def rel143 : Relation := (.plucker ⟨2,4,5,1,8⟩)

def clause143 : Clause := [(rel143.index facts true).getD []]

def rel144 : Relation := (.plucker ⟨3,4,1,7,8⟩)

def clause144 : Clause := [(rel144.index facts false).getD []]

def rel145 : Relation := (.plucker ⟨4,2,1,6,8⟩)

def clause145 : Clause := [(rel145.index facts false).getD []]

def rel146 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause146 : Clause := [(rel146.index facts false).getD []]

def rel147 : Relation := (.plucker ⟨5,2,4,1,8⟩)

def clause147 : Clause := [(rel147.index facts true).getD []]

def rel148 : Relation := (.plucker ⟨1,0,2,5,8⟩)

def clause148 : Clause := [(rel148.index facts true).getD []]

def rel149 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause149 : Clause := [(rel149.index facts true).getD []]

def rel150 : Relation := (.plucker ⟨7,2,4,5,8⟩)

def clause150 : Clause := [(rel150.index facts false).getD []]

def rel151 : Relation := (.plucker ⟨7,3,1,8,9⟩)

def clause151 : Clause := [(rel151.index facts false).getD []]

def rel152 : Relation := (.plucker ⟨8,0,2,3,9⟩)

def clause152 : Clause := [(rel152.index facts false).getD []]

def rel153 : Relation := (.plucker ⟨8,0,2,4,5⟩)

def clause153 : Clause := [(rel153.index facts false).getD []]

def rel154 : Relation := (.plucker ⟨8,0,2,4,1⟩)

def clause154 : Clause := [(rel154.index facts false).getD []]

def rel155 : Relation := (.plucker ⟨8,0,2,5,6⟩)

def clause155 : Clause := [(rel155.index facts true).getD []]

def rel156 : Relation := (.plucker ⟨8,0,2,5,7⟩)

def clause156 : Clause := [(rel156.index facts false).getD []]

def rel157 : Relation := (.plucker ⟨8,0,2,1,7⟩)

def clause157 : Clause := [(rel157.index facts false).getD []]

def rel158 : Relation := (.plucker ⟨8,0,3,4,6⟩)

def clause158 : Clause := [(rel158.index facts false).getD []]

def rel159 : Relation := (.plucker ⟨8,0,3,4,7⟩)

def clause159 : Clause := [(rel159.index facts false).getD []]

def rel160 : Relation := (.plucker ⟨8,0,3,5,6⟩)

def clause160 : Clause := [(rel160.index facts true).getD []]

def rel161 : Relation := (.plucker ⟨8,0,3,5,7⟩)

def clause161 : Clause := [(rel161.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159, clause160, clause161]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
    equation_clause hs rel5 true (by decide) (by decide +kernel),
    equation_clause hs rel6 true (by decide) (by decide +kernel),
    equation_clause hs rel7 true (by decide) (by decide +kernel),
    equation_clause hs rel8 true (by decide) (by decide +kernel),
    equation_clause hs rel9 true (by decide) (by decide +kernel),
    equation_clause hs rel10 true (by decide) (by decide +kernel),
    equation_clause hs rel11 false (by decide) (by decide +kernel),
    equation_clause hs rel12 true (by decide) (by decide +kernel),
    equation_clause hs rel13 false (by decide) (by decide +kernel),
    equation_clause hs rel14 true (by decide) (by decide +kernel),
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 true (by decide) (by decide +kernel),
    equation_clause hs rel20 true (by decide) (by decide +kernel),
    equation_clause hs rel21 true (by decide) (by decide +kernel),
    equation_clause hs rel22 true (by decide) (by decide +kernel),
    equation_clause hs rel23 true (by decide) (by decide +kernel),
    equation_clause hs rel24 true (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 false (by decide) (by decide +kernel),
    equation_clause hs rel27 false (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,9,8,4) [6] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,6) [9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    clause38_holds p hs,
    clause39_holds p hs,
    clause40_holds p hs,
    equation_clause hs rel41 true (by decide) (by decide +kernel),
    equation_clause hs rel42 false (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 false (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 false (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 false (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 true (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 false (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 false (by decide) (by decide +kernel),
    equation_clause hs rel63 true (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 false (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 false (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 false (by decide) (by decide +kernel),
    equation_clause hs rel72 false (by decide) (by decide +kernel),
    equation_clause hs rel73 false (by decide) (by decide +kernel),
    equation_clause hs rel74 true (by decide) (by decide +kernel),
    equation_clause hs rel75 false (by decide) (by decide +kernel),
    equation_clause hs rel76 false (by decide) (by decide +kernel),
    equation_clause hs rel77 false (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 true (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 false (by decide) (by decide +kernel),
    equation_clause hs rel82 false (by decide) (by decide +kernel),
    equation_clause hs rel83 true (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 false (by decide) (by decide +kernel),
    equation_clause hs rel86 true (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel),
    clause88_holds p hs,
    equation_clause hs rel89 true (by decide) (by decide +kernel),
    equation_clause hs rel90 true (by decide) (by decide +kernel),
    equation_clause hs rel91 false (by decide) (by decide +kernel),
    equation_clause hs rel92 true (by decide) (by decide +kernel),
    equation_clause hs rel93 false (by decide) (by decide +kernel),
    equation_clause hs rel94 false (by decide) (by decide +kernel),
    equation_clause hs rel95 false (by decide) (by decide +kernel),
    equation_clause hs rel96 false (by decide) (by decide +kernel),
    equation_clause hs rel97 false (by decide) (by decide +kernel),
    equation_clause hs rel98 true (by decide) (by decide +kernel),
    equation_clause hs rel99 true (by decide) (by decide +kernel),
    equation_clause hs rel100 true (by decide) (by decide +kernel),
    equation_clause hs rel101 false (by decide) (by decide +kernel),
    equation_clause hs rel102 true (by decide) (by decide +kernel),
    equation_clause hs rel103 true (by decide) (by decide +kernel),
    equation_clause hs rel104 true (by decide) (by decide +kernel),
    equation_clause hs rel105 false (by decide) (by decide +kernel),
    equation_clause hs rel106 false (by decide) (by decide +kernel),
    equation_clause hs rel107 false (by decide) (by decide +kernel),
    equation_clause hs rel108 true (by decide) (by decide +kernel),
    equation_clause hs rel109 true (by decide) (by decide +kernel),
    equation_clause hs rel110 true (by decide) (by decide +kernel),
    clause111_holds p hs,
    equation_clause hs rel112 true (by decide) (by decide +kernel),
    equation_clause hs rel113 true (by decide) (by decide +kernel),
    equation_clause hs rel114 false (by decide) (by decide +kernel),
    equation_clause hs rel115 false (by decide) (by decide +kernel),
    equation_clause hs rel116 false (by decide) (by decide +kernel),
    equation_clause hs rel117 false (by decide) (by decide +kernel),
    equation_clause hs rel118 true (by decide) (by decide +kernel),
    equation_clause hs rel119 true (by decide) (by decide +kernel),
    equation_clause hs rel120 true (by decide) (by decide +kernel),
    equation_clause hs rel121 false (by decide) (by decide +kernel),
    equation_clause hs rel122 false (by decide) (by decide +kernel),
    equation_clause hs rel123 true (by decide) (by decide +kernel),
    equation_clause hs rel124 false (by decide) (by decide +kernel),
    equation_clause hs rel125 true (by decide) (by decide +kernel),
    equation_clause hs rel126 false (by decide) (by decide +kernel),
    equation_clause hs rel127 false (by decide) (by decide +kernel),
    equation_clause hs rel128 true (by decide) (by decide +kernel),
    equation_clause hs rel129 false (by decide) (by decide +kernel),
    equation_clause hs rel130 false (by decide) (by decide +kernel),
    equation_clause hs rel131 false (by decide) (by decide +kernel),
    equation_clause hs rel132 false (by decide) (by decide +kernel),
    equation_clause hs rel133 true (by decide) (by decide +kernel),
    equation_clause hs rel134 false (by decide) (by decide +kernel),
    equation_clause hs rel135 false (by decide) (by decide +kernel),
    equation_clause hs rel136 false (by decide) (by decide +kernel),
    equation_clause hs rel137 false (by decide) (by decide +kernel),
    equation_clause hs rel138 true (by decide) (by decide +kernel),
    equation_clause hs rel139 true (by decide) (by decide +kernel),
    equation_clause hs rel140 true (by decide) (by decide +kernel),
    equation_clause hs rel141 false (by decide) (by decide +kernel),
    equation_clause hs rel142 false (by decide) (by decide +kernel),
    equation_clause hs rel143 true (by decide) (by decide +kernel),
    equation_clause hs rel144 false (by decide) (by decide +kernel),
    equation_clause hs rel145 false (by decide) (by decide +kernel),
    equation_clause hs rel146 false (by decide) (by decide +kernel),
    equation_clause hs rel147 true (by decide) (by decide +kernel),
    equation_clause hs rel148 true (by decide) (by decide +kernel),
    equation_clause hs rel149 true (by decide) (by decide +kernel),
    equation_clause hs rel150 false (by decide) (by decide +kernel),
    equation_clause hs rel151 false (by decide) (by decide +kernel),
    equation_clause hs rel152 false (by decide) (by decide +kernel),
    equation_clause hs rel153 false (by decide) (by decide +kernel),
    equation_clause hs rel154 false (by decide) (by decide +kernel),
    equation_clause hs rel155 true (by decide) (by decide +kernel),
    equation_clause hs rel156 false (by decide) (by decide +kernel),
    equation_clause hs rel157 false (by decide) (by decide +kernel),
    equation_clause hs rel158 false (by decide) (by decide +kernel),
    equation_clause hs rel159 false (by decide) (by decide +kernel),
    equation_clause hs rel160 true (by decide) (by decide +kernel),
    equation_clause hs rel161 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[22, 73, 58],⟨areaIndex (0,2,6),false,(244573/500000)⟩⟩, ⟨.polynomial 1,[21, 64, 54],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩,
    ⟨.polynomial 2,[21, 65, 45],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩, ⟨.polynomial 3,[13, 49, 35],⟨areaIndex (3,5,7),false,(43/100)⟩⟩,
    ⟨.polynomial 4,[12, 47, 29],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩, ⟨.polynomial 5,[84, 50, 81, 66, 24],⟨areaIndex (2,3,1),true,(132727/1000000)⟩⟩,
    ⟨.polynomial 6,[82, 53, 81, 54, 14],⟨areaIndex (0,3,5),true,(8107/62500)⟩⟩, ⟨.polynomial 7,[1, 57, 68, 58, 15],⟨areaIndex (2,3,4),true,(3967/31250)⟩⟩,
    ⟨.polynomial 8,[60, 53, 58, 56, 20],⟨areaIndex (3,5,8),true,(56239/200000)⟩⟩, ⟨.polynomial 9,[83, 67, 82, 68, 31],⟨areaIndex (4,1,6),true,(33507/250000)⟩⟩,
    ⟨.polynomial 10,[2, 43, 67, 59, 21],⟨areaIndex (2,4,9),true,(13839/125000)⟩⟩, ⟨.polynomial 11,[4, 42, 80, 2, 21],⟨areaIndex (0,5,8),true,(73471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(73471/500000)⟩, ⟨areaIndex (2,4,9),true,(13839/125000)⟩, ⟨areaIndex (4,1,6),true,(33507/250000)⟩,
    ⟨areaIndex (3,5,8),true,(56239/200000)⟩, ⟨areaIndex (2,3,4),true,(3967/31250)⟩, ⟨areaIndex (0,3,5),true,(8107/62500)⟩,
    ⟨areaIndex (2,3,1),true,(132727/1000000)⟩, ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (3,5,7),false,(43/100)⟩,
    ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩, ⟨areaIndex (0,2,6),false,(244573/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 12,[81, 53, 0, 54, 30],⟨areaIndex (5,1,8),true,(120881/1000000)⟩⟩, ⟨.polynomial 13,[91, 58, 78, 7, 26],⟨areaIndex (0,3,1),true,(21513/200000)⟩⟩,
    ⟨.polynomial 14,[0, 1, 83, 59, 24],⟨areaIndex (0,1,8),true,(67087/200000)⟩⟩, ⟨.polynomial 15,[63, 55, 60, 57, 27],⟨areaIndex (5,1,8),true,(29497/200000)⟩⟩,
    ⟨.polynomial 16,[67, 42, 62, 55, 11],⟨areaIndex (4,1,7),true,(147343/1000000)⟩⟩, ⟨.polynomial 17,[63, 42, 62, 43, 12],⟨areaIndex (1,7,8),true,(14897/125000)⟩⟩,
    ⟨.polynomial 18,[89, 61, 81, 68, 22],⟨areaIndex (0,3,8),true,(837/2500)⟩⟩, ⟨.polynomial 19,[0, 46, 4, 63, 27],⟨areaIndex (0,6,8),true,(38969/250000)⟩⟩,
    ⟨.polynomial 20,[5, 63, 83, 65, 39],⟨areaIndex (1,8,9),true,(173613/1000000)⟩⟩, ⟨.polynomial 21,[92, 5, 6, 62, 27],⟨areaIndex (0,5,8),true,(183719/1000000)⟩⟩,
    ⟨.polynomial 22,[72, 6, 67, 63, 31],⟨areaIndex (4,1,8),true,(312137/1000000)⟩⟩, ⟨.polynomial 23,[73, 2, 66, 0, 31],⟨areaIndex (4,8,9),true,(6051/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(6051/62500)⟩, ⟨areaIndex (4,1,8),true,(312137/1000000)⟩, ⟨areaIndex (0,5,8),true,(183719/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(173613/1000000)⟩, ⟨areaIndex (0,6,8),true,(38969/250000)⟩, ⟨areaIndex (0,3,8),true,(837/2500)⟩,
    ⟨areaIndex (1,7,8),true,(14897/125000)⟩, ⟨areaIndex (4,1,7),true,(147343/1000000)⟩, ⟨areaIndex (5,1,8),true,(29497/200000)⟩,
    ⟨areaIndex (0,1,8),true,(67087/200000)⟩, ⟨areaIndex (0,3,1),true,(21513/200000)⟩, ⟨areaIndex (5,1,8),true,(120881/1000000)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 24,[74, 47, 67, 59, 28],⟨areaIndex (3,7,8),true,(837/2500)⟩⟩, ⟨.polynomial 25,[70, 55, 69, 9, 34],⟨areaIndex (1,6,8),true,(140517/1000000)⟩⟩,
    ⟨.polynomial 26,[70, 8, 1, 0, 34],⟨areaIndex (6,7,8),true,(100351/1000000)⟩⟩, ⟨.polynomial 27,[97, 80, 90, 16, 31],⟨areaIndex (0,2,9),true,(233827/1000000)⟩⟩,
    ⟨.polynomial 28,[88, 4, 81, 77, 35],⟨areaIndex (2,4,9),true,(113889/1000000)⟩⟩, ⟨.polynomial 29,[0, 52, 82, 63, 33],⟨areaIndex (2,7,9),true,(235733/1000000)⟩⟩,
    ⟨.polynomial 30,[79, 54, 73, 66, 34],⟨areaIndex (3,6,9),true,(279/2500)⟩⟩, ⟨.polynomial 31,[35],⟨areaIndex (0,4,9),true,(147/500)⟩⟩,
    ⟨.polynomial 32,[43],⟨areaIndex (3,4,6),true,(27/250)⟩⟩, ⟨.polynomial 33,[44],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩,
    ⟨.polynomial 34,[38],⟨areaIndex (4,5,9),true,(147/500)⟩⟩, ⟨.polynomial 35,[39],⟨areaIndex (4,7,9),true,(147/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (4,5,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩,
    ⟨areaIndex (3,4,6),true,(27/250)⟩, ⟨areaIndex (0,4,9),true,(147/500)⟩, ⟨areaIndex (3,6,9),true,(279/2500)⟩,
    ⟨areaIndex (2,7,9),true,(235733/1000000)⟩, ⟨areaIndex (2,4,9),true,(113889/1000000)⟩, ⟨areaIndex (0,2,9),true,(233827/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(100351/1000000)⟩, ⟨areaIndex (1,6,8),true,(140517/1000000)⟩, ⟨areaIndex (3,7,8),true,(837/2500)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 36,[55, 99],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩, ⟨.polynomial 37,[5, 100],⟨areaIndex (0,3,9),true,(1161/5000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[32, 97, 93, 41, 40, 39, 38],⟨areaIndex (2,1,9),true,(3511/8000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[101, 97, 93, 42, 41, 40, 39],⟨areaIndex (2,6,9),true,(143727/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,1, true⟩,[52, 46, 43, 42, 41, 40],⟨areaIndex (4,1,9),false,(638831/1000000)⟩⟩, ⟨.polynomial 38,[6, 70],⟨areaIndex (3,5,9),true,(1161/5000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[50, 19, 45, 44, 43, 42],⟨areaIndex (1,8,9),false,(278571/1000000)⟩⟩, ⟨.polynomial 39,[51, 22],⟨areaIndex (4,1,8),false,(34849/50000)⟩⟩,
    ⟨.polynomial 40,[8, 67],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 1,[17, 108, 98],⟨areaIndex (0,2,8),true,(419827/1000000)⟩⟩,
    ⟨.polynomial 2,[8, 109, 89],⟨areaIndex (0,3,8),true,(2091/5000)⟩⟩, ⟨.polynomial 41,[119, 113, 30],⟨areaIndex (0,4,1),true,(333343/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,1),true,(333343/1000000)⟩, ⟨areaIndex (0,3,8),true,(2091/5000)⟩, ⟨areaIndex (0,2,8),true,(419827/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (4,1,8),false,(34849/50000)⟩, ⟨areaIndex (1,8,9),false,(278571/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(1161/5000)⟩, ⟨areaIndex (4,1,9),false,(638831/1000000)⟩, ⟨areaIndex (2,6,9),true,(143727/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(3511/8000)⟩, ⟨areaIndex (0,3,9),true,(1161/5000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.polynomial 42,[121, 28, 85],⟨areaIndex (0,4,8),true,(85469/250000)⟩⟩, ⟨.polynomial 42,[12, 122, 86],⟨areaIndex (0,6,8),false,(392067/1000000)⟩⟩,
    ⟨.polynomial 43,[11, 103, 29],⟨areaIndex (2,1,8),true,(44093/62500)⟩⟩, ⟨.polynomial 44,[11, 104, 75],⟨areaIndex (2,6,8),true,(329727/1000000)⟩⟩,
    ⟨.polynomial 45,[101, 95, 28],⟨areaIndex (3,4,8),true,(4419/15625)⟩⟩, ⟨.polynomial 46,[11, 96, 82],⟨areaIndex (3,5,8),true,(2091/5000)⟩⟩,
    ⟨.polynomial 4,[62, 97, 33],⟨areaIndex (3,1,9),false,(133381/250000)⟩⟩, ⟨.polynomial 47,[101, 10, 81],⟨areaIndex (3,1,9),true,(2091/5000)⟩⟩,
    ⟨.polynomial 47,[1, 102, 82],⟨areaIndex (3,7,9),false,(86881/250000)⟩⟩, ⟨.polynomial 48,[26, 100, 81],⟨areaIndex (3,6,8),true,(186/625)⟩⟩,
    ⟨.polynomial 49,[13, 101, 81],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩, ⟨.polynomial 50,[49, 96, 33],⟨areaIndex (4,1,8),true,(73509/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(73509/200000)⟩, ⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (3,6,8),true,(186/625)⟩,
    ⟨areaIndex (3,7,9),false,(86881/250000)⟩, ⟨areaIndex (3,1,9),true,(2091/5000)⟩, ⟨areaIndex (3,1,9),false,(133381/250000)⟩,
    ⟨areaIndex (3,5,8),true,(2091/5000)⟩, ⟨areaIndex (3,4,8),true,(4419/15625)⟩, ⟨areaIndex (2,6,8),true,(329727/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(44093/62500)⟩, ⟨areaIndex (0,6,8),false,(392067/1000000)⟩, ⟨areaIndex (0,4,8),true,(85469/250000)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 51,[139, 45, 138, 13, 80],⟨areaIndex (0,3,1),true,(59463/500000)⟩⟩, ⟨.polynomial 52,[138, 39, 15, 129, 82],⟨areaIndex (0,7,8),true,(60347/500000)⟩⟩,
    ⟨.polynomial 53,[140, 42, 16, 129, 79],⟨areaIndex (0,2,6),true,(160823/1000000)⟩⟩, ⟨.polynomial 5,[142, 108, 2, 124, 82],⟨areaIndex (2,3,1),true,(137099/1000000)⟩⟩,
    ⟨.polynomial 54,[3, 5, 17, 110, 72],⟨areaIndex (0,3,7),true,(22153/200000)⟩⟩, ⟨.polynomial 9,[17, 123, 138, 124, 87],⟨areaIndex (4,1,6),true,(70757/500000)⟩⟩,
    ⟨.polynomial 55,[108, 30, 31, 49, 25],⟨areaIndex (4,5,7),true,(110609/1000000)⟩⟩, ⟨.polynomial 14,[6, 51, 136, 112, 77],⟨areaIndex (0,1,8),true,(342801/1000000)⟩⟩,
    ⟨.polynomial 56,[4, 50, 17, 114, 76],⟨areaIndex (2,1,7),true,(102419/1000000)⟩⟩, ⟨.polynomial 15,[117, 9, 114, 111, 81],⟨areaIndex (5,1,8),true,(86537/500000)⟩⟩,
    ⟨.polynomial 57,[121, 44, 115, 4, 26],⟨areaIndex (3,1,6),true,(11233/40000)⟩⟩, ⟨.polynomial 58,[0, 50, 15, 45, 79],⟨areaIndex (1,6,9),true,(43/320)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(43/320)⟩, ⟨areaIndex (3,1,6),true,(11233/40000)⟩, ⟨areaIndex (5,1,8),true,(86537/500000)⟩,
    ⟨areaIndex (2,1,7),true,(102419/1000000)⟩, ⟨areaIndex (0,1,8),true,(342801/1000000)⟩, ⟨areaIndex (4,5,7),true,(110609/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(70757/500000)⟩, ⟨areaIndex (0,3,7),true,(22153/200000)⟩, ⟨areaIndex (2,3,1),true,(137099/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(160823/1000000)⟩, ⟨areaIndex (0,7,8),true,(60347/500000)⟩, ⟨areaIndex (0,3,1),true,(59463/500000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 17,[118, 51, 117, 98, 17],⟨areaIndex (1,7,8),true,(30247/200000)⟩⟩, ⟨.polynomial 59,[8, 6, 141, 39, 69],⟨areaIndex (0,4,7),true,(28913/250000)⟩⟩,
    ⟨.polynomial 60,[40, 100, 120, 38, 17],⟨areaIndex (4,1,7),true,(93261/500000)⟩⟩, ⟨.polynomial 61,[41, 48, 16, 113, 80],⟨areaIndex (3,6,7),true,(61687/500000)⟩⟩,
    ⟨.polynomial 18,[27, 119, 139, 23, 95],⟨areaIndex (4,8,9),true,(105353/1000000)⟩⟩, ⟨.polynomial 62,[30, 7, 9, 23, 85],⟨areaIndex (0,5,8),true,(269627/1000000)⟩⟩,
    ⟨.polynomial 63,[0, 121, 141, 24, 97],⟨areaIndex (5,8,9),true,(116001/1000000)⟩⟩, ⟨.polynomial 19,[32, 53, 11, 21, 87],⟨areaIndex (0,6,8),true,(100471/500000)⟩⟩,
    ⟨.polynomial 25,[125, 110, 22, 10, 89],⟨areaIndex (1,6,8),true,(154289/1000000)⟩⟩, ⟨.polynomial 64,[27, 8, 22, 11, 89],⟨areaIndex (5,7,8),true,(169503/1000000)⟩⟩,
    ⟨.polynomial 26,[24, 9, 23, 1, 90],⟨areaIndex (6,7,8),true,(13689/100000)⟩⟩, ⟨.polynomial 65,[55, 132, 51, 143, 80],⟨areaIndex (2,4,9),true,(5373/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5373/40000)⟩, ⟨areaIndex (6,7,8),true,(13689/100000)⟩, ⟨areaIndex (5,7,8),true,(169503/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(154289/1000000)⟩, ⟨areaIndex (0,6,8),true,(100471/500000)⟩, ⟨areaIndex (5,8,9),true,(116001/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(269627/1000000)⟩, ⟨areaIndex (4,8,9),true,(105353/1000000)⟩, ⟨areaIndex (3,6,7),true,(61687/500000)⟩,
    ⟨areaIndex (4,1,7),true,(93261/500000)⟩, ⟨areaIndex (0,4,7),true,(28913/250000)⟩, ⟨areaIndex (1,7,8),true,(30247/200000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 27,[52, 137, 147, 0, 88],⟨areaIndex (0,2,9),true,(51399/200000)⟩⟩, ⟨.polynomial 66,[149, 128, 148, 29, 42],⟨areaIndex (0,3,9),true,(232757/1000000)⟩⟩,
    ⟨.polynomial 66,[150, 129, 149, 30, 83],⟨areaIndex (1,8,9),true,(44357/250000)⟩⟩, ⟨.polynomial 67,[151, 111, 150, 15, 44],⟨areaIndex (0,6,9),true,(138003/1000000)⟩⟩,
    ⟨.polynomial 68,[148, 52, 58, 137, 31],⟨areaIndex (2,4,9),true,(443/3125)⟩⟩, ⟨.polynomial 29,[0, 112, 142, 53, 93],⟨areaIndex (2,7,9),true,(16341/62500)⟩⟩,
    ⟨.polynomial 69,[139, 11, 133, 55, 94],⟨areaIndex (3,5,9),true,(123/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[26, 17, 29, 94, 93, 92, 91],⟨areaIndex (0,7,9),true,(22961/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[28, 151, 41, 95, 94, 93, 92],⟨areaIndex (2,1,9),true,(110999/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[155, 151, 41, 96, 95, 94, 93],⟨areaIndex (2,6,9),true,(157561/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,1, true⟩,[106, 50, 97, 96, 95, 94],⟨areaIndex (4,1,9),false,(314453/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[103, 35, 98, 97, 96, 95],⟨areaIndex (1,8,9),false,(263459/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(263459/1000000)⟩, ⟨areaIndex (4,1,9),false,(314453/500000)⟩, ⟨areaIndex (2,6,9),true,(157561/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(110999/250000)⟩, ⟨areaIndex (0,7,9),true,(22961/200000)⟩, ⟨areaIndex (3,5,9),true,(123/500)⟩,
    ⟨areaIndex (2,7,9),true,(16341/62500)⟩, ⟨areaIndex (2,4,9),true,(443/3125)⟩, ⟨areaIndex (0,6,9),true,(138003/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(44357/250000)⟩, ⟨areaIndex (0,3,9),true,(232757/1000000)⟩, ⟨areaIndex (0,2,9),true,(51399/200000)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 39,[104, 9],⟨areaIndex (4,1,8),false,(42687/62500)⟩⟩, ⟨.polynomial 0,[34, 170, 155],⟨areaIndex (0,2,4),true,(346823/1000000)⟩⟩,
    ⟨.polynomial 1,[13, 161, 151],⟨areaIndex (0,2,8),true,(88599/200000)⟩⟩, ⟨.polynomial 2,[13, 162, 142],⟨areaIndex (0,3,8),true,(418757/1000000)⟩⟩,
    ⟨.polynomial 41,[26, 166, 25],⟨areaIndex (0,4,1),true,(197587/500000)⟩⟩, ⟨.polynomial 42,[174, 21, 138],⟨areaIndex (0,4,8),true,(193471/500000)⟩⟩,
    ⟨.polynomial 42,[65, 175, 22],⟨areaIndex (4,6,8),false,(2273/8000)⟩⟩, ⟨.polynomial 70,[176, 15, 139],⟨areaIndex (0,4,9),true,(324003/1000000)⟩⟩,
    ⟨.polynomial 71,[170, 42, 31],⟨areaIndex (0,1,8),true,(364929/1000000)⟩⟩, ⟨.polynomial 71,[122, 171, 32],⟨areaIndex (0,7,8),false,(574231/1000000)⟩⟩,
    ⟨.polynomial 72,[172, 14, 132],⟨areaIndex (0,1,9),true,(60161/200000)⟩⟩, ⟨.polynomial 73,[18, 160, 30],⟨areaIndex (2,4,8),true,(340113/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(340113/1000000)⟩, ⟨areaIndex (0,1,9),true,(60161/200000)⟩, ⟨areaIndex (0,7,8),false,(574231/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(364929/1000000)⟩, ⟨areaIndex (0,4,9),true,(324003/1000000)⟩, ⟨areaIndex (4,6,8),false,(2273/8000)⟩,
    ⟨areaIndex (0,4,8),true,(193471/500000)⟩, ⟨areaIndex (0,4,1),true,(197587/500000)⟩, ⟨areaIndex (0,3,8),true,(418757/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(88599/200000)⟩, ⟨areaIndex (0,2,4),true,(346823/1000000)⟩, ⟨areaIndex (4,1,8),false,(42687/62500)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 74,[164, 39, 140],⟨areaIndex (2,5,1),true,(288419/1000000)⟩⟩, ⟨.polynomial 43,[16, 162, 22],⟨areaIndex (2,1,8),true,(89303/125000)⟩⟩,
    ⟨.polynomial 75,[41, 20, 136],⟨areaIndex (2,1,9),true,(731/1600)⟩⟩, ⟨.polynomial 44,[17, 164, 135],⟨areaIndex (2,6,8),true,(343561/1000000)⟩⟩,
    ⟨.polynomial 76,[22, 165, 135],⟨areaIndex (2,7,8),true,(13983/31250)⟩⟩, ⟨.polynomial 46,[22, 156, 34],⟨areaIndex (3,5,8),true,(455001/1000000)⟩⟩,
    ⟨.polynomial 77,[160, 38, 142],⟨areaIndex (3,1,6),true,(154687/500000)⟩⟩, ⟨.polynomial 78,[123, 161, 42],⟨areaIndex (3,7,8),false,(277951/500000)⟩⟩,
    ⟨.polynomial 4,[124, 159, 29],⟨areaIndex (3,1,9),false,(529709/1000000)⟩⟩, ⟨.polynomial 47,[0, 163, 143],⟨areaIndex (3,7,9),false,(343709/1000000)⟩⟩,
    ⟨.polynomial 50,[52, 155, 37],⟨areaIndex (4,1,8),true,(388803/1000000)⟩⟩, ⟨.polynomial 51,[198, 14, 197, 19, 139],⟨areaIndex (0,3,1),true,(30917/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(30917/250000)⟩, ⟨areaIndex (4,1,8),true,(388803/1000000)⟩, ⟨areaIndex (3,7,9),false,(343709/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(529709/1000000)⟩, ⟨areaIndex (3,7,8),false,(277951/500000)⟩, ⟨areaIndex (3,1,6),true,(154687/500000)⟩,
    ⟨areaIndex (3,5,8),true,(455001/1000000)⟩, ⟨areaIndex (2,7,8),true,(13983/31250)⟩, ⟨areaIndex (2,6,8),true,(343561/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(731/1600)⟩, ⟨areaIndex (2,1,8),true,(89303/125000)⟩, ⟨areaIndex (2,5,1),true,(288419/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 79,[22, 40, 21, 193, 83],⟨areaIndex (0,2,6),true,(47957/250000)⟩⟩, ⟨.polynomial 52,[198, 43, 22, 189, 142],⟨areaIndex (0,7,8),true,(142507/1000000)⟩⟩,
    ⟨.polynomial 5,[201, 167, 2, 183, 141],⟨areaIndex (2,3,1),true,(137899/1000000)⟩⟩, ⟨.polynomial 54,[3, 64, 23, 169, 131],⟨areaIndex (0,3,7),true,(28327/250000)⟩⟩,
    ⟨.polynomial 9,[23, 182, 197, 183, 146],⟨areaIndex (4,1,6),true,(150031/1000000)⟩⟩, ⟨.polynomial 55,[167, 89, 90, 50, 30],⟨areaIndex (4,5,7),true,(13067/100000)⟩⟩,
    ⟨.polynomial 56,[3, 53, 16, 172, 134],⟨areaIndex (2,1,7),true,(54551/500000)⟩⟩, ⟨.polynomial 80,[18, 8, 17, 169, 143],⟨areaIndex (5,1,8),true,(90159/500000)⟩⟩,
    ⟨.polynomial 58,[13, 41, 72, 47, 136],⟨areaIndex (1,6,9),true,(149243/1000000)⟩⟩, ⟨.polynomial 17,[175, 42, 174, 155, 12],⟨areaIndex (1,7,8),true,(76497/500000)⟩⟩,
    ⟨.polynomial 81,[203, 18, 50, 188, 129],⟨areaIndex (4,6,8),true,(25881/250000)⟩⟩, ⟨.polynomial 82,[98, 48, 73, 169, 28],⟨areaIndex (3,6,7),true,(37361/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(37361/250000)⟩, ⟨areaIndex (4,6,8),true,(25881/250000)⟩, ⟨areaIndex (1,7,8),true,(76497/500000)⟩,
    ⟨areaIndex (1,6,9),true,(149243/1000000)⟩, ⟨areaIndex (5,1,8),true,(90159/500000)⟩, ⟨areaIndex (2,1,7),true,(54551/500000)⟩,
    ⟨areaIndex (4,5,7),true,(13067/100000)⟩, ⟨areaIndex (4,1,6),true,(150031/1000000)⟩, ⟨areaIndex (0,3,7),true,(28327/250000)⟩,
    ⟨areaIndex (2,3,1),true,(137899/1000000)⟩, ⟨areaIndex (0,7,8),true,(142507/1000000)⟩, ⟨areaIndex (0,2,6),true,(47957/250000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 83,[209, 50, 200, 19, 26],⟨areaIndex (2,5,7),true,(1249/12500)⟩⟩, ⟨.polynomial 59,[9, 7, 201, 99, 129],⟨areaIndex (0,4,7),true,(15199/125000)⟩⟩,
    ⟨.polynomial 60,[100, 160, 180, 98, 16],⟨areaIndex (4,1,7),true,(11787/62500)⟩⟩, ⟨.polynomial 84,[33, 188, 198, 27, 155],⟨areaIndex (4,8,9),true,(28683/250000)⟩⟩,
    ⟨.polynomial 62,[36, 8, 31, 22, 144],⟨areaIndex (0,5,8),true,(301889/1000000)⟩⟩, ⟨.polynomial 63,[0, 180, 200, 23, 156],⟨areaIndex (5,8,9),true,(127649/1000000)⟩⟩,
    ⟨.polynomial 19,[38, 57, 33, 80, 146],⟨areaIndex (0,6,8),true,(108239/500000)⟩⟩, ⟨.polynomial 85,[89, 23, 39, 56, 81],⟨areaIndex (0,7,8),false,(269871/500000)⟩⟩,
    ⟨.polynomial 86,[18, 183, 203, 81, 159],⟨areaIndex (7,8,9),true,(47281/500000)⟩⟩, ⟨.polynomial 25,[186, 171, 83, 13, 150],⟨areaIndex (1,6,8),true,(31431/200000)⟩⟩,
    ⟨.polynomial 64,[28, 12, 83, 14, 150],⟨areaIndex (5,7,8),true,(36249/200000)⟩⟩, ⟨.polynomial 26,[85, 13, 84, 1, 151],⟨areaIndex (6,7,8),true,(69521/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(69521/500000)⟩, ⟨areaIndex (5,7,8),true,(36249/200000)⟩, ⟨areaIndex (1,6,8),true,(31431/200000)⟩,
    ⟨areaIndex (7,8,9),true,(47281/500000)⟩, ⟨areaIndex (0,7,8),false,(269871/500000)⟩, ⟨areaIndex (0,6,8),true,(108239/500000)⟩,
    ⟨areaIndex (5,8,9),true,(127649/1000000)⟩, ⟨areaIndex (0,5,8),true,(301889/1000000)⟩, ⟨areaIndex (4,8,9),true,(28683/250000)⟩,
    ⟨areaIndex (4,1,7),true,(11787/62500)⟩, ⟨areaIndex (0,4,7),true,(15199/125000)⟩, ⟨areaIndex (2,5,7),true,(1249/12500)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.polynomial 65,[59, 193, 40, 204, 141],⟨areaIndex (2,4,9),true,(9241/62500)⟩⟩, ⟨.polynomial 27,[41, 198, 208, 0, 149],⟨areaIndex (0,2,9),true,(56623/200000)⟩⟩,
    ⟨.polynomial 66,[39, 189, 209, 90, 50],⟨areaIndex (0,3,9),true,(50761/200000)⟩⟩, ⟨.polynomial 66,[40, 190, 210, 91, 144],⟨areaIndex (1,8,9),true,(182977/1000000)⟩⟩,
    ⟨.polynomial 67,[41, 172, 211, 19, 52],⟨areaIndex (0,6,9),true,(31773/200000)⟩⟩, ⟨.polynomial 68,[209, 113, 59, 198, 31],⟨areaIndex (2,4,9),true,(75147/500000)⟩⟩,
    ⟨.polynomial 29,[0, 9, 203, 114, 154],⟨areaIndex (2,7,9),true,(26809/100000)⟩⟩, ⟨.polynomial 69,[200, 13, 194, 116, 155],⟨areaIndex (3,5,9),true,(252989/1000000)⟩⟩,
    ⟨.polynomial 87,[201, 11, 195, 116, 156],⟨areaIndex (3,7,9),true,(233137/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[29, 19, 31, 156, 155, 154, 153],⟨areaIndex (0,7,9),true,(12353/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[216, 212, 42, 157, 156, 155, 154],⟨areaIndex (2,6,9),true,(80667/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, true⟩,[167, 58, 158, 157, 156, 155],⟨areaIndex (4,1,9),false,(625091/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,1,9),false,(625091/1000000)⟩, ⟨areaIndex (2,6,9),true,(80667/500000)⟩, ⟨areaIndex (0,7,9),true,(12353/100000)⟩,
    ⟨areaIndex (3,7,9),true,(233137/1000000)⟩, ⟨areaIndex (3,5,9),true,(252989/1000000)⟩, ⟨areaIndex (2,7,9),true,(26809/100000)⟩,
    ⟨areaIndex (2,4,9),true,(75147/500000)⟩, ⟨areaIndex (0,6,9),true,(31773/200000)⟩, ⟨areaIndex (1,8,9),true,(182977/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(50761/200000)⟩, ⟨areaIndex (0,2,9),true,(56623/200000)⟩, ⟨areaIndex (2,4,9),true,(9241/62500)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[164, 37, 159, 158, 157, 156],⟨areaIndex (1,8,9),false,(128831/500000)⟩⟩, ⟨.polynomial 39,[165, 9],⟨areaIndex (4,1,8),false,(331323/500000)⟩⟩,
    ⟨.polynomial 88,[42, 17],⟨areaIndex (4,7,8),false,(9059/15625)⟩⟩, ⟨.polynomial 0,[38, 232, 217],⟨areaIndex (0,2,4),true,(94457/250000)⟩⟩,
    ⟨.polynomial 1,[14, 223, 213],⟨areaIndex (0,2,8),true,(93823/200000)⟩⟩, ⟨.polynomial 2,[14, 224, 204],⟨areaIndex (0,3,8),true,(87961/200000)⟩⟩,
    ⟨.polynomial 41,[28, 228, 27],⟨areaIndex (0,4,1),true,(25199/62500)⟩⟩, ⟨.polynomial 42,[236, 24, 32],⟨areaIndex (0,4,8),true,(206501/500000)⟩⟩,
    ⟨.polynomial 42,[127, 237, 33],⟨areaIndex (0,6,8),false,(381543/1000000)⟩⟩, ⟨.polynomial 70,[238, 16, 201],⟨areaIndex (0,4,9),true,(68973/200000)⟩⟩,
    ⟨.polynomial 71,[232, 44, 36],⟨areaIndex (0,1,8),true,(388501/1000000)⟩⟩, ⟨.polynomial 72,[233, 13, 193],⟨areaIndex (0,1,9),true,(30953/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(30953/100000)⟩, ⟨areaIndex (0,1,8),true,(388501/1000000)⟩, ⟨areaIndex (0,4,9),true,(68973/200000)⟩,
    ⟨areaIndex (0,6,8),false,(381543/1000000)⟩, ⟨areaIndex (0,4,8),true,(206501/500000)⟩, ⟨areaIndex (0,4,1),true,(25199/62500)⟩,
    ⟨areaIndex (0,3,8),true,(87961/200000)⟩, ⟨areaIndex (0,2,8),true,(93823/200000)⟩, ⟨areaIndex (0,2,4),true,(94457/250000)⟩,
    ⟨areaIndex (4,7,8),false,(9059/15625)⟩, ⟨areaIndex (4,1,8),false,(331323/500000)⟩, ⟨areaIndex (1,8,9),false,(128831/500000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 73,[18, 221, 32],⟨areaIndex (2,4,8),true,(179013/500000)⟩⟩, ⟨.polynomial 74,[36, 42, 201],⟨areaIndex (2,5,1),true,(151011/500000)⟩⟩,
    ⟨.polynomial 43,[59, 223, 22],⟨areaIndex (2,1,8),true,(183213/250000)⟩⟩, ⟨.polynomial 75,[44, 20, 197],⟨areaIndex (2,1,9),true,(29387/62500)⟩⟩,
    ⟨.polynomial 44,[17, 225, 196],⟨areaIndex (2,6,8),true,(173667/500000)⟩⟩, ⟨.polynomial 76,[22, 226, 32],⟨areaIndex (2,7,8),true,(113913/250000)⟩⟩,
    ⟨.polynomial 46,[22, 217, 36],⟨areaIndex (3,5,8),true,(236819/500000)⟩⟩, ⟨.polynomial 77,[221, 43, 203],⟨areaIndex (3,1,6),true,(83861/250000)⟩⟩,
    ⟨.polynomial 78,[184, 222, 46],⟨areaIndex (3,7,8),false,(554143/1000000)⟩⟩, ⟨.polynomial 4,[121, 220, 29],⟨areaIndex (3,1,8),true,(694177/1000000)⟩⟩,
    ⟨.polynomial 4,[186, 221, 30],⟨areaIndex (3,1,9),false,(1638/3125)⟩⟩, ⟨.polynomial 47,[225, 26, 205],⟨areaIndex (3,1,9),true,(419137/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(419137/1000000)⟩, ⟨areaIndex (3,1,9),false,(1638/3125)⟩, ⟨areaIndex (3,1,8),true,(694177/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(554143/1000000)⟩, ⟨areaIndex (3,1,6),true,(83861/250000)⟩, ⟨areaIndex (3,5,8),true,(236819/500000)⟩,
    ⟨areaIndex (2,7,8),true,(113913/250000)⟩, ⟨areaIndex (2,6,8),true,(173667/500000)⟩, ⟨areaIndex (2,1,9),true,(29387/62500)⟩,
    ⟨areaIndex (2,1,8),true,(183213/250000)⟩, ⟨areaIndex (2,5,1),true,(151011/500000)⟩, ⟨areaIndex (2,4,8),true,(179013/500000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 49,[27, 223, 39],⟨areaIndex (3,7,8),true,(420699/1000000)⟩⟩, ⟨.polynomial 50,[56, 50, 39],⟨areaIndex (4,1,8),true,(41071/100000)⟩⟩,
    ⟨.polynomial 89,[57, 218, 53],⟨areaIndex (4,1,9),true,(196137/500000)⟩⟩, ⟨.polynomial 90,[221, 52, 39],⟨areaIndex (4,7,8),true,(167783/500000)⟩⟩,
    ⟨.polynomial 51,[263, 17, 262, 22, 204],⟨areaIndex (0,3,1),true,(13071/100000)⟩⟩, ⟨.polynomial 79,[25, 46, 24, 258, 148],⟨areaIndex (0,2,6),true,(108481/500000)⟩⟩,
    ⟨.polynomial 52,[263, 49, 25, 254, 207],⟨areaIndex (0,7,8),true,(77091/500000)⟩⟩, ⟨.polynomial 91,[265, 13, 26, 60, 200],⟨areaIndex (0,2,7),true,(99077/1000000)⟩⟩,
    ⟨.polynomial 92,[267, 8, 3, 248, 185],⟨areaIndex (2,3,1),true,(139929/1000000)⟩⟩, ⟨.polynomial 54,[4, 8, 27, 235, 197],⟨areaIndex (0,3,7),true,(119843/1000000)⟩⟩,
    ⟨.polynomial 93,[200, 13, 15, 236, 12],⟨areaIndex (3,5,7),false,(428283/1000000)⟩⟩, ⟨.polynomial 9,[28, 249, 264, 250, 213],⟨areaIndex (4,1,6),true,(75567/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(75567/500000)⟩, ⟨areaIndex (3,5,7),false,(428283/1000000)⟩, ⟨areaIndex (0,3,7),true,(119843/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(139929/1000000)⟩, ⟨areaIndex (0,2,7),true,(99077/1000000)⟩, ⟨areaIndex (0,7,8),true,(77091/500000)⟩,
    ⟨areaIndex (0,2,6),true,(108481/500000)⟩, ⟨areaIndex (0,3,1),true,(13071/100000)⟩, ⟨areaIndex (4,7,8),true,(167783/500000)⟩,
    ⟨areaIndex (4,1,9),true,(196137/500000)⟩, ⟨areaIndex (4,1,8),true,(41071/100000)⟩, ⟨areaIndex (3,7,8),true,(420699/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.polynomial 94,[29, 157, 26, 234, 36],⟨areaIndex (0,4,5),true,(120469/500000)⟩⟩, ⟨.polynomial 55,[235, 157, 158, 58, 37],⟨areaIndex (4,5,7),true,(132441/1000000)⟩⟩,
    ⟨.polynomial 56,[5, 64, 23, 240, 202],⟨areaIndex (2,1,7),true,(22387/200000)⟩⟩, ⟨.polynomial 80,[25, 13, 24, 237, 211],⟨areaIndex (5,1,8),true,(19407/100000)⟩⟩,
    ⟨.polynomial 16,[247, 222, 242, 13, 17],⟨areaIndex (4,1,7),true,(96367/500000)⟩⟩, ⟨.polynomial 58,[21, 49, 17, 55, 205],⟨areaIndex (1,6,9),true,(19879/125000)⟩⟩,
    ⟨.polynomial 17,[244, 50, 20, 224, 19],⟨areaIndex (1,7,8),true,(15563/100000)⟩⟩, ⟨.polynomial 81,[272, 26, 60, 257, 198],⟨areaIndex (4,6,8),true,(26799/250000)⟩⟩,
    ⟨.polynomial 83,[12, 57, 268, 26, 60],⟨areaIndex (2,5,7),true,(5589/50000)⟩⟩, ⟨.polynomial 59,[11, 7, 269, 167, 10],⟨areaIndex (0,4,7),true,(124569/1000000)⟩⟩,
    ⟨.polynomial 61,[168, 58, 21, 240, 43],⟨areaIndex (3,6,7),true,(16413/100000)⟩⟩, ⟨.polynomial 84,[39, 256, 266, 34, 223],⟨areaIndex (4,8,9),true,(121671/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(121671/1000000)⟩, ⟨areaIndex (3,6,7),true,(16413/100000)⟩, ⟨areaIndex (0,4,7),true,(124569/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(5589/50000)⟩, ⟨areaIndex (4,6,8),true,(26799/250000)⟩, ⟨areaIndex (1,7,8),true,(15563/100000)⟩,
    ⟨areaIndex (1,6,9),true,(19879/125000)⟩, ⟨areaIndex (4,1,7),true,(96367/500000)⟩, ⟨areaIndex (5,1,8),true,(19407/100000)⟩,
    ⟨areaIndex (2,1,7),true,(22387/200000)⟩, ⟨areaIndex (4,5,7),true,(132441/1000000)⟩, ⟨areaIndex (0,4,5),true,(120469/500000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 62,[42, 8, 37, 29, 212],⟨areaIndex (0,5,8),true,(84161/250000)⟩⟩, ⟨.polynomial 63,[0, 248, 268, 30, 224],⟨areaIndex (5,8,9),true,(136653/1000000)⟩⟩,
    ⟨.polynomial 19,[44, 64, 39, 148, 214],⟨areaIndex (0,6,8),true,(230879/1000000)⟩⟩, ⟨.polynomial 85,[42, 30, 45, 63, 149],⟨areaIndex (0,7,8),false,(504967/1000000)⟩⟩,
    ⟨.polynomial 86,[21, 251, 271, 27, 227],⟨areaIndex (7,8,9),true,(96953/1000000)⟩⟩, ⟨.polynomial 25,[31, 239, 151, 13, 218],⟨areaIndex (1,6,8),true,(81309/500000)⟩⟩,
    ⟨.polynomial 64,[35, 11, 29, 14, 218],⟨areaIndex (5,7,8),true,(194163/1000000)⟩⟩, ⟨.polynomial 26,[153, 12, 30, 1, 219],⟨areaIndex (6,7,8),true,(71693/500000)⟩⟩,
    ⟨.polynomial 65,[66, 261, 46, 272, 209],⟨areaIndex (2,4,9),true,(159813/1000000)⟩⟩, ⟨.polynomial 27,[47, 266, 276, 0, 217],⟨areaIndex (0,2,9),true,(151403/500000)⟩⟩,
    ⟨.polynomial 27,[212, 218, 277, 1, 267],⟨areaIndex (0,4,9),false,(512417/1000000)⟩⟩, ⟨.polynomial 66,[47, 258, 278, 35, 212],⟨areaIndex (1,8,9),true,(46359/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(46359/250000)⟩, ⟨areaIndex (0,4,9),false,(512417/1000000)⟩, ⟨areaIndex (0,2,9),true,(151403/500000)⟩,
    ⟨areaIndex (2,4,9),true,(159813/1000000)⟩, ⟨areaIndex (6,7,8),true,(71693/500000)⟩, ⟨areaIndex (5,7,8),true,(194163/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(81309/500000)⟩, ⟨areaIndex (7,8,9),true,(96953/1000000)⟩, ⟨areaIndex (0,7,8),false,(504967/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(230879/1000000)⟩, ⟨areaIndex (5,8,9),true,(136653/1000000)⟩, ⟨areaIndex (0,5,8),true,(84161/250000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 67,[48, 240, 279, 18, 59],⟨areaIndex (0,6,9),true,(169121/1000000)⟩⟩, ⟨.polynomial 29,[4, 8, 270, 181, 221],⟨areaIndex (2,7,9),true,(276363/1000000)⟩⟩,
    ⟨.polynomial 69,[267, 12, 261, 183, 222],⟨areaIndex (3,5,9),true,(258391/1000000)⟩⟩, ⟨.polynomial 87,[268, 10, 262, 183, 223],⟨areaIndex (3,7,9),true,(234571/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[30, 18, 33, 223, 222, 221, 220],⟨areaIndex (0,7,9),true,(130497/1000000)⟩⟩, ⟨.polynomial 36,[57, 284],⟨areaIndex (0,3,8),true,(452401/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[284, 280, 49, 225, 224, 223, 222],⟨areaIndex (2,6,9),true,(162363/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,1, true⟩,[235, 65, 226, 225, 224, 223],⟨areaIndex (4,1,9),false,(309771/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[232, 42, 227, 226, 225, 224],⟨areaIndex (1,8,9),false,(251687/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 7,8, false⟩,[48, 41, 228, 227, 226, 225],⟨areaIndex (7,8,9),false,(80183/500000)⟩⟩,
    ⟨.polynomial 88,[49, 17],⟨areaIndex (4,7,8),false,(284039/500000)⟩⟩, ⟨.polynomial 0,[41, 300, 285],⟨areaIndex (0,2,4),true,(201481/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(201481/500000)⟩, ⟨areaIndex (4,7,8),false,(284039/500000)⟩, ⟨areaIndex (7,8,9),false,(80183/500000)⟩,
    ⟨areaIndex (1,8,9),false,(251687/1000000)⟩, ⟨areaIndex (4,1,9),false,(309771/500000)⟩, ⟨areaIndex (2,6,9),true,(162363/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(452401/1000000)⟩, ⟨areaIndex (0,7,9),true,(130497/1000000)⟩, ⟨areaIndex (3,7,9),true,(234571/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(258391/1000000)⟩, ⟨areaIndex (2,7,9),true,(276363/1000000)⟩, ⟨areaIndex (0,6,9),true,(169121/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 1,[14, 291, 281],⟨areaIndex (0,2,8),true,(244403/500000)⟩⟩, ⟨.polynomial 41,[27, 295, 32],⟨areaIndex (0,4,1),true,(410303/1000000)⟩⟩,
    ⟨.polynomial 42,[303, 23, 30],⟨areaIndex (0,4,8),true,(17243/40000)⟩⟩, ⟨.polynomial 70,[304, 14, 267],⟨areaIndex (0,4,9),true,(355121/1000000)⟩⟩,
    ⟨.polynomial 71,[298, 45, 33],⟨areaIndex (0,1,8),true,(100703/250000)⟩⟩, ⟨.polynomial 72,[299, 12, 259],⟨areaIndex (0,1,9),true,(316497/1000000)⟩⟩,
    ⟨.polynomial 73,[21, 287, 30],⟨areaIndex (2,4,8),true,(93621/250000)⟩⟩, ⟨.polynomial 74,[34, 40, 267],⟨areaIndex (2,5,1),true,(63343/200000)⟩⟩,
    ⟨.polynomial 43,[64, 289, 20],⟨areaIndex (2,1,8),true,(187157/250000)⟩⟩, ⟨.polynomial 75,[42, 19, 263],⟨areaIndex (2,1,9),true,(240649/500000)⟩⟩,
    ⟨.polynomial 44,[15, 291, 262],⟨areaIndex (2,6,8),true,(348363/1000000)⟩⟩, ⟨.polynomial 76,[21, 292, 30],⟨areaIndex (2,7,8),true,(116579/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(116579/250000)⟩, ⟨areaIndex (2,6,8),true,(348363/1000000)⟩, ⟨areaIndex (2,1,9),true,(240649/500000)⟩,
    ⟨areaIndex (2,1,8),true,(187157/250000)⟩, ⟨areaIndex (2,5,1),true,(63343/200000)⟩, ⟨areaIndex (2,4,8),true,(93621/250000)⟩,
    ⟨areaIndex (0,1,9),true,(316497/1000000)⟩, ⟨areaIndex (0,1,8),true,(100703/250000)⟩, ⟨areaIndex (0,4,9),true,(355121/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(17243/40000)⟩, ⟨areaIndex (0,4,1),true,(410303/1000000)⟩, ⟨areaIndex (0,2,8),true,(244403/500000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 46,[21, 283, 34],⟨areaIndex (3,5,8),true,(122011/250000)⟩⟩, ⟨.polynomial 77,[287, 38, 269],⟨areaIndex (3,1,6),true,(35013/100000)⟩⟩,
    ⟨.polynomial 78,[250, 288, 43],⟨areaIndex (3,7,8),false,(551507/1000000)⟩⟩, ⟨.polynomial 4,[63, 286, 27],⟨areaIndex (3,1,8),true,(697573/1000000)⟩⟩,
    ⟨.polynomial 4,[252, 287, 28],⟨areaIndex (3,1,9),false,(521701/1000000)⟩⟩, ⟨.polynomial 47,[291, 25, 271],⟨areaIndex (3,1,9),true,(420571/1000000)⟩⟩,
    ⟨.polynomial 49,[26, 289, 37],⟨areaIndex (3,7,8),true,(106131/250000)⟩⟩, ⟨.polynomial 50,[55, 47, 37],⟨areaIndex (4,1,8),true,(105237/250000)⟩⟩,
    ⟨.polynomial 89,[56, 284, 50],⟨areaIndex (4,1,9),true,(201583/500000)⟩⟩, ⟨.polynomial 90,[287, 49, 37],⟨areaIndex (4,7,8),true,(171791/500000)⟩⟩,
    ⟨.polynomial 51,[329, 17, 328, 28, 270],⟨areaIndex (0,3,1),true,(33739/250000)⟩⟩, ⟨.polynomial 95,[23, 319, 63, 58, 272],⟨areaIndex (0,4,7),true,(131913/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(131913/1000000)⟩, ⟨areaIndex (0,3,1),true,(33739/250000)⟩, ⟨areaIndex (4,7,8),true,(171791/500000)⟩,
    ⟨areaIndex (4,1,9),true,(201583/500000)⟩, ⟨areaIndex (4,1,8),true,(105237/250000)⟩, ⟨areaIndex (3,7,8),true,(106131/250000)⟩,
    ⟨areaIndex (3,1,9),true,(420571/1000000)⟩, ⟨areaIndex (3,1,9),false,(521701/1000000)⟩, ⟨areaIndex (3,1,8),true,(697573/1000000)⟩,
    ⟨areaIndex (3,7,8),false,(551507/1000000)⟩, ⟨areaIndex (3,1,6),true,(35013/100000)⟩, ⟨areaIndex (3,5,8),true,(122011/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 79,[24, 45, 23, 325, 215],⟨areaIndex (0,2,6),true,(239581/1000000)⟩⟩, ⟨.polynomial 52,[65, 48, 24, 321, 274],⟨areaIndex (0,7,8),true,(169469/1000000)⟩⟩,
    ⟨.polynomial 91,[332, 14, 25, 59, 267],⟨areaIndex (0,2,7),true,(25967/250000)⟩⟩, ⟨.polynomial 92,[334, 9, 4, 315, 252],⟨areaIndex (2,3,1),true,(70687/500000)⟩⟩,
    ⟨.polynomial 96,[5, 198, 34, 14, 264],⟨areaIndex (0,3,6),true,(1551/6250)⟩⟩, ⟨.polynomial 54,[6, 10, 35, 303, 265],⟨areaIndex (0,3,7),true,(24837/200000)⟩⟩,
    ⟨.polynomial 97,[2, 200, 319, 16, 266],⟨areaIndex (2,3,6),true,(93277/1000000)⟩⟩, ⟨.polynomial 9,[29, 317, 332, 318, 281],⟨areaIndex (4,1,6),true,(30423/200000)⟩⟩,
    ⟨.polynomial 98,[333, 25, 29, 318, 282],⟨areaIndex (4,6,8),true,(27741/250000)⟩⟩, ⟨.polynomial 94,[31, 226, 29, 303, 37],⟨areaIndex (0,4,5),true,(124007/500000)⟩⟩,
    ⟨.polynomial 99,[0, 298, 335, 227, 47],⟨areaIndex (4,5,6),true,(98371/1000000)⟩⟩, ⟨.polynomial 56,[7, 64, 26, 309, 271],⟨areaIndex (2,1,7),true,(114511/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,1,7),true,(114511/1000000)⟩, ⟨areaIndex (4,5,6),true,(98371/1000000)⟩, ⟨areaIndex (0,4,5),true,(124007/500000)⟩,
    ⟨areaIndex (4,6,8),true,(27741/250000)⟩, ⟨areaIndex (4,1,6),true,(30423/200000)⟩, ⟨areaIndex (2,3,6),true,(93277/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(24837/200000)⟩, ⟨areaIndex (0,3,6),true,(1551/6250)⟩, ⟨areaIndex (2,3,1),true,(70687/500000)⟩,
    ⟨areaIndex (0,2,7),true,(25967/250000)⟩, ⟨areaIndex (0,7,8),true,(169469/1000000)⟩, ⟨areaIndex (0,2,6),true,(239581/1000000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 80,[28, 16, 27, 306, 280],⟨areaIndex (5,1,8),true,(204919/1000000)⟩⟩, ⟨.polynomial 16,[316, 291, 311, 16, 20],⟨areaIndex (4,1,7),true,(3056/15625)⟩⟩,
    ⟨.polynomial 58,[24, 50, 20, 56, 274],⟨areaIndex (1,6,9),true,(8331/50000)⟩⟩, ⟨.polynomial 17,[313, 51, 23, 293, 22],⟨areaIndex (1,7,8),true,(157407/1000000)⟩⟩,
    ⟨.polynomial 83,[13, 57, 336, 28, 60],⟨areaIndex (2,5,7),true,(125819/1000000)⟩⟩, ⟨.polynomial 61,[235, 57, 22, 307, 42],⟨areaIndex (3,6,7),true,(85609/500000)⟩⟩,
    ⟨.polynomial 84,[39, 323, 333, 35, 290],⟨areaIndex (4,8,9),true,(1589/12500)⟩⟩, ⟨.polynomial 100,[17, 324, 334, 31, 291],⟨areaIndex (7,8,9),true,(100329/1000000)⟩⟩,
    ⟨.polynomial 62,[50, 7, 39, 31, 280],⟨areaIndex (0,5,8),true,(361557/1000000)⟩⟩, ⟨.polynomial 63,[0, 316, 336, 32, 292],⟨areaIndex (5,8,9),true,(35821/250000)⟩⟩,
    ⟨.polynomial 19,[52, 64, 41, 216, 282],⟨areaIndex (0,6,8),true,(48353/200000)⟩⟩, ⟨.polynomial 101,[238, 49, 338, 25, 4],⟨areaIndex (0,7,8),false,(477889/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(477889/1000000)⟩, ⟨areaIndex (0,6,8),true,(48353/200000)⟩, ⟨areaIndex (5,8,9),true,(35821/250000)⟩,
    ⟨areaIndex (0,5,8),true,(361557/1000000)⟩, ⟨areaIndex (7,8,9),true,(100329/1000000)⟩, ⟨areaIndex (4,8,9),true,(1589/12500)⟩,
    ⟨areaIndex (3,6,7),true,(85609/500000)⟩, ⟨areaIndex (2,5,7),true,(125819/1000000)⟩, ⟨areaIndex (1,7,8),true,(157407/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(8331/50000)⟩, ⟨areaIndex (4,1,7),true,(3056/15625)⟩, ⟨areaIndex (5,1,8),true,(204919/1000000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 25,[32, 306, 218, 11, 285],⟨areaIndex (1,6,8),true,(16733/100000)⟩⟩, ⟨.polynomial 64,[36, 9, 30, 12, 285],⟨areaIndex (5,7,8),true,(204733/1000000)⟩⟩,
    ⟨.polynomial 26,[220, 10, 31, 1, 286],⟨areaIndex (6,7,8),true,(36831/250000)⟩⟩, ⟨.polynomial 65,[65, 328, 47, 339, 276],⟨areaIndex (2,4,9),true,(83717/500000)⟩⟩,
    ⟨.polynomial 27,[48, 333, 343, 0, 284],⟨areaIndex (0,2,9),true,(313533/1000000)⟩⟩, ⟨.polynomial 27,[279, 285, 344, 1, 334],⟨areaIndex (0,4,9),false,(126199/250000)⟩⟩,
    ⟨.polynomial 66,[48, 325, 345, 36, 279],⟨areaIndex (1,8,9),true,(93787/500000)⟩⟩, ⟨.polynomial 67,[49, 307, 346, 16, 58],⟨areaIndex (0,6,9),true,(89257/500000)⟩⟩,
    ⟨.polynomial 29,[4, 12, 337, 248, 288],⟨areaIndex (2,7,9),true,(284777/1000000)⟩⟩, ⟨.polynomial 69,[334, 11, 328, 250, 289],⟨areaIndex (3,5,9),true,(26237/100000)⟩⟩,
    ⟨.polynomial 87,[335, 14, 329, 250, 290],⟨areaIndex (3,7,9),true,(236597/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[29, 35, 33, 290, 289, 288, 287],⟨areaIndex (0,7,9),true,(69321/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(69321/500000)⟩, ⟨areaIndex (3,7,9),true,(236597/1000000)⟩, ⟨areaIndex (3,5,9),true,(26237/100000)⟩,
    ⟨areaIndex (2,7,9),true,(284777/1000000)⟩, ⟨areaIndex (0,6,9),true,(89257/500000)⟩, ⟨areaIndex (1,8,9),true,(93787/500000)⟩,
    ⟨areaIndex (0,4,9),false,(126199/250000)⟩, ⟨areaIndex (0,2,9),true,(313533/1000000)⟩, ⟨areaIndex (2,4,9),true,(83717/500000)⟩,
    ⟨areaIndex (6,7,8),true,(36831/250000)⟩, ⟨areaIndex (5,7,8),true,(204733/1000000)⟩, ⟨areaIndex (1,6,8),true,(16733/100000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 36,[57, 351],⟨areaIndex (0,3,8),true,(92649/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[30, 347, 50, 292, 291, 290, 289],⟨areaIndex (2,6,9),true,(1017/6250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[298, 42, 293, 292, 291, 290],⟨areaIndex (1,8,9),false,(49779/200000)⟩⟩, ⟨.polynomial 39,[299, 8],⟨areaIndex (4,1,8),false,(64579/100000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 7,8, false⟩,[49, 42, 295, 294, 293, 292],⟨areaIndex (7,8,9),false,(156981/1000000)⟩⟩, ⟨.polynomial 88,[50, 21],⟨areaIndex (4,7,8),false,(275653/500000)⟩⟩,
    ⟨.polynomial 0,[41, 367, 352],⟨areaIndex (0,2,4),true,(425581/1000000)⟩⟩, ⟨.polynomial 1,[14, 358, 348],⟨areaIndex (0,2,8),true,(499533/1000000)⟩⟩,
    ⟨.polynomial 102,[39, 369, 263],⟨areaIndex (0,3,4),true,(11229/25000)⟩⟩, ⟨.polynomial 41,[45, 363, 31],⟨areaIndex (0,4,1),true,(420497/1000000)⟩⟩,
    ⟨.polynomial 42,[371, 23, 37],⟨areaIndex (0,4,8),true,(445729/1000000)⟩⟩, ⟨.polynomial 70,[372, 15, 335],⟨areaIndex (0,4,9),true,(182257/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(182257/500000)⟩, ⟨areaIndex (0,4,8),true,(445729/1000000)⟩, ⟨areaIndex (0,4,1),true,(420497/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(11229/25000)⟩, ⟨areaIndex (0,2,8),true,(499533/1000000)⟩, ⟨areaIndex (0,2,4),true,(425581/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(275653/500000)⟩, ⟨areaIndex (7,8,9),false,(156981/1000000)⟩, ⟨areaIndex (4,1,8),false,(64579/100000)⟩,
    ⟨areaIndex (1,8,9),false,(49779/200000)⟩, ⟨areaIndex (2,6,9),true,(1017/6250)⟩, ⟨areaIndex (0,3,8),true,(92649/200000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.polynomial 71,[366, 46, 32],⟨areaIndex (0,1,8),true,(104969/250000)⟩⟩, ⟨.polynomial 72,[367, 13, 327],⟨areaIndex (0,1,9),true,(162321/500000)⟩⟩,
    ⟨.polynomial 73,[22, 355, 31],⟨areaIndex (2,4,8),true,(193777/500000)⟩⟩, ⟨.polynomial 74,[34, 39, 335],⟨areaIndex (2,5,1),true,(33333/100000)⟩⟩,
    ⟨.polynomial 43,[66, 357, 21],⟨areaIndex (2,1,8),true,(47617/62500)⟩⟩, ⟨.polynomial 75,[41, 20, 331],⟨areaIndex (2,1,9),true,(7692/15625)⟩⟩,
    ⟨.polynomial 44,[16, 359, 330],⟨areaIndex (2,6,8),true,(4359/12500)⟩⟩, ⟨.polynomial 76,[22, 360, 35],⟨areaIndex (2,7,8),true,(239053/500000)⟩⟩,
    ⟨.polynomial 45,[319, 357, 37],⟨areaIndex (3,8,9),false,(1511/12500)⟩⟩, ⟨.polynomial 46,[23, 352, 35],⟨areaIndex (3,5,8),true,(249327/500000)⟩⟩,
    ⟨.polynomial 77,[356, 40, 338],⟨areaIndex (3,1,6),true,(178609/500000)⟩⟩, ⟨.polynomial 78,[319, 357, 43],⟨areaIndex (3,7,8),false,(54973/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(54973/100000)⟩, ⟨areaIndex (3,1,6),true,(178609/500000)⟩, ⟨areaIndex (3,5,8),true,(249327/500000)⟩,
    ⟨areaIndex (3,8,9),false,(1511/12500)⟩, ⟨areaIndex (2,7,8),true,(239053/500000)⟩, ⟨areaIndex (2,6,8),true,(4359/12500)⟩,
    ⟨areaIndex (2,1,9),true,(7692/15625)⟩, ⟨areaIndex (2,1,8),true,(47617/62500)⟩, ⟨areaIndex (2,5,1),true,(33333/100000)⟩,
    ⟨areaIndex (2,4,8),true,(193777/500000)⟩, ⟨areaIndex (0,1,9),true,(162321/500000)⟩, ⟨areaIndex (0,1,8),true,(104969/250000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 4,[66, 355, 29],⟨areaIndex (3,1,8),true,(140229/200000)⟩⟩, ⟨.polynomial 4,[321, 356, 30],⟨areaIndex (3,1,9),false,(519563/1000000)⟩⟩,
    ⟨.polynomial 47,[360, 27, 340],⟨areaIndex (3,1,9),true,(422597/1000000)⟩⟩, ⟨.polynomial 49,[28, 358, 43],⟨areaIndex (3,7,8),true,(214963/500000)⟩⟩,
    ⟨.polynomial 103,[53, 55, 346],⟨areaIndex (4,5,8),true,(60467/200000)⟩⟩, ⟨.polynomial 50,[57, 56, 40],⟨areaIndex (4,1,8),true,(430409/1000000)⟩⟩,
    ⟨.polynomial 89,[58, 354, 51],⟨areaIndex (4,1,9),true,(82347/200000)⟩⟩, ⟨.polynomial 90,[357, 58, 40],⟨areaIndex (4,7,8),true,(43911/125000)⟩⟩,
    ⟨.polynomial 51,[399, 19, 398, 31, 340],⟨areaIndex (0,3,1),true,(871/6250)⟩⟩, ⟨.polynomial 95,[26, 389, 66, 59, 342],⟨areaIndex (0,4,7),true,(70249/500000)⟩⟩,
    ⟨.polynomial 79,[27, 47, 26, 395, 285],⟨areaIndex (0,2,6),true,(64589/250000)⟩⟩, ⟨.polynomial 52,[68, 50, 27, 391, 344],⟨areaIndex (0,7,8),true,(90323/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(90323/500000)⟩, ⟨areaIndex (0,2,6),true,(64589/250000)⟩, ⟨areaIndex (0,4,7),true,(70249/500000)⟩,
    ⟨areaIndex (0,3,1),true,(871/6250)⟩, ⟨areaIndex (4,7,8),true,(43911/125000)⟩, ⟨areaIndex (4,1,9),true,(82347/200000)⟩,
    ⟨areaIndex (4,1,8),true,(430409/1000000)⟩, ⟨areaIndex (4,5,8),true,(60467/200000)⟩, ⟨areaIndex (3,7,8),true,(214963/500000)⟩,
    ⟨areaIndex (3,1,9),true,(422597/1000000)⟩, ⟨areaIndex (3,1,9),false,(519563/1000000)⟩, ⟨areaIndex (3,1,8),true,(140229/200000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 104,[27, 49, 35, 397, 287],⟨areaIndex (0,3,6),true,(262379/1000000)⟩⟩, ⟨.polynomial 105,[404, 35, 2, 385, 323],⟨areaIndex (2,3,6),true,(97089/1000000)⟩⟩,
    ⟨.polynomial 91,[404, 18, 30, 62, 339],⟨areaIndex (0,2,7),true,(6729/62500)⟩⟩, ⟨.polynomial 92,[406, 12, 6, 387, 324],⟨areaIndex (2,3,1),true,(143011/1000000)⟩⟩,
    ⟨.polynomial 54,[7, 12, 39, 374, 336],⟨areaIndex (0,3,7),true,(128723/1000000)⟩⟩, ⟨.polynomial 9,[31, 387, 402, 388, 351],⟨areaIndex (4,1,6),true,(153519/1000000)⟩⟩,
    ⟨.polynomial 98,[403, 27, 31, 388, 352],⟨areaIndex (4,6,8),true,(114783/1000000)⟩⟩, ⟨.polynomial 106,[33, 14, 32, 373, 39],⟨areaIndex (0,4,5),true,(5221/20000)⟩⟩,
    ⟨.polynomial 99,[0, 368, 405, 297, 50],⟨areaIndex (4,5,6),true,(51129/500000)⟩⟩, ⟨.polynomial 56,[5, 65, 28, 379, 341],⟨areaIndex (2,1,7),true,(58343/500000)⟩⟩,
    ⟨.polynomial 80,[30, 16, 29, 376, 350],⟨areaIndex (5,1,8),true,(216409/1000000)⟩⟩, ⟨.polynomial 16,[386, 361, 381, 16, 21],⟨areaIndex (4,1,7),true,(98961/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,1,7),true,(98961/500000)⟩, ⟨areaIndex (5,1,8),true,(216409/1000000)⟩, ⟨areaIndex (2,1,7),true,(58343/500000)⟩,
    ⟨areaIndex (4,5,6),true,(51129/500000)⟩, ⟨areaIndex (0,4,5),true,(5221/20000)⟩, ⟨areaIndex (4,6,8),true,(114783/1000000)⟩,
    ⟨areaIndex (4,1,6),true,(153519/1000000)⟩, ⟨areaIndex (0,3,7),true,(128723/1000000)⟩, ⟨areaIndex (2,3,1),true,(143011/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(6729/62500)⟩, ⟨areaIndex (2,3,6),true,(97089/1000000)⟩, ⟨areaIndex (0,3,6),true,(262379/1000000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 107,[25, 362, 382, 69, 22],⟨areaIndex (1,6,7),true,(18753/200000)⟩⟩, ⟨.polynomial 58,[26, 54, 22, 60, 345],⟨areaIndex (1,6,9),true,(86059/500000)⟩⟩,
    ⟨.polynomial 17,[384, 55, 25, 364, 24],⟨areaIndex (1,7,8),true,(159077/1000000)⟩⟩, ⟨.polynomial 83,[12, 61, 407, 31, 63],⟨areaIndex (2,5,7),true,(69583/500000)⟩⟩,
    ⟨.polynomial 108,[11, 62, 408, 24, 64],⟨areaIndex (3,5,7),true,(34703/250000)⟩⟩, ⟨.polynomial 61,[307, 62, 25, 379, 47],⟨areaIndex (3,6,7),true,(22527/125000)⟩⟩,
    ⟨.polynomial 84,[43, 395, 405, 39, 346],⟨areaIndex (0,2,8),true,(499969/1000000)⟩⟩, ⟨.polynomial 84,[44, 396, 406, 40, 363],⟨areaIndex (4,8,9),true,(26299/200000)⟩⟩,
    ⟨.polynomial 109,[1, 67, 43, 37, 357],⟨areaIndex (0,6,8),true,(121827/500000)⟩⟩, ⟨.polynomial 110,[0, 398, 408, 38, 365],⟨areaIndex (6,8,9),true,(93479/1000000)⟩⟩,
    ⟨.polynomial 100,[22, 399, 409, 38, 366],⟨areaIndex (7,8,9),true,(103953/1000000)⟩⟩, ⟨.polynomial 62,[58, 12, 46, 37, 355],⟨areaIndex (0,5,8),true,(386963/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(386963/1000000)⟩, ⟨areaIndex (7,8,9),true,(103953/1000000)⟩, ⟨areaIndex (6,8,9),true,(93479/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(121827/500000)⟩, ⟨areaIndex (4,8,9),true,(26299/200000)⟩, ⟨areaIndex (0,2,8),true,(499969/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(22527/125000)⟩, ⟨areaIndex (3,5,7),true,(34703/250000)⟩, ⟨areaIndex (2,5,7),true,(69583/500000)⟩,
    ⟨areaIndex (1,7,8),true,(159077/1000000)⟩, ⟨areaIndex (1,6,9),true,(86059/500000)⟩, ⟨areaIndex (1,6,7),true,(18753/200000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 63,[0, 391, 411, 38, 367],⟨areaIndex (5,8,9),true,(74679/500000)⟩⟩, ⟨.polynomial 19,[60, 72, 48, 291, 357],⟨areaIndex (0,6,8),true,(63261/250000)⟩⟩,
    ⟨.polynomial 101,[313, 57, 413, 30, 6],⟨areaIndex (0,7,8),false,(220829/500000)⟩⟩, ⟨.polynomial 25,[38, 381, 293, 16, 360],⟨areaIndex (1,6,8),true,(86159/500000)⟩⟩,
    ⟨.polynomial 64,[42, 13, 36, 17, 360],⟨areaIndex (5,7,8),true,(107709/500000)⟩⟩, ⟨.polynomial 26,[295, 14, 37, 1, 361],⟨areaIndex (6,7,8),true,(30351/200000)⟩⟩,
    ⟨.polynomial 65,[73, 403, 54, 414, 351],⟨areaIndex (2,4,9),true,(86277/500000)⟩⟩, ⟨.polynomial 27,[55, 408, 418, 0, 359],⟨areaIndex (0,2,9),true,(1007/3125)⟩⟩,
    ⟨.polynomial 66,[54, 399, 419, 41, 353],⟨areaIndex (1,8,9),true,(190163/1000000)⟩⟩, ⟨.polynomial 67,[55, 11, 420, 19, 66],⟨areaIndex (0,6,9),true,(186239/1000000)⟩⟩,
    ⟨.polynomial 28,[418, 14, 411, 407, 49],⟨areaIndex (2,4,9),true,(172717/1000000)⟩⟩, ⟨.polynomial 29,[0, 12, 412, 323, 363],⟨areaIndex (2,7,9),true,(58447/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(58447/200000)⟩, ⟨areaIndex (2,4,9),true,(172717/1000000)⟩, ⟨areaIndex (0,6,9),true,(186239/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(190163/1000000)⟩, ⟨areaIndex (0,2,9),true,(1007/3125)⟩, ⟨areaIndex (2,4,9),true,(86277/500000)⟩,
    ⟨areaIndex (6,7,8),true,(30351/200000)⟩, ⟨areaIndex (5,7,8),true,(107709/500000)⟩, ⟨areaIndex (1,6,8),true,(86159/500000)⟩,
    ⟨areaIndex (0,7,8),false,(220829/500000)⟩, ⟨areaIndex (0,6,8),true,(63261/250000)⟩, ⟨areaIndex (5,8,9),true,(74679/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.polynomial 30,[409, 14, 403, 396, 364],⟨areaIndex (3,6,9),true,(111887/1000000)⟩⟩, ⟨.polynomial 87,[410, 14, 404, 325, 365],⟨areaIndex (3,7,9),true,(238771/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[33, 40, 38, 365, 364, 363, 362],⟨areaIndex (0,7,9),true,(29219/200000)⟩⟩, ⟨.polynomial 36,[64, 426],⟨areaIndex (0,3,8),true,(472037/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,6, true⟩,[38, 422, 57, 367, 366, 365, 364],⟨areaIndex (2,6,9),true,(163857/1000000)⟩⟩, ⟨.polynomial 111,[48, 16],⟨areaIndex (3,5,8),true,(127497/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[374, 48, 369, 368, 367, 366],⟨areaIndex (1,8,9),false,(49263/200000)⟩⟩, ⟨.polynomial 39,[375, 10],⟨areaIndex (4,1,8),false,(636297/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 7,8, false⟩,[56, 48, 371, 370, 369, 368],⟨areaIndex (7,8,9),false,(19259/125000)⟩⟩, ⟨.polynomial 88,[49, 22],⟨areaIndex (3,7,8),true,(439469/1000000)⟩⟩,
    ⟨.polynomial 0,[47, 443, 428],⟨areaIndex (0,2,4),true,(111089/250000)⟩⟩, ⟨.polynomial 1,[15, 434, 424],⟨areaIndex (0,2,8),true,(6353/12500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(6353/12500)⟩, ⟨areaIndex (0,2,4),true,(111089/250000)⟩, ⟨areaIndex (3,7,8),true,(439469/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(19259/125000)⟩, ⟨areaIndex (4,1,8),false,(636297/1000000)⟩, ⟨areaIndex (1,8,9),false,(49263/200000)⟩,
    ⟨areaIndex (3,5,8),true,(127497/250000)⟩, ⟨areaIndex (2,6,9),true,(163857/1000000)⟩, ⟨areaIndex (0,3,8),true,(472037/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(29219/200000)⟩, ⟨areaIndex (3,7,9),true,(238771/1000000)⟩, ⟨areaIndex (3,6,9),true,(111887/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 102,[47, 445, 339],⟨areaIndex (0,3,4),true,(463379/1000000)⟩⟩, ⟨.polynomial 41,[51, 439, 37],⟨areaIndex (0,4,1),true,(21571/50000)⟩⟩,
    ⟨.polynomial 42,[447, 24, 43],⟨areaIndex (0,4,8),true,(460827/1000000)⟩⟩, ⟨.polynomial 70,[448, 17, 411],⟨areaIndex (0,4,9),true,(372239/1000000)⟩⟩,
    ⟨.polynomial 71,[442, 52, 37],⟨areaIndex (0,1,8),true,(432723/1000000)⟩⟩, ⟨.polynomial 72,[443, 14, 403],⟨areaIndex (0,1,9),true,(66419/200000)⟩⟩,
    ⟨.polynomial 73,[19, 431, 34],⟨areaIndex (2,4,8),true,(99303/250000)⟩⟩, ⟨.polynomial 74,[39, 45, 411],⟨areaIndex (2,5,1),true,(87213/250000)⟩⟩,
    ⟨.polynomial 43,[74, 433, 23],⟨areaIndex (2,1,8),true,(775451/1000000)⟩⟩, ⟨.polynomial 75,[47, 21, 407],⟨areaIndex (2,1,9),true,(501921/1000000)⟩⟩,
    ⟨.polynomial 44,[17, 435, 36],⟨areaIndex (2,6,8),true,(5474/15625)⟩⟩, ⟨.polynomial 76,[23, 436, 36],⟨areaIndex (2,7,8),true,(122297/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(122297/250000)⟩, ⟨areaIndex (2,6,8),true,(5474/15625)⟩, ⟨areaIndex (2,1,9),true,(501921/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(775451/1000000)⟩, ⟨areaIndex (2,5,1),true,(87213/250000)⟩, ⟨areaIndex (2,4,8),true,(99303/250000)⟩,
    ⟨areaIndex (0,1,9),true,(66419/200000)⟩, ⟨areaIndex (0,1,8),true,(432723/1000000)⟩, ⟨areaIndex (0,4,9),true,(372239/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(460827/1000000)⟩, ⟨areaIndex (0,4,1),true,(21571/50000)⟩, ⟨areaIndex (0,3,4),true,(463379/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 45,[395, 433, 40],⟨areaIndex (3,8,9),false,(23301/200000)⟩⟩, ⟨.polynomial 3,[44, 431, 417],⟨areaIndex (3,5,1),true,(81203/250000)⟩⟩,
    ⟨.polynomial 77,[432, 44, 49],⟨areaIndex (3,1,6),true,(366981/1000000)⟩⟩, ⟨.polynomial 78,[395, 433, 48],⟨areaIndex (3,7,8),false,(27403/50000)⟩⟩,
    ⟨.polynomial 4,[73, 431, 31],⟨areaIndex (3,1,8),true,(4411/6250)⟩⟩, ⟨.polynomial 4,[397, 432, 32],⟨areaIndex (3,1,9),false,(258487/500000)⟩⟩,
    ⟨.polynomial 47,[436, 28, 416],⟨areaIndex (3,1,9),true,(424771/1000000)⟩⟩, ⟨.polynomial 48,[30, 434, 45],⟨areaIndex (3,6,8),true,(149183/500000)⟩⟩,
    ⟨.polynomial 103,[59, 61, 422],⟨areaIndex (4,5,8),true,(310041/1000000)⟩⟩, ⟨.polynomial 50,[63, 62, 41],⟨areaIndex (4,1,8),true,(22031/50000)⟩⟩,
    ⟨.polynomial 89,[64, 430, 56],⟨areaIndex (4,1,9),true,(418637/1000000)⟩⟩, ⟨.polynomial 90,[433, 64, 41],⟨areaIndex (4,7,8),true,(179769/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(179769/500000)⟩, ⟨areaIndex (4,1,9),true,(418637/1000000)⟩, ⟨areaIndex (4,1,8),true,(22031/50000)⟩,
    ⟨areaIndex (4,5,8),true,(310041/1000000)⟩, ⟨areaIndex (3,6,8),true,(149183/500000)⟩, ⟨areaIndex (3,1,9),true,(424771/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(258487/500000)⟩, ⟨areaIndex (3,1,8),true,(4411/6250)⟩, ⟨areaIndex (3,7,8),false,(27403/50000)⟩,
    ⟨areaIndex (3,1,6),true,(366981/1000000)⟩, ⟨areaIndex (3,5,1),true,(81203/250000)⟩, ⟨areaIndex (3,8,9),false,(23301/200000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 51,[475, 19, 474, 32, 416],⟨areaIndex (0,3,1),true,(71387/500000)⟩⟩, ⟨.polynomial 95,[26, 465, 70, 65, 418],⟨areaIndex (0,4,7),true,(29859/200000)⟩⟩,
    ⟨.polynomial 79,[27, 48, 26, 471, 361],⟨areaIndex (0,2,6),true,(276279/1000000)⟩⟩, ⟨.polynomial 52,[72, 51, 27, 467, 420],⟨areaIndex (0,7,8),true,(9561/50000)⟩⟩,
    ⟨.polynomial 104,[27, 50, 36, 473, 363],⟨areaIndex (0,3,6),true,(139391/500000)⟩⟩, ⟨.polynomial 91,[479, 17, 29, 67, 414],⟨areaIndex (0,2,7),true,(55491/500000)⟩⟩,
    ⟨.polynomial 92,[481, 11, 5, 462, 399],⟨areaIndex (2,3,1),true,(144433/1000000)⟩⟩, ⟨.polynomial 54,[6, 33, 39, 449, 411],⟨areaIndex (0,3,7),true,(66641/500000)⟩⟩,
    ⟨.polynomial 98,[477, 25, 29, 462, 426],⟨areaIndex (4,6,8),true,(118193/1000000)⟩⟩, ⟨.polynomial 106,[31, 12, 30, 447, 37],⟨areaIndex (0,4,5),true,(138783/500000)⟩⟩,
    ⟨.polynomial 112,[0, 1, 479, 13, 369],⟨areaIndex (4,5,6),true,(106631/1000000)⟩⟩, ⟨.polynomial 113,[33, 2, 480, 13, 370],⟨areaIndex (4,1,6),true,(19887/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(19887/125000)⟩, ⟨areaIndex (4,5,6),true,(106631/1000000)⟩, ⟨areaIndex (0,4,5),true,(138783/500000)⟩,
    ⟨areaIndex (4,6,8),true,(118193/1000000)⟩, ⟨areaIndex (0,3,7),true,(66641/500000)⟩, ⟨areaIndex (2,3,1),true,(144433/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(55491/500000)⟩, ⟨areaIndex (0,3,6),true,(139391/500000)⟩, ⟨areaIndex (0,7,8),true,(9561/50000)⟩,
    ⟨areaIndex (0,2,6),true,(276279/1000000)⟩, ⟨areaIndex (0,4,7),true,(29859/200000)⟩, ⟨areaIndex (0,3,1),true,(71387/500000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 56,[5, 69, 27, 454, 416],⟨areaIndex (2,1,7),true,(23769/200000)⟩⟩, ⟨.polynomial 80,[29, 15, 28, 451, 425],⟨areaIndex (5,1,8),true,(228027/1000000)⟩⟩,
    ⟨.polynomial 114,[30, 15, 28, 452, 426],⟨areaIndex (5,1,9),true,(194597/1000000)⟩⟩, ⟨.polynomial 16,[462, 437, 457, 16, 21],⟨areaIndex (4,1,7),true,(40031/200000)⟩⟩,
    ⟨.polynomial 115,[26, 438, 458, 1, 22],⟨areaIndex (5,1,7),true,(46719/500000)⟩⟩, ⟨.polynomial 58,[26, 56, 22, 61, 421],⟨areaIndex (1,6,9),true,(22337/125000)⟩⟩,
    ⟨.polynomial 17,[460, 57, 25, 440, 24],⟨areaIndex (1,7,8),true,(16117/100000)⟩⟩, ⟨.polynomial 83,[13, 62, 483, 31, 64],⟨areaIndex (2,5,7),true,(157139/1000000)⟩⟩,
    ⟨.polynomial 108,[12, 63, 484, 46, 65],⟨areaIndex (3,5,7),true,(157547/1000000)⟩⟩, ⟨.polynomial 84,[42, 470, 480, 38, 421],⟨areaIndex (0,2,8),true,(514823/1000000)⟩⟩,
    ⟨.polynomial 84,[43, 471, 481, 39, 438],⟨areaIndex (4,8,9),true,(67701/500000)⟩⟩, ⟨.polynomial 109,[1, 67, 42, 36, 432],⟨areaIndex (0,6,8),true,(25449/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(25449/100000)⟩, ⟨areaIndex (4,8,9),true,(67701/500000)⟩, ⟨areaIndex (0,2,8),true,(514823/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(157547/1000000)⟩, ⟨areaIndex (2,5,7),true,(157139/1000000)⟩, ⟨areaIndex (1,7,8),true,(16117/100000)⟩,
    ⟨areaIndex (1,6,9),true,(22337/125000)⟩, ⟨areaIndex (5,1,7),true,(46719/500000)⟩, ⟨areaIndex (4,1,7),true,(40031/200000)⟩,
    ⟨areaIndex (5,1,9),true,(194597/1000000)⟩, ⟨areaIndex (5,1,8),true,(228027/1000000)⟩, ⟨areaIndex (2,1,7),true,(23769/200000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 110,[0, 473, 483, 37, 440],⟨areaIndex (6,8,9),true,(23861/250000)⟩⟩, ⟨.polynomial 100,[21, 474, 484, 37, 441],⟨areaIndex (7,8,9),true,(107371/1000000)⟩⟩,
    ⟨.polynomial 62,[58, 12, 45, 56, 430],⟨areaIndex (0,5,8),true,(41033/100000)⟩⟩, ⟨.polynomial 63,[0, 466, 486, 57, 442],⟨areaIndex (5,8,9),true,(155211/1000000)⟩⟩,
    ⟨.polynomial 19,[60, 72, 47, 32, 432],⟨areaIndex (0,6,8),true,(131509/500000)⟩⟩, ⟨.polynomial 101,[388, 56, 488, 29, 6],⟨areaIndex (0,7,8),false,(102707/250000)⟩⟩,
    ⟨.polynomial 25,[37, 456, 34, 16, 435],⟨areaIndex (1,6,8),true,(88859/500000)⟩⟩, ⟨.polynomial 64,[61, 12, 57, 17, 435],⟨areaIndex (5,7,8),true,(3562/15625)⟩⟩,
    ⟨.polynomial 26,[36, 13, 58, 1, 436],⟨areaIndex (6,7,8),true,(157709/1000000)⟩⟩, ⟨.polynomial 65,[73, 478, 53, 489, 426],⟨areaIndex (2,4,9),true,(5523/31250)⟩⟩,
    ⟨.polynomial 27,[54, 483, 493, 0, 434],⟨areaIndex (0,2,9),true,(65877/200000)⟩⟩, ⟨.polynomial 66,[53, 474, 494, 40, 428],⟨areaIndex (1,8,9),true,(192613/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(192613/1000000)⟩, ⟨areaIndex (0,2,9),true,(65877/200000)⟩, ⟨areaIndex (2,4,9),true,(5523/31250)⟩,
    ⟨areaIndex (6,7,8),true,(157709/1000000)⟩, ⟨areaIndex (5,7,8),true,(3562/15625)⟩, ⟨areaIndex (1,6,8),true,(88859/500000)⟩,
    ⟨areaIndex (0,7,8),false,(102707/250000)⟩, ⟨areaIndex (0,6,8),true,(131509/500000)⟩, ⟨areaIndex (5,8,9),true,(155211/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(41033/100000)⟩, ⟨areaIndex (7,8,9),true,(107371/1000000)⟩, ⟨areaIndex (6,8,9),true,(23861/250000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 67,[54, 11, 495, 18, 65],⟨areaIndex (0,6,9),true,(24519/125000)⟩⟩, ⟨.polynomial 28,[493, 14, 486, 482, 48],⟨areaIndex (2,4,9),true,(182321/1000000)⟩⟩,
    ⟨.polynomial 116,[0, 13, 487, 470, 438],⟨areaIndex (2,6,9),true,(168067/1000000)⟩⟩, ⟨.polynomial 29,[1, 13, 488, 399, 439],⟨areaIndex (2,7,9),true,(37837/125000)⟩⟩,
    ⟨.polynomial 30,[485, 15, 479, 472, 440],⟨areaIndex (3,6,9),true,(56533/500000)⟩⟩, ⟨.polynomial 87,[486, 15, 480, 401, 441],⟨areaIndex (3,7,9),true,(120411/500000)⟩⟩,
    ⟨.polynomial 117,[24, 16, 464, 17, 71],⟨areaIndex (6,7,9),true,(113931/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[35, 41, 39, 442, 441, 440, 439],⟨areaIndex (0,7,9),true,(3069/20000)⟩⟩,
    ⟨.polynomial 36,[65, 503],⟨areaIndex (0,3,8),true,(60137/125000)⟩⟩, ⟨.polynomial 111,[48, 17],⟨areaIndex (3,5,8),true,(8242/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[450, 48, 445, 444, 443, 442],⟨areaIndex (1,8,9),false,(24353/100000)⟩⟩, ⟨.polynomial 39,[451, 11],⟨areaIndex (4,1,8),false,(313657/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,1,8),false,(313657/500000)⟩, ⟨areaIndex (1,8,9),false,(24353/100000)⟩, ⟨areaIndex (3,5,8),true,(8242/15625)⟩,
    ⟨areaIndex (0,3,8),true,(60137/125000)⟩, ⟨areaIndex (0,7,9),true,(3069/20000)⟩, ⟨areaIndex (6,7,9),true,(113931/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(120411/500000)⟩, ⟨areaIndex (3,6,9),true,(56533/500000)⟩, ⟨areaIndex (2,7,9),true,(37837/125000)⟩,
    ⟨areaIndex (2,6,9),true,(168067/1000000)⟩, ⟨areaIndex (2,4,9),true,(182321/1000000)⟩, ⟨areaIndex (0,6,9),true,(24519/125000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 7,8, false⟩,[56, 48, 447, 446, 445, 444],⟨areaIndex (7,8,9),false,(151063/1000000)⟩⟩, ⟨.polynomial 88,[49, 23],⟨areaIndex (3,7,8),true,(451939/1000000)⟩⟩,
    ⟨.polynomial 0,[47, 519, 504],⟨areaIndex (0,2,4),true,(462279/1000000)⟩⟩, ⟨.polynomial 1,[16, 510, 500],⟨areaIndex (0,2,8),true,(103077/200000)⟩⟩,
    ⟨.polynomial 102,[47, 521, 415],⟨areaIndex (0,3,4),true,(239891/500000)⟩⟩, ⟨.polynomial 41,[51, 515, 37],⟨areaIndex (0,4,1),true,(8849/20000)⟩⟩,
    ⟨.polynomial 42,[523, 25, 45],⟨areaIndex (0,4,8),true,(474211/1000000)⟩⟩, ⟨.polynomial 42,[414, 524, 46],⟨areaIndex (0,6,8),false,(183437/500000)⟩⟩,
    ⟨.polynomial 71,[518, 52, 37],⟨areaIndex (0,1,8),true,(44539/100000)⟩⟩, ⟨.polynomial 72,[519, 13, 479],⟨areaIndex (0,1,9),true,(6789/20000)⟩⟩,
    ⟨.polynomial 73,[20, 507, 35],⟨areaIndex (2,4,8),true,(410723/1000000)⟩⟩, ⟨.polynomial 74,[39, 46, 42],⟨areaIndex (2,5,1),true,(184711/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,1),true,(184711/500000)⟩, ⟨areaIndex (2,4,8),true,(410723/1000000)⟩, ⟨areaIndex (0,1,9),true,(6789/20000)⟩,
    ⟨areaIndex (0,1,8),true,(44539/100000)⟩, ⟨areaIndex (0,6,8),false,(183437/500000)⟩, ⟨areaIndex (0,4,8),true,(474211/1000000)⟩,
    ⟨areaIndex (0,4,1),true,(8849/20000)⟩, ⟨areaIndex (0,3,4),true,(239891/500000)⟩, ⟨areaIndex (0,2,8),true,(103077/200000)⟩,
    ⟨areaIndex (0,2,4),true,(462279/1000000)⟩, ⟨areaIndex (3,7,8),true,(451939/1000000)⟩, ⟨areaIndex (7,8,9),false,(151063/1000000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 43,[74, 509, 24],⟨areaIndex (2,1,8),true,(393767/500000)⟩⟩, ⟨.polynomial 75,[48, 21, 483],⟨areaIndex (2,1,9),true,(514541/1000000)⟩⟩,
    ⟨.polynomial 44,[23, 511, 37],⟨areaIndex (2,6,8),true,(356511/1000000)⟩⟩, ⟨.polynomial 76,[23, 512, 37],⟨areaIndex (2,7,8),true,(503067/1000000)⟩⟩,
    ⟨.polynomial 118,[426, 506, 48],⟨areaIndex (3,4,1),true,(139231/200000)⟩⟩, ⟨.polynomial 45,[510, 504, 42],⟨areaIndex (3,4,8),true,(160701/500000)⟩⟩,
    ⟨.polynomial 45,[473, 511, 43],⟨areaIndex (3,8,9),false,(56299/500000)⟩⟩, ⟨.polynomial 3,[46, 509, 50],⟨areaIndex (3,5,1),true,(68797/200000)⟩⟩,
    ⟨.polynomial 78,[472, 510, 49],⟨areaIndex (3,7,8),false,(545967/1000000)⟩⟩, ⟨.polynomial 4,[74, 508, 33],⟨areaIndex (3,1,8),true,(44399/62500)⟩⟩,
    ⟨.polynomial 4,[474, 509, 34],⟨areaIndex (3,1,9),false,(128631/250000)⟩⟩, ⟨.polynomial 47,[513, 29, 493],⟨areaIndex (3,1,9),true,(213411/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,1,9),true,(213411/500000)⟩, ⟨areaIndex (3,1,9),false,(128631/250000)⟩, ⟨areaIndex (3,1,8),true,(44399/62500)⟩,
    ⟨areaIndex (3,7,8),false,(545967/1000000)⟩, ⟨areaIndex (3,5,1),true,(68797/200000)⟩, ⟨areaIndex (3,8,9),false,(56299/500000)⟩,
    ⟨areaIndex (3,4,8),true,(160701/500000)⟩, ⟨areaIndex (3,4,1),true,(139231/200000)⟩, ⟨areaIndex (2,7,8),true,(503067/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(356511/1000000)⟩, ⟨areaIndex (2,1,9),true,(514541/1000000)⟩, ⟨areaIndex (2,1,8),true,(393767/500000)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.polynomial 48,[31, 511, 47],⟨areaIndex (3,6,8),true,(30151/100000)⟩⟩, ⟨.polynomial 103,[62, 64, 499],⟨areaIndex (4,5,8),true,(4966/15625)⟩⟩,
    ⟨.polynomial 50,[62, 65, 43],⟨areaIndex (4,1,8),true,(455007/1000000)⟩⟩, ⟨.polynomial 89,[63, 507, 57],⟨areaIndex (4,1,9),true,(53849/125000)⟩⟩,
    ⟨.polynomial 90,[510, 67, 43],⟨areaIndex (4,7,8),true,(184451/500000)⟩⟩, ⟨.polynomial 119,[511, 509, 34],⟨areaIndex (4,7,9),true,(299931/1000000)⟩⟩,
    ⟨.polynomial 51,[553, 21, 552, 33, 494],⟨areaIndex (0,3,1),true,(146203/1000000)⟩⟩, ⟨.polynomial 95,[28, 543, 73, 69, 496],⟨areaIndex (0,4,7),true,(158683/1000000)⟩⟩,
    ⟨.polynomial 79,[29, 51, 28, 549, 439],⟨areaIndex (0,2,6),true,(1173/4000)⟩⟩, ⟨.polynomial 52,[75, 54, 29, 545, 498],⟨areaIndex (0,7,8),true,(100493/500000)⟩⟩,
    ⟨.polynomial 104,[29, 53, 37, 551, 441],⟨areaIndex (0,3,6),true,(295697/1000000)⟩⟩, ⟨.polynomial 120,[73, 54, 552, 56, 442],⟨areaIndex (0,5,6),true,(38461/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(38461/200000)⟩, ⟨areaIndex (0,3,6),true,(295697/1000000)⟩, ⟨areaIndex (0,7,8),true,(100493/500000)⟩,
    ⟨areaIndex (0,2,6),true,(1173/4000)⟩, ⟨areaIndex (0,4,7),true,(158683/1000000)⟩, ⟨areaIndex (0,3,1),true,(146203/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(299931/1000000)⟩, ⟨areaIndex (4,7,8),true,(184451/500000)⟩, ⟨areaIndex (4,1,9),true,(53849/125000)⟩,
    ⟨areaIndex (4,1,8),true,(455007/1000000)⟩, ⟨areaIndex (4,5,8),true,(4966/15625)⟩, ⟨areaIndex (3,6,8),true,(30151/100000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 91,[558, 20, 32, 71, 493],⟨areaIndex (0,2,7),true,(11441/100000)⟩⟩, ⟨.polynomial 92,[560, 13, 6, 541, 478],⟨areaIndex (2,3,1),true,(145827/1000000)⟩⟩,
    ⟨.polynomial 54,[7, 36, 41, 528, 490],⟨areaIndex (0,3,7),true,(138497/1000000)⟩⟩, ⟨.polynomial 98,[556, 28, 32, 541, 505],⟨areaIndex (4,6,8),true,(121897/1000000)⟩⟩,
    ⟨.polynomial 106,[34, 14, 33, 526, 40],⟨areaIndex (0,4,5),true,(147233/500000)⟩⟩, ⟨.polynomial 112,[0, 1, 558, 15, 448],⟨areaIndex (4,5,6),true,(4529/40000)⟩⟩,
    ⟨.polynomial 113,[36, 2, 559, 15, 449],⟨areaIndex (4,1,6),true,(166501/1000000)⟩⟩, ⟨.polynomial 121,[529, 14, 17, 75, 43],⟨areaIndex (4,5,7),true,(156097/1000000)⟩⟩,
    ⟨.polynomial 56,[6, 73, 31, 534, 496],⟨areaIndex (2,1,7),true,(30227/250000)⟩⟩, ⟨.polynomial 80,[33, 18, 32, 531, 505],⟨areaIndex (5,1,8),true,(1523/6250)⟩⟩,
    ⟨.polynomial 114,[34, 18, 32, 532, 506],⟨areaIndex (5,1,9),true,(52253/250000)⟩⟩, ⟨.polynomial 57,[30, 64, 25, 4, 47],⟨areaIndex (3,1,6),true,(385769/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,1,6),true,(385769/1000000)⟩, ⟨areaIndex (5,1,9),true,(52253/250000)⟩, ⟨areaIndex (5,1,8),true,(1523/6250)⟩,
    ⟨areaIndex (2,1,7),true,(30227/250000)⟩, ⟨areaIndex (4,5,7),true,(156097/1000000)⟩, ⟨areaIndex (4,1,6),true,(166501/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(4529/40000)⟩, ⟨areaIndex (0,4,5),true,(147233/500000)⟩, ⟨areaIndex (4,6,8),true,(121897/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(138497/1000000)⟩, ⟨areaIndex (2,3,1),true,(145827/1000000)⟩, ⟨areaIndex (0,2,7),true,(11441/100000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 16,[31, 518, 538, 20, 25],⟨areaIndex (4,1,7),true,(40739/200000)⟩⟩, ⟨.polynomial 115,[29, 519, 539, 2, 26],⟨areaIndex (5,1,7),true,(99953/1000000)⟩⟩,
    ⟨.polynomial 58,[2, 62, 26, 67, 502],⟨areaIndex (1,6,9),true,(37533/200000)⟩⟩, ⟨.polynomial 17,[541, 63, 29, 521, 28],⟨areaIndex (1,7,8),true,(10201/62500)⟩⟩,
    ⟨.polynomial 122,[16, 75, 63, 526, 44],⟨areaIndex (5,6,9),true,(12469/125000)⟩⟩, ⟨.polynomial 83,[16, 69, 565, 37, 71],⟨areaIndex (2,5,7),true,(88683/500000)⟩⟩,
    ⟨.polynomial 108,[15, 70, 566, 52, 72],⟨areaIndex (3,5,7),true,(89579/500000)⟩⟩, ⟨.polynomial 84,[48, 552, 562, 44, 503],⟨areaIndex (0,2,8),true,(6637/12500)⟩⟩,
    ⟨.polynomial 84,[49, 553, 563, 45, 520],⟨areaIndex (4,8,9),true,(69823/500000)⟩⟩, ⟨.polynomial 84,[521, 505, 564, 46, 554],⟨areaIndex (0,4,8),false,(571507/1000000)⟩⟩,
    ⟨.polynomial 109,[2, 75, 49, 43, 515],⟨areaIndex (0,6,8),true,(268083/1000000)⟩⟩, ⟨.polynomial 110,[0, 556, 566, 44, 523],⟨areaIndex (6,8,9),true,(98563/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(98563/1000000)⟩, ⟨areaIndex (0,6,8),true,(268083/1000000)⟩, ⟨areaIndex (0,4,8),false,(571507/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(69823/500000)⟩, ⟨areaIndex (0,2,8),true,(6637/12500)⟩, ⟨areaIndex (3,5,7),true,(89579/500000)⟩,
    ⟨areaIndex (2,5,7),true,(88683/500000)⟩, ⟨areaIndex (5,6,9),true,(12469/125000)⟩, ⟨areaIndex (1,7,8),true,(10201/62500)⟩,
    ⟨areaIndex (1,6,9),true,(37533/200000)⟩, ⟨areaIndex (5,1,7),true,(99953/1000000)⟩, ⟨areaIndex (4,1,7),true,(40739/200000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 100,[26, 557, 567, 44, 524],⟨areaIndex (7,8,9),true,(55551/500000)⟩⟩, ⟨.polynomial 62,[64, 15, 52, 63, 513],⟨areaIndex (0,5,8),true,(440139/1000000)⟩⟩,
    ⟨.polynomial 63,[0, 549, 569, 64, 525],⟨areaIndex (5,8,9),true,(163189/1000000)⟩⟩, ⟨.polynomial 19,[66, 80, 54, 38, 515],⟨areaIndex (0,6,8),true,(274689/1000000)⟩⟩,
    ⟨.polynomial 101,[6, 63, 571, 35, 7],⟨areaIndex (0,7,8),false,(74511/200000)⟩⟩, ⟨.polynomial 123,[47, 2, 552, 39, 513],⟨areaIndex (3,5,8),true,(132269/250000)⟩⟩,
    ⟨.polynomial 25,[44, 540, 41, 20, 519],⟨areaIndex (1,6,8),true,(92759/500000)⟩⟩, ⟨.polynomial 64,[1, 15, 65, 21, 519],⟨areaIndex (5,7,8),true,(6139/25000)⟩⟩,
    ⟨.polynomial 26,[43, 16, 66, 1, 520],⟨areaIndex (6,7,8),true,(166289/1000000)⟩⟩, ⟨.polynomial 124,[59, 566, 576, 55, 511],⟨areaIndex (1,8,9),true,(196909/1000000)⟩⟩,
    ⟨.polynomial 28,[574, 13, 567, 563, 51],⟨areaIndex (2,4,9),true,(192153/1000000)⟩⟩, ⟨.polynomial 125,[575, 1, 568, 47, 52],⟨areaIndex (2,1,9),true,(16099/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(16099/31250)⟩, ⟨areaIndex (2,4,9),true,(192153/1000000)⟩, ⟨areaIndex (1,8,9),true,(196909/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(166289/1000000)⟩, ⟨areaIndex (5,7,8),true,(6139/25000)⟩, ⟨areaIndex (1,6,8),true,(92759/500000)⟩,
    ⟨areaIndex (3,5,8),true,(132269/250000)⟩, ⟨areaIndex (0,7,8),false,(74511/200000)⟩, ⟨areaIndex (0,6,8),true,(274689/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(163189/1000000)⟩, ⟨areaIndex (0,5,8),true,(440139/1000000)⟩, ⟨areaIndex (7,8,9),true,(55551/500000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.polynomial 126,[1, 9, 569, 481, 520],⟨areaIndex (2,5,9),true,(23669/62500)⟩⟩, ⟨.polynomial 116,[2, 13, 570, 553, 521],⟨areaIndex (2,6,9),true,(44497/250000)⟩⟩,
    ⟨.polynomial 29,[3, 13, 571, 44, 522],⟨areaIndex (2,7,9),true,(317691/1000000)⟩⟩, ⟨.polynomial 30,[568, 15, 562, 555, 523],⟨areaIndex (3,6,9),true,(114937/1000000)⟩⟩,
    ⟨.polynomial 87,[569, 15, 563, 46, 524],⟨areaIndex (3,7,9),true,(246619/1000000)⟩⟩, ⟨.polynomial 117,[26, 16, 547, 17, 78],⟨areaIndex (6,7,9),true,(24651/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[39, 46, 44, 525, 524, 523, 522],⟨areaIndex (0,7,9),true,(40261/250000)⟩⟩, ⟨.polynomial 36,[72, 586],⟨areaIndex (0,3,8),true,(244563/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 5,7, false⟩,[25, 36, 12, 527, 526, 525, 524],⟨areaIndex (5,7,9),true,(37357/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 1,8, false⟩,[533, 54, 528, 527, 526, 525],⟨areaIndex (1,8,9),false,(119803/500000)⟩⟩,
    ⟨.polynomial 39,[534, 12],⟨areaIndex (4,1,8),false,(305781/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 7,8, false⟩,[62, 54, 530, 529, 528, 527],⟨areaIndex (7,8,9),false,(73779/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(73779/500000)⟩, ⟨areaIndex (4,1,8),false,(305781/500000)⟩, ⟨areaIndex (1,8,9),false,(119803/500000)⟩,
    ⟨areaIndex (5,7,9),true,(37357/200000)⟩, ⟨areaIndex (0,3,8),true,(244563/500000)⟩, ⟨areaIndex (0,7,9),true,(40261/250000)⟩,
    ⟨areaIndex (6,7,9),true,(24651/200000)⟩, ⟨areaIndex (3,7,9),true,(246619/1000000)⟩, ⟨areaIndex (3,6,9),true,(114937/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(317691/1000000)⟩, ⟨areaIndex (2,6,9),true,(44497/250000)⟩, ⟨areaIndex (2,5,9),true,(23669/62500)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 88,[55, 23],⟨areaIndex (3,7,8),true,(93153/200000)⟩⟩, ⟨.polynomial 0,[52, 602, 587],⟨areaIndex (0,2,4),true,(1917/4000)⟩⟩,
    ⟨.polynomial 102,[51, 603, 497],⟨areaIndex (0,3,4),true,(496697/1000000)⟩⟩, ⟨.polynomial 41,[55, 597, 38],⟨areaIndex (0,4,1),true,(227689/500000)⟩⟩,
    ⟨.polynomial 42,[605, 24, 48],⟨areaIndex (0,4,8),true,(244793/500000)⟩⟩, ⟨.polynomial 71,[599, 55, 37],⟨areaIndex (0,1,8),true,(228601/500000)⟩⟩,
    ⟨.polynomial 72,[600, 11, 560],⟨areaIndex (0,1,9),true,(86761/250000)⟩⟩, ⟨.polynomial 73,[20, 588, 34],⟨areaIndex (2,4,8),true,(424799/1000000)⟩⟩,
    ⟨.polynomial 74,[38, 47, 42],⟨areaIndex (2,5,1),true,(398227/1000000)⟩⟩, ⟨.polynomial 127,[20, 590, 30],⟨areaIndex (2,5,8),true,(634893/1000000)⟩⟩,
    ⟨.polynomial 43,[22, 591, 24],⟨areaIndex (2,1,8),true,(805077/1000000)⟩⟩, ⟨.polynomial 75,[50, 20, 565],⟨areaIndex (2,1,9),true,(531599/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(531599/1000000)⟩, ⟨areaIndex (2,1,8),true,(805077/1000000)⟩, ⟨areaIndex (2,5,8),true,(634893/1000000)⟩,
    ⟨areaIndex (2,5,1),true,(398227/1000000)⟩, ⟨areaIndex (2,4,8),true,(424799/1000000)⟩, ⟨areaIndex (0,1,9),true,(86761/250000)⟩,
    ⟨areaIndex (0,1,8),true,(228601/500000)⟩, ⟨areaIndex (0,4,8),true,(244793/500000)⟩, ⟨areaIndex (0,4,1),true,(227689/500000)⟩,
    ⟨areaIndex (0,3,4),true,(496697/1000000)⟩, ⟨areaIndex (0,2,4),true,(1917/4000)⟩, ⟨areaIndex (3,7,8),true,(93153/200000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 44,[22, 593, 36],⟨areaIndex (2,6,8),true,(369551/1000000)⟩⟩, ⟨.polynomial 76,[22, 594, 36],⟨areaIndex (2,7,8),true,(521793/1000000)⟩⟩,
    ⟨.polynomial 45,[591, 585, 41],⟨areaIndex (3,4,8),true,(162823/500000)⟩⟩, ⟨.polynomial 45,[554, 592, 42],⟨areaIndex (3,8,9),false,(54177/500000)⟩⟩,
    ⟨.polynomial 78,[590, 15, 48],⟨areaIndex (3,1,8),true,(721981/1000000)⟩⟩, ⟨.polynomial 4,[553, 588, 31],⟨areaIndex (3,1,9),false,(127557/250000)⟩⟩,
    ⟨.polynomial 47,[592, 25, 572],⟨areaIndex (3,1,9),true,(432619/1000000)⟩⟩, ⟨.polynomial 47,[1, 593, 573],⟨areaIndex (3,7,9),false,(81057/250000)⟩⟩,
    ⟨.polynomial 48,[28, 591, 44],⟨areaIndex (3,6,8),true,(613/2000)⟩⟩, ⟨.polynomial 103,[63, 65, 579],⟨areaIndex (4,5,8),true,(164061/500000)⟩⟩,
    ⟨.polynomial 128,[64, 586, 53],⟨areaIndex (4,5,9),true,(305977/1000000)⟩⟩, ⟨.polynomial 50,[64, 67, 40],⟨areaIndex (4,1,8),true,(118479/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(118479/250000)⟩, ⟨areaIndex (4,5,9),true,(305977/1000000)⟩, ⟨areaIndex (4,5,8),true,(164061/500000)⟩,
    ⟨areaIndex (3,6,8),true,(613/2000)⟩, ⟨areaIndex (3,7,9),false,(81057/250000)⟩, ⟨areaIndex (3,1,9),true,(432619/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(127557/250000)⟩, ⟨areaIndex (3,1,8),true,(721981/1000000)⟩, ⟨areaIndex (3,8,9),false,(54177/500000)⟩,
    ⟨areaIndex (3,4,8),true,(162823/500000)⟩, ⟨areaIndex (2,7,8),true,(521793/1000000)⟩, ⟨areaIndex (2,6,8),true,(369551/1000000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 90,[590, 68, 39],⟨areaIndex (4,7,8),true,(190593/500000)⟩⟩, ⟨.polynomial 119,[591, 589, 31],⟨areaIndex (4,7,9),true,(61851/200000)⟩⟩,
    ⟨.polynomial 51,[633, 20, 632, 30, 574],⟨areaIndex (0,3,1),true,(74667/500000)⟩⟩, ⟨.polynomial 95,[25, 623, 74, 70, 576],⟨areaIndex (0,4,7),true,(168281/1000000)⟩⟩,
    ⟨.polynomial 79,[26, 48, 56, 629, 54],⟨areaIndex (0,2,6),true,(79187/250000)⟩⟩, ⟨.polynomial 129,[76, 24, 57, 1, 579],⟨areaIndex (0,7,8),true,(215307/1000000)⟩⟩,
    ⟨.polynomial 104,[27, 50, 34, 631, 56],⟨areaIndex (0,3,6),true,(159163/500000)⟩⟩, ⟨.polynomial 91,[637, 17, 59, 70, 572],⟨areaIndex (0,2,7),true,(59687/500000)⟩⟩,
    ⟨.polynomial 92,[639, 13, 5, 620, 557],⟨areaIndex (2,3,1),true,(148099/1000000)⟩⟩, ⟨.polynomial 54,[6, 32, 37, 607, 569],⟨areaIndex (0,3,7),true,(143779/1000000)⟩⟩,
    ⟨.polynomial 98,[635, 26, 29, 620, 584],⟨areaIndex (4,6,8),true,(62977/500000)⟩⟩, ⟨.polynomial 130,[32, 10, 7, 20, 61],⟨areaIndex (3,4,7),true,(17087/40000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(17087/40000)⟩, ⟨areaIndex (4,6,8),true,(62977/500000)⟩, ⟨areaIndex (0,3,7),true,(143779/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(148099/1000000)⟩, ⟨areaIndex (0,2,7),true,(59687/500000)⟩, ⟨areaIndex (0,3,6),true,(159163/500000)⟩,
    ⟨areaIndex (0,7,8),true,(215307/1000000)⟩, ⟨areaIndex (0,2,6),true,(79187/250000)⟩, ⟨areaIndex (0,4,7),true,(168281/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(74667/500000)⟩, ⟨areaIndex (4,7,9),true,(61851/200000)⟩, ⟨areaIndex (4,7,8),true,(190593/500000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 106,[32, 14, 31, 606, 37],⟨areaIndex (0,4,5),true,(12751/40000)⟩⟩, ⟨.polynomial 112,[0, 2, 638, 15, 63],⟨areaIndex (4,5,6),true,(123649/1000000)⟩⟩,
    ⟨.polynomial 113,[34, 3, 639, 14, 64],⟨areaIndex (4,1,6),true,(177479/1000000)⟩⟩, ⟨.polynomial 131,[640, 14, 11, 4, 65],⟨areaIndex (4,6,7),true,(24779/250000)⟩⟩,
    ⟨.polynomial 132,[7, 594, 28, 614, 22],⟨areaIndex (2,1,7),true,(123889/1000000)⟩⟩, ⟨.polynomial 80,[32, 17, 30, 611, 585],⟨areaIndex (5,1,8),true,(53233/200000)⟩⟩,
    ⟨.polynomial 17,[616, 56, 25, 596, 24],⟨areaIndex (1,7,8),true,(167487/1000000)⟩⟩, ⟨.polynomial 83,[11, 59, 639, 29, 62],⟨areaIndex (2,5,7),true,(26117/125000)⟩⟩,
    ⟨.polynomial 108,[10, 60, 640, 43, 63],⟨areaIndex (3,5,7),true,(42207/200000)⟩⟩, ⟨.polynomial 60,[9, 599, 619, 19, 25],⟨areaIndex (4,1,7),true,(105617/500000)⟩⟩,
    ⟨.polynomial 133,[1, 600, 620, 49, 26],⟨areaIndex (5,1,7),true,(28527/250000)⟩⟩, ⟨.polynomial 84,[42, 628, 638, 39, 579],⟨areaIndex (0,2,8),true,(548631/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(548631/1000000)⟩, ⟨areaIndex (5,1,7),true,(28527/250000)⟩, ⟨areaIndex (4,1,7),true,(105617/500000)⟩,
    ⟨areaIndex (3,5,7),true,(42207/200000)⟩, ⟨areaIndex (2,5,7),true,(26117/125000)⟩, ⟨areaIndex (1,7,8),true,(167487/1000000)⟩,
    ⟨areaIndex (5,1,8),true,(53233/200000)⟩, ⟨areaIndex (2,1,7),true,(123889/1000000)⟩, ⟨areaIndex (4,6,7),true,(24779/250000)⟩,
    ⟨areaIndex (4,1,6),true,(177479/1000000)⟩, ⟨areaIndex (4,5,6),true,(123649/1000000)⟩, ⟨areaIndex (0,4,5),true,(12751/40000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
  decide +kernel

def areaSteps48 : List Step :=
  [⟨.polynomial 84,[43, 629, 639, 40, 596],⟨areaIndex (4,8,9),true,(144293/1000000)⟩⟩, ⟨.polynomial 84,[597, 581, 640, 41, 630],⟨areaIndex (0,4,8),false,(557431/1000000)⟩⟩,
    ⟨.polynomial 134,[2, 8, 44, 40, 591],⟨areaIndex (0,5,8),true,(462043/1000000)⟩⟩, ⟨.polynomial 109,[3, 68, 45, 38, 592],⟨areaIndex (0,6,8),true,(143357/500000)⟩⟩,
    ⟨.polynomial 110,[0, 633, 643, 39, 600],⟨areaIndex (6,8,9),true,(103561/1000000)⟩⟩, ⟨.polynomial 135,[57, 31, 2, 38, 3],⟨areaIndex (3,5,8),true,(139459/250000)⟩⟩,
    ⟨.polynomial 18,[49, 625, 645, 39, 586],⟨areaIndex (0,3,8),true,(489139/1000000)⟩⟩, ⟨.polynomial 62,[0, 13, 49, 1, 591],⟨areaIndex (0,5,8),true,(240731/500000)⟩⟩,
    ⟨.polynomial 19,[1, 73, 50, 35, 592],⟨areaIndex (0,6,8),true,(144273/500000)⟩⟩, ⟨.polynomial 136,[1, 8, 648, 35, 7],⟨areaIndex (5,8,9),true,(17937/100000)⟩⟩,
    ⟨.polynomial 137,[8, 60, 649, 34, 9],⟨areaIndex (0,1,8),false,(310097/500000)⟩⟩, ⟨.polynomial 101,[29, 10, 650, 34, 9],⟨areaIndex (7,8,9),true,(3729/31250)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3729/31250)⟩, ⟨areaIndex (0,1,8),false,(310097/500000)⟩, ⟨areaIndex (5,8,9),true,(17937/100000)⟩,
    ⟨areaIndex (0,6,8),true,(144273/500000)⟩, ⟨areaIndex (0,5,8),true,(240731/500000)⟩, ⟨areaIndex (0,3,8),true,(489139/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(139459/250000)⟩, ⟨areaIndex (6,8,9),true,(103561/1000000)⟩, ⟨areaIndex (0,6,8),true,(143357/500000)⟩,
    ⟨areaIndex (0,5,8),true,(462043/1000000)⟩, ⟨areaIndex (0,4,8),false,(557431/1000000)⟩, ⟨areaIndex (4,8,9),true,(144293/1000000)⟩] ++ state47

theorem areaSteps48_checked : replay facts clauses state47 areaSteps48 = some state48 := by
  decide +kernel

def areaSteps49 : List Step :=
  [⟨.polynomial 101,[10, 60, 651, 35, 11],⟨areaIndex (0,7,8),false,(162181/500000)⟩⟩, ⟨.polynomial 138,[53, 1, 642, 36, 593],⟨areaIndex (2,7,8),true,(277873/500000)⟩⟩,
    ⟨.polynomial 123,[47, 4, 633, 40, 594],⟨areaIndex (3,5,8),true,(573719/1000000)⟩⟩, ⟨.polynomial 24,[48, 3, 634, 38, 595],⟨areaIndex (3,7,8),true,(119853/250000)⟩⟩,
    ⟨.polynomial 25,[47, 622, 43, 22, 601],⟨areaIndex (1,6,8),true,(197731/1000000)⟩⟩, ⟨.polynomial 64,[2, 22, 1, 23, 601],⟨areaIndex (5,7,8),true,(17473/62500)⟩⟩,
    ⟨.polynomial 26,[45, 23, 2, 1, 602],⟨areaIndex (6,7,8),true,(18263/100000)⟩⟩, ⟨.polynomial 124,[60, 648, 658, 55, 593],⟨areaIndex (1,8,9),true,(202593/1000000)⟩⟩,
    ⟨.polynomial 28,[656, 19, 649, 645, 52],⟨areaIndex (2,4,9),true,(50917/250000)⟩⟩, ⟨.polynomial 126,[0, 11, 650, 46, 601],⟨areaIndex (2,5,9),true,(104819/250000)⟩⟩,
    ⟨.polynomial 116,[1, 17, 651, 634, 602],⟨areaIndex (2,6,9),true,(191877/1000000)⟩⟩, ⟨.polynomial 36,[66, 662],⟨areaIndex (0,3,8),true,(498351/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(498351/1000000)⟩, ⟨areaIndex (2,6,9),true,(191877/1000000)⟩, ⟨areaIndex (2,5,9),true,(104819/250000)⟩,
    ⟨areaIndex (2,4,9),true,(50917/250000)⟩, ⟨areaIndex (1,8,9),true,(202593/1000000)⟩, ⟨areaIndex (6,7,8),true,(18263/100000)⟩,
    ⟨areaIndex (5,7,8),true,(17473/62500)⟩, ⟨areaIndex (1,6,8),true,(197731/1000000)⟩, ⟨areaIndex (3,7,8),true,(119853/250000)⟩,
    ⟨areaIndex (3,5,8),true,(573719/1000000)⟩, ⟨areaIndex (2,7,8),true,(277873/500000)⟩, ⟨areaIndex (0,7,8),false,(162181/500000)⟩] ++ state48

theorem areaSteps49_checked : replay facts clauses state48 areaSteps49 = some state49 := by
  decide +kernel

def areaSteps50 : List Step :=
  [⟨.polynomial 111,[50, 14],⟨areaIndex (3,5,8),true,(591487/1000000)⟩⟩, ⟨.polynomial 39,[609, 5],⟨areaIndex (4,1,8),false,(1846/3125)⟩⟩,
    ⟨.polynomial 88,[49, 14],⟨areaIndex (3,7,8),true,(491233/1000000)⟩⟩, ⟨.polynomial 0,[46, 676, 661],⟨areaIndex (0,2,4),true,(125687/250000)⟩⟩,
    ⟨.polynomial 102,[45, 677, 571],⟨areaIndex (0,3,4),true,(259663/500000)⟩⟩, ⟨.polynomial 41,[49, 671, 31],⟨areaIndex (0,4,1),true,(94503/200000)⟩⟩,
    ⟨.polynomial 42,[679, 21, 43],⟨areaIndex (0,4,8),true,(203/400)⟩⟩, ⟨.polynomial 42,[29, 680, 44],⟨areaIndex (0,6,8),false,(338477/1000000)⟩⟩,
    ⟨.polynomial 139,[676, 674, 33],⟨areaIndex (0,5,1),true,(75027/250000)⟩⟩, ⟨.polynomial 71,[675, 51, 38],⟨areaIndex (0,1,8),true,(237897/500000)⟩⟩,
    ⟨.polynomial 140,[626, 41, 36],⟨areaIndex (2,4,7),false,(655233/1000000)⟩⟩, ⟨.polynomial 73,[14, 664, 34],⟨areaIndex (2,4,8),true,(440961/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(440961/1000000)⟩, ⟨areaIndex (2,4,7),false,(655233/1000000)⟩, ⟨areaIndex (0,1,8),true,(237897/500000)⟩,
    ⟨areaIndex (0,5,1),true,(75027/250000)⟩, ⟨areaIndex (0,6,8),false,(338477/1000000)⟩, ⟨areaIndex (0,4,8),true,(203/400)⟩,
    ⟨areaIndex (0,4,1),true,(94503/200000)⟩, ⟨areaIndex (0,3,4),true,(259663/500000)⟩, ⟨areaIndex (0,2,4),true,(125687/250000)⟩,
    ⟨areaIndex (3,7,8),true,(491233/1000000)⟩, ⟨areaIndex (4,1,8),false,(1846/3125)⟩, ⟨areaIndex (3,5,8),true,(591487/1000000)⟩] ++ state49

theorem areaSteps50_checked : replay facts clauses state49 areaSteps50 = some state50 := by
  decide +kernel

def areaSteps51 : List Step :=
  [⟨.polynomial 74,[40, 43, 37],⟨areaIndex (2,5,1),true,(446933/1000000)⟩⟩, ⟨.polynomial 127,[15, 666, 27],⟨areaIndex (2,5,8),true,(345823/500000)⟩⟩,
    ⟨.polynomial 141,[45, 24, 43],⟨areaIndex (2,1,8),true,(423561/500000)⟩⟩, ⟨.polynomial 141,[628, 46, 44],⟨areaIndex (2,7,8),false,(65291/100000)⟩⟩,
    ⟨.polynomial 44,[17, 669, 35],⟨areaIndex (2,6,8),true,(194219/500000)⟩⟩, ⟨.polynomial 45,[666, 660, 40],⟨areaIndex (3,4,8),true,(330293/1000000)⟩⟩,
    ⟨.polynomial 78,[664, 15, 47],⟨areaIndex (3,1,8),true,(18793/25000)⟩⟩, ⟨.polynomial 78,[627, 665, 48],⟨areaIndex (3,7,8),false,(10793/20000)⟩⟩,
    ⟨.polynomial 4,[628, 663, 24],⟨areaIndex (3,1,9),false,(15767/31250)⟩⟩, ⟨.polynomial 47,[0, 667, 647],⟨areaIndex (3,7,9),false,(19909/62500)⟩⟩,
    ⟨.polynomial 103,[56, 59, 652],⟨areaIndex (4,5,8),true,(342603/1000000)⟩⟩, ⟨.polynomial 50,[56, 60, 30],⟨areaIndex (4,1,8),true,(125291/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,1,8),true,(125291/250000)⟩, ⟨areaIndex (4,5,8),true,(342603/1000000)⟩, ⟨areaIndex (3,7,9),false,(19909/62500)⟩,
    ⟨areaIndex (3,1,9),false,(15767/31250)⟩, ⟨areaIndex (3,7,8),false,(10793/20000)⟩, ⟨areaIndex (3,1,8),true,(18793/25000)⟩,
    ⟨areaIndex (3,4,8),true,(330293/1000000)⟩, ⟨areaIndex (2,6,8),true,(194219/500000)⟩, ⟨areaIndex (2,7,8),false,(65291/100000)⟩,
    ⟨areaIndex (2,1,8),true,(423561/500000)⟩, ⟨areaIndex (2,5,8),true,(345823/500000)⟩, ⟨areaIndex (2,5,1),true,(446933/1000000)⟩] ++ state50

theorem areaSteps51_checked : replay facts clauses state50 areaSteps51 = some state51 := by
  decide +kernel

def areaSteps52 : List Step :=
  [⟨.polynomial 90,[56, 61, 29],⟨areaIndex (4,7,8),true,(4077/10000)⟩⟩, ⟨.polynomial 51,[704, 15, 703, 25, 645],⟨areaIndex (0,3,1),true,(38431/250000)⟩⟩,
    ⟨.polynomial 95,[22, 694, 66, 61, 647],⟨areaIndex (0,4,7),true,(182363/1000000)⟩⟩, ⟨.polynomial 142,[705, 43, 51, 18, 40],⟨areaIndex (0,2,5),true,(13507/40000)⟩⟩,
    ⟨.polynomial 91,[706, 38, 52, 59, 641],⟨areaIndex (0,2,7),true,(126713/1000000)⟩⟩, ⟨.polynomial 143,[645, 643, 17, 16, 14],⟨areaIndex (2,4,5),false,(815203/1000000)⟩⟩,
    ⟨.polynomial 54,[4, 27, 30, 676, 638],⟨areaIndex (0,3,7),true,(1523/10000)⟩⟩, ⟨.polynomial 144,[643, 11, 13, 677, 12],⟨areaIndex (3,4,7),false,(652189/1000000)⟩⟩,
    ⟨.polynomial 93,[642, 12, 31, 678, 13],⟨areaIndex (3,5,7),false,(184521/500000)⟩⟩, ⟨.polynomial 98,[706, 21, 26, 691, 655],⟨areaIndex (4,6,8),true,(16331/125000)⟩⟩,
    ⟨.polynomial 130,[29, 9, 7, 16, 56],⟨areaIndex (3,4,7),true,(97577/200000)⟩⟩, ⟨.polynomial 113,[29, 1, 708, 11, 57],⟨areaIndex (4,1,6),true,(97179/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(97179/500000)⟩, ⟨areaIndex (3,4,7),true,(97577/200000)⟩, ⟨areaIndex (4,6,8),true,(16331/125000)⟩,
    ⟨areaIndex (3,5,7),false,(184521/500000)⟩, ⟨areaIndex (3,4,7),false,(652189/1000000)⟩, ⟨areaIndex (0,3,7),true,(1523/10000)⟩,
    ⟨areaIndex (2,4,5),false,(815203/1000000)⟩, ⟨areaIndex (0,2,7),true,(126713/1000000)⟩, ⟨areaIndex (0,2,5),true,(13507/40000)⟩,
    ⟨areaIndex (0,4,7),true,(182363/1000000)⟩, ⟨areaIndex (0,3,1),true,(38431/250000)⟩, ⟨areaIndex (4,7,8),true,(4077/10000)⟩] ++ state51

theorem areaSteps52_checked : replay facts clauses state51 areaSteps52 = some state52 := by
  decide +kernel

def areaSteps53 : List Step :=
  [⟨.polynomial 145,[694, 12, 24, 0, 652],⟨areaIndex (4,6,8),true,(133601/1000000)⟩⟩, ⟨.polynomial 121,[679, 12, 14, 63, 35],⟨areaIndex (4,5,7),true,(23337/125000)⟩⟩,
    ⟨.polynomial 146,[10, 68, 29, 24, 653],⟨areaIndex (0,5,8),true,(241433/500000)⟩⟩, ⟨.polynomial 147,[26, 16, 25, 681, 9],⟨areaIndex (5,1,8),true,(53347/200000)⟩⟩,
    ⟨.polynomial 148,[718, 0, 31, 25, 53],⟨areaIndex (2,5,1),true,(224957/500000)⟩⟩, ⟨.polynomial 80,[0, 17, 26, 683, 657],⟨areaIndex (5,1,8),true,(12289/40000)⟩⟩,
    ⟨.polynomial 83,[13, 48, 710, 52, 53],⟨areaIndex (2,5,7),true,(53711/200000)⟩⟩, ⟨.polynomial 59,[12, 5, 711, 8, 10],⟨areaIndex (0,4,7),true,(49999/250000)⟩⟩,
    ⟨.polynomial 149,[13, 19, 0, 41, 12],⟨areaIndex (0,7,8),true,(61461/250000)⟩⟩, ⟨.polynomial 150,[2, 20, 55, 7, 34],⟨areaIndex (5,7,8),true,(325449/1000000)⟩⟩,
    ⟨.polynomial 151,[692, 58, 43, 672, 24],⟨areaIndex (1,7,8),true,(35651/200000)⟩⟩, ⟨.polynomial 152,[47, 700, 710, 708, 667],⟨areaIndex (3,8,9),true,(93317/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(93317/1000000)⟩, ⟨areaIndex (1,7,8),true,(35651/200000)⟩, ⟨areaIndex (5,7,8),true,(325449/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(61461/250000)⟩, ⟨areaIndex (0,4,7),true,(49999/250000)⟩, ⟨areaIndex (2,5,7),true,(53711/200000)⟩,
    ⟨areaIndex (5,1,8),true,(12289/40000)⟩, ⟨areaIndex (2,5,1),true,(224957/500000)⟩, ⟨areaIndex (5,1,8),true,(53347/200000)⟩,
    ⟨areaIndex (0,5,8),true,(241433/500000)⟩, ⟨areaIndex (4,5,7),true,(23337/125000)⟩, ⟨areaIndex (4,6,8),true,(133601/1000000)⟩] ++ state52

theorem areaSteps53_checked : replay facts clauses state52 areaSteps53 = some state53 := by
  decide +kernel

def areaSteps54 : List Step :=
  [⟨.polynomial 153,[72, 25, 9, 36, 70],⟨areaIndex (2,5,8),true,(71917/100000)⟩⟩, ⟨.polynomial 154,[73, 25, 39, 37, 662],⟨areaIndex (0,4,8),true,(256681/500000)⟩⟩,
    ⟨.polynomial 84,[0, 703, 713, 38, 654],⟨areaIndex (0,2,8),true,(572593/1000000)⟩⟩, ⟨.polynomial 84,[671, 655, 714, 39, 704],⟨areaIndex (0,4,8),false,(541269/1000000)⟩⟩,
    ⟨.polynomial 134,[1, 10, 42, 3, 665],⟨areaIndex (0,5,8),true,(27433/50000)⟩⟩, ⟨.polynomial 155,[2, 683, 0, 36, 45],⟨areaIndex (2,5,8),true,(78697/100000)⟩⟩,
    ⟨.polynomial 155,[46, 668, 3, 684, 37],⟨areaIndex (0,5,8),false,(80491/125000)⟩⟩, ⟨.polynomial 156,[4, 9, 10, 1, 39],⟨areaIndex (0,5,8),true,(72717/125000)⟩⟩,
    ⟨.polynomial 109,[5, 63, 46, 39, 669],⟨areaIndex (0,6,8),true,(15781/50000)⟩⟩, ⟨.polynomial 109,[6, 64, 47, 40, 49],⟨areaIndex (2,1,8),true,(22013/25000)⟩⟩,
    ⟨.polynomial 157,[7, 11, 13, 0, 42],⟨areaIndex (0,1,8),true,(243937/500000)⟩⟩, ⟨.polynomial 135,[59, 36, 3, 41, 7],⟨areaIndex (3,5,8),true,(83803/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(83803/125000)⟩, ⟨areaIndex (0,1,8),true,(243937/500000)⟩, ⟨areaIndex (2,1,8),true,(22013/25000)⟩,
    ⟨areaIndex (0,6,8),true,(15781/50000)⟩, ⟨areaIndex (0,5,8),true,(72717/125000)⟩, ⟨areaIndex (0,5,8),false,(80491/125000)⟩,
    ⟨areaIndex (2,5,8),true,(78697/100000)⟩, ⟨areaIndex (0,5,8),true,(27433/50000)⟩, ⟨areaIndex (0,4,8),false,(541269/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(572593/1000000)⟩, ⟨areaIndex (0,4,8),true,(256681/500000)⟩, ⟨areaIndex (2,5,8),true,(71917/100000)⟩] ++ state53

theorem areaSteps54_checked : replay facts clauses state53 areaSteps54 = some state54 := by
  decide +kernel

def areaSteps55 : List Step :=
  [⟨.polynomial 158,[60, 23, 3, 42, 8],⟨areaIndex (3,6,8),true,(63121/200000)⟩⟩, ⟨.polynomial 159,[61, 36, 16, 43, 41],⟨areaIndex (0,4,8),true,(526967/1000000)⟩⟩,
    ⟨.polynomial 18,[0, 14, 725, 44, 666],⟨areaIndex (0,3,8),true,(515433/1000000)⟩⟩, ⟨.polynomial 62,[0, 21, 4, 3, 671],⟨areaIndex (0,5,8),true,(606691/1000000)⟩⟩,
    ⟨.polynomial 62,[9, 672, 1, 22, 5],⟨areaIndex (3,5,8),false,(731493/1000000)⟩⟩, ⟨.polynomial 160,[2, 695, 1, 4, 57],⟨areaIndex (3,5,8),true,(141463/200000)⟩⟩,
    ⟨.polynomial 160,[58, 1, 3, 696, 5],⟨areaIndex (0,5,8),false,(632621/1000000)⟩⟩, ⟨.polynomial 161,[4, 21, 22, 1, 47],⟨areaIndex (0,5,8),true,(63307/100000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63307/100000)⟩, ⟨areaIndex (0,5,8),false,(632621/1000000)⟩, ⟨areaIndex (3,5,8),true,(141463/200000)⟩,
    ⟨areaIndex (3,5,8),false,(731493/1000000)⟩, ⟨areaIndex (0,5,8),true,(606691/1000000)⟩, ⟨areaIndex (0,3,8),true,(515433/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(526967/1000000)⟩, ⟨areaIndex (3,6,8),true,(63121/200000)⟩] ++ state54

theorem areaSteps55_checked : replay facts clauses state54 areaSteps55 = some state55 := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,5,8)) (low := (63307/100000)) (high := (632621/1000000)) hb55
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
