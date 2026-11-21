module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarRelations
public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Rows.Rmmpmpmmpmp

/-! Scalar-area row `rmmpmpmmpmp` of the six-contact IIRR proof. -/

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


namespace rmmpmpmmpmp

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (4,8,9),false,(31/200)⟩, ⟨areaIndex (4,7,8),false,(13812825666721/21480739000000)⟩,
    ⟨areaIndex (4,1,8),false,(751411663/1024600000)⟩, ⟨areaIndex (4,5,1),false,(2023/8963)⟩, ⟨areaIndex (3,8,9),false,(31/200)⟩,
    ⟨areaIndex (3,7,8),false,(453670419089/658301000000)⟩, ⟨areaIndex (3,1,8),false,(31405357/39250000)⟩, ⟨areaIndex (3,5,8),false,(1180877267/1570000000)⟩,
    ⟨areaIndex (3,4,8),false,(341/1000)⟩, ⟨areaIndex (3,4,1),false,(241351/250000)⟩, ⟨areaIndex (3,4,5),false,(8713481/10000000)⟩,
    ⟨areaIndex (2,1,8),false,(1482528013/1570000000)⟩, ⟨areaIndex (2,5,8),false,(8963/10000)⟩, ⟨areaIndex (2,4,1),false,(9903559/10000000)⟩,
    ⟨areaIndex (2,4,5),false,(8963/10000)⟩, ⟨areaIndex (0,5,8),false,(4193/5123)⟩, ⟨areaIndex (0,4,1),false,(4193/5123)⟩,
    ⟨areaIndex (0,4,5),false,(34759349289/45917449000)⟩, ⟨areaIndex (0,3,8),false,(768362207/1393375000)⟩, ⟨areaIndex (0,3,1),false,(322861/640375)⟩,
    ⟨areaIndex (0,3,5),false,(77/125)⟩, ⟨areaIndex (0,3,4),false,(7016953/8875000)⟩, ⟨areaIndex (0,2,8),false,(8211687447/13933750000)⟩,
    ⟨areaIndex (0,2,4),false,(43477363/64397000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(279/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,1,7),true,(93/1000)⟩, ⟨areaIndex (4,1,6),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,1),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,1,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,1),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,1),true,(347/500)⟩,
    ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,1),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,1),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,1),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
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
    cap_seed hs (4,5,1) true ((2023/8963)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC028 p),
    cap_seed hs (3,8,9) true ((31/200)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC032 p),
    cap_seed hs (3,7,8) false ((453670419089/658301000000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC016 p),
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
    cap_seed hs (0,2,4) true ((43477363/64397000)) (by decide) (by decide +kernel) (by norm_num [sgArea,Bracket.eval]; exact capC004 p),
    cost_seed p.domain hs (7,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (6,7,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (1,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,7,8) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,6,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,1,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (4,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,1,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,7) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,5,1) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (3,4,5) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,8,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,5,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,8) false [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,9) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,8) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (2,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,8,9) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,9) false [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,7) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,5,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,8) false [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,7) true [6] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,6) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,1) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,4,5) true [6, 7] ((347/500)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,5) true [7] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,3,4) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,8) true [9] ((279/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,1) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    cost_seed p.domain hs (0,2,3) true [] ((93/1000)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), List.forall_mem_nil _⟩

def rel0 : Relation := (.fan (0,2,8) 9)

def clause0 : Clause := [(rel0.index facts true).getD []]

def rel1 : Relation := (.fan (0,3,8) 9)

def clause1 : Clause := [(rel1.index facts true).getD []]

def rel2 : Relation := (.fan (0,4,5) 7)

def clause2 : Clause := [(rel2.index facts true).getD []]

def rel3 : Relation := (.fan (0,4,1) 6)

def clause3 : Clause := [(rel3.index facts true).getD []]

def rel4 : Relation := (.fan (3,1,8) 9)

def clause4 : Clause := [(rel4.index facts false).getD []]

def rel5 : Relation := (.plucker ⟨0,2,3,4,1⟩)

def clause5 : Clause := [(rel5.index facts false).getD []]

def rel6 : Relation := (.plucker ⟨0,2,4,5,1⟩)

def clause6 : Clause := [(rel6.index facts false).getD []]

def rel7 : Relation := (.plucker ⟨0,2,4,5,8⟩)

def clause7 : Clause := [(rel7.index facts false).getD []]

def rel8 : Relation := (.plucker ⟨0,2,4,1,8⟩)

def clause8 : Clause := [(rel8.index facts false).getD []]

def rel9 : Relation := (.plucker ⟨0,4,5,1,7⟩)

def clause9 : Clause := [(rel9.index facts false).getD []]

def rel10 : Relation := (.plucker ⟨2,0,3,4,1⟩)

def clause10 : Clause := [(rel10.index facts true).getD []]

def rel11 : Relation := (.plucker ⟨2,0,4,1,8⟩)

def clause11 : Clause := [(rel11.index facts true).getD []]

def rel12 : Relation := (.plucker ⟨3,0,2,5,9⟩)

def clause12 : Clause := [(rel12.index facts true).getD []]

def rel13 : Relation := (.plucker ⟨3,0,4,1,8⟩)

def clause13 : Clause := [(rel13.index facts true).getD []]

def rel14 : Relation := (.plucker ⟨3,2,4,1,9⟩)

def clause14 : Clause := [(rel14.index facts true).getD []]

def rel15 : Relation := (.plucker ⟨3,4,5,8,9⟩)

def clause15 : Clause := [(rel15.index facts false).getD []]

def rel16 : Relation := (.plucker ⟨3,4,1,8,9⟩)

def clause16 : Clause := [(rel16.index facts false).getD []]

def rel17 : Relation := (.plucker ⟨4,0,2,5,1⟩)

def clause17 : Clause := [(rel17.index facts true).getD []]

def rel18 : Relation := (.plucker ⟨4,0,3,5,1⟩)

def clause18 : Clause := [(rel18.index facts true).getD []]

def rel19 : Relation := (.plucker ⟨4,0,3,5,8⟩)

def clause19 : Clause := [(rel19.index facts false).getD []]

def rel20 : Relation := (.plucker ⟨4,0,5,1,8⟩)

def clause20 : Clause := [(rel20.index facts false).getD []]

def rel21 : Relation := (.plucker ⟨4,0,1,6,7⟩)

def clause21 : Clause := [(rel21.index facts false).getD []]

def rel22 : Relation := (.plucker ⟨4,3,1,8,9⟩)

def clause22 : Clause := [(rel22.index facts false).getD []]

def rel23 : Relation := (.plucker ⟨5,0,3,4,7⟩)

def clause23 : Clause := [(rel23.index facts false).getD []]

def rel24 : Relation := (.plucker ⟨1,0,2,3,4⟩)

def clause24 : Clause := [(rel24.index facts false).getD []]

def rel25 : Relation := (.plucker ⟨1,0,3,4,9⟩)

def clause25 : Clause := [(rel25.index facts true).getD []]

def rel26 : Relation := (.plucker ⟨1,0,4,6,7⟩)

def clause26 : Clause := [(rel26.index facts true).getD []]

def rel27 : Relation := (.plucker ⟨7,0,3,4,5⟩)

def clause27 : Clause := [(rel27.index facts true).getD []]

def rel28 : Relation := (.plucker ⟨8,0,2,4,9⟩)

def clause28 : Clause := [(rel28.index facts true).getD []]

def rel29 : Relation := (.plucker ⟨9,0,3,5,8⟩)

def clause29 : Clause := [(rel29.index facts false).getD []]

def rel30 : Relation := (.plucker ⟨9,0,3,1,8⟩)

def clause30 : Clause := [(rel30.index facts false).getD []]

def rel31 : Relation := (.plucker ⟨9,2,3,4,8⟩)

def clause31 : Clause := [(rel31.index facts true).getD []]

def rel32 : Relation := (.quad (3,8,4,5) [6, 9] false)

def clause32 : Clause := [(rel32.index facts true).getD []]

def rel33 : Relation := (.quad (3,8,4,1) [6, 7, 9] true)

def clause33 : Clause := [(rel33.index facts true).getD []]

def rel34 : Relation := (.quad (3,8,4,7) [6, 9] false)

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

def terms37 : SignedPoly := [(-5,[(7,9,3)]), (-3,[(7,9,4)]), (-3,[(7,9,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply signed_clause hs terms37 _ (by decide +kernel)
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
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval] at hb ⊢
  linarith only [hb]

def rel38 : Relation := (.fan (0,3,5) 7)

def clause38 : Clause := [(rel38.index facts true).getD []]

def rel39 : Relation := (.fan (2,4,8) 9)

def clause39 : Clause := [(rel39.index facts false).getD []]

def rel40 : Relation := (.fan (2,5,8) 9)

def clause40 : Clause := [(rel40.index facts false).getD []]

def rel41 : Relation := (.fan (2,1,8) 9)

def clause41 : Clause := [(rel41.index facts false).getD []]

def rel42 : Relation := (.fan (3,4,1) 7)

def clause42 : Clause := [(rel42.index facts true).getD []]

def rel43 : Relation := (.fan (3,5,8) 9)

def clause43 : Clause := [(rel43.index facts false).getD []]

def rel44 : Relation := (.fan (3,7,8) 9)

def clause44 : Clause := [(rel44.index facts false).getD []]

def rel45 : Relation := (.plucker ⟨0,3,4,5,8⟩)

def clause45 : Clause := [(rel45.index facts false).getD []]

def rel46 : Relation := (.plucker ⟨3,0,4,8,9⟩)

def clause46 : Clause := [(rel46.index facts true).getD []]

def rel47 : Relation := (.plucker ⟨4,0,2,5,8⟩)

def clause47 : Clause := [(rel47.index facts false).getD []]

def rel48 : Relation := (.plucker ⟨4,0,3,1,8⟩)

def clause48 : Clause := [(rel48.index facts false).getD []]

def rel49 : Relation := (.plucker ⟨4,0,6,7,8⟩)

def clause49 : Clause := [(rel49.index facts true).getD []]

def rel50 : Relation := (.plucker ⟨4,2,3,8,9⟩)

def clause50 : Clause := [(rel50.index facts true).getD []]

def rel51 : Relation := (.plucker ⟨7,0,3,4,8⟩)

def clause51 : Clause := [(rel51.index facts true).getD []]

def rel52 : Relation := (.plucker ⟨8,0,3,4,9⟩)

def clause52 : Clause := [(rel52.index facts true).getD []]

def rel53 : Relation := (.plucker ⟨8,0,3,7,9⟩)

def clause53 : Clause := [(rel53.index facts true).getD []]

def rel54 : Relation := (.plucker ⟨9,2,4,7,8⟩)

def clause54 : Clause := [(rel54.index facts false).getD []]

def rel55 : Relation := (.plucker ⟨9,3,4,7,8⟩)

def clause55 : Clause := [(rel55.index facts false).getD []]

def rel56 : Relation := (.fan (2,7,8) 9)

def clause56 : Clause := [(rel56.index facts false).getD []]

def rel57 : Relation := (.fan (3,4,8) 9)

def clause57 : Clause := [(rel57.index facts false).getD []]

def rel58 : Relation := (.fan (4,7,8) 6)

def clause58 : Clause := [(rel58.index facts true).getD []]

def rel59 : Relation := (.plucker ⟨0,3,4,5,7⟩)

def clause59 : Clause := [(rel59.index facts true).getD []]

def rel60 : Relation := (.plucker ⟨0,4,5,8,9⟩)

def clause60 : Clause := [(rel60.index facts true).getD []]

def rel61 : Relation := (.plucker ⟨3,0,2,1,8⟩)

def clause61 : Clause := [(rel61.index facts true).getD []]

def rel62 : Relation := (.plucker ⟨3,0,2,7,9⟩)

def clause62 : Clause := [(rel62.index facts true).getD []]

def rel63 : Relation := (.plucker ⟨4,0,2,7,8⟩)

def clause63 : Clause := [(rel63.index facts false).getD []]

def rel64 : Relation := (.plucker ⟨5,0,2,4,8⟩)

def clause64 : Clause := [(rel64.index facts true).getD []]

def rel65 : Relation := (.plucker ⟨5,0,3,4,8⟩)

def clause65 : Clause := [(rel65.index facts true).getD []]

def rel66 : Relation := (.plucker ⟨9,0,2,3,4⟩)

def clause66 : Clause := [(rel66.index facts true).getD []]

def rel67 : Relation := (.plucker ⟨9,0,3,7,8⟩)

def clause67 : Clause := [(rel67.index facts false).getD []]

def rel68 : Relation := (.plucker ⟨4,0,2,1,8⟩)

def clause68 : Clause := [(rel68.index facts false).getD []]

def rel69 : Relation := (.plucker ⟨8,0,3,1,9⟩)

def clause69 : Clause := [(rel69.index facts true).getD []]

def rel70 : Relation := (.plucker ⟨9,0,2,5,8⟩)

def clause70 : Clause := [(rel70.index facts false).getD []]

def rel71 : Relation := (.plucker ⟨1,0,2,4,8⟩)

def clause71 : Clause := [(rel71.index facts true).getD []]

def rel72 : Relation := (.plucker ⟨7,0,4,6,9⟩)

def clause72 : Clause := [(rel72.index facts true).getD []]

def rel73 : Relation := (.fan (0,4,7) 6)

def clause73 : Clause := [(rel73.index facts true).getD []]

def rel74 : Relation := (.plucker ⟨4,0,3,7,8⟩)

def clause74 : Clause := [(rel74.index facts false).getD []]

def rel75 : Relation := (.plucker ⟨4,0,6,7,9⟩)

def clause75 : Clause := [(rel75.index facts true).getD []]

def rel76 : Relation := (.plucker ⟨8,0,2,1,9⟩)

def clause76 : Clause := [(rel76.index facts true).getD []]

def rel77 : Relation := (.fan (4,7,9) 6)

def clause77 : Clause := [(rel77.index facts true).getD []]

def rel78 : Relation := (.plucker ⟨1,3,4,5,8⟩)

def clause78 : Clause := [(rel78.index facts false).getD []]

def rel79 : Relation := (.plucker ⟨9,0,2,7,8⟩)

def clause79 : Clause := [(rel79.index facts false).getD []]

def rel80 : Relation := (.plucker ⟨5,0,2,1,8⟩)

def clause80 : Clause := [(rel80.index facts false).getD []]

def rel81 : Relation := (.plucker ⟨2,0,5,1,8⟩)

def clause81 : Clause := [(rel81.index facts true).getD []]

def rel82 : Relation := (.plucker ⟨5,0,4,8,9⟩)

def clause82 : Clause := [(rel82.index facts true).getD []]

def rel83 : Relation := (.plucker ⟨9,2,3,4,5⟩)

def clause83 : Clause := [(rel83.index facts false).getD []]

def rel84 : Relation := (.plucker ⟨9,2,3,5,8⟩)

def clause84 : Clause := [(rel84.index facts true).getD []]

def rel85 : Relation := (.plucker ⟨4,3,5,7,8⟩)

def clause85 : Clause := [(rel85.index facts true).getD []]

def rel86 : Relation := (.fan (0,5,8) 7)

def clause86 : Clause := [(rel86.index facts false).getD []]

def rel87 : Relation := (.plucker ⟨8,3,4,5,7⟩)

def clause87 : Clause := [(rel87.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87]

theorem clauses_hold (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs rel0 true (by decide) (by decide +kernel),
    equation_clause hs rel1 true (by decide) (by decide +kernel),
    equation_clause hs rel2 true (by decide) (by decide +kernel),
    equation_clause hs rel3 true (by decide) (by decide +kernel),
    equation_clause hs rel4 false (by decide) (by decide +kernel),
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
    equation_clause hs rel15 false (by decide) (by decide +kernel),
    equation_clause hs rel16 false (by decide) (by decide +kernel),
    equation_clause hs rel17 true (by decide) (by decide +kernel),
    equation_clause hs rel18 true (by decide) (by decide +kernel),
    equation_clause hs rel19 false (by decide) (by decide +kernel),
    equation_clause hs rel20 false (by decide) (by decide +kernel),
    equation_clause hs rel21 false (by decide) (by decide +kernel),
    equation_clause hs rel22 false (by decide) (by decide +kernel),
    equation_clause hs rel23 false (by decide) (by decide +kernel),
    equation_clause hs rel24 false (by decide) (by decide +kernel),
    equation_clause hs rel25 true (by decide) (by decide +kernel),
    equation_clause hs rel26 true (by decide) (by decide +kernel),
    equation_clause hs rel27 true (by decide) (by decide +kernel),
    equation_clause hs rel28 true (by decide) (by decide +kernel),
    equation_clause hs rel29 false (by decide) (by decide +kernel),
    equation_clause hs rel30 false (by decide) (by decide +kernel),
    equation_clause hs rel31 true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,1) [6, 7, 9] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,7) [6, 9] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,7,9,8) [6] false (by decide +kernel),
    clause36_holds p hs,
    clause37_holds p hs,
    equation_clause hs rel38 true (by decide) (by decide +kernel),
    equation_clause hs rel39 false (by decide) (by decide +kernel),
    equation_clause hs rel40 false (by decide) (by decide +kernel),
    equation_clause hs rel41 false (by decide) (by decide +kernel),
    equation_clause hs rel42 true (by decide) (by decide +kernel),
    equation_clause hs rel43 false (by decide) (by decide +kernel),
    equation_clause hs rel44 false (by decide) (by decide +kernel),
    equation_clause hs rel45 false (by decide) (by decide +kernel),
    equation_clause hs rel46 true (by decide) (by decide +kernel),
    equation_clause hs rel47 false (by decide) (by decide +kernel),
    equation_clause hs rel48 false (by decide) (by decide +kernel),
    equation_clause hs rel49 true (by decide) (by decide +kernel),
    equation_clause hs rel50 true (by decide) (by decide +kernel),
    equation_clause hs rel51 true (by decide) (by decide +kernel),
    equation_clause hs rel52 true (by decide) (by decide +kernel),
    equation_clause hs rel53 true (by decide) (by decide +kernel),
    equation_clause hs rel54 false (by decide) (by decide +kernel),
    equation_clause hs rel55 false (by decide) (by decide +kernel),
    equation_clause hs rel56 false (by decide) (by decide +kernel),
    equation_clause hs rel57 false (by decide) (by decide +kernel),
    equation_clause hs rel58 true (by decide) (by decide +kernel),
    equation_clause hs rel59 true (by decide) (by decide +kernel),
    equation_clause hs rel60 true (by decide) (by decide +kernel),
    equation_clause hs rel61 true (by decide) (by decide +kernel),
    equation_clause hs rel62 true (by decide) (by decide +kernel),
    equation_clause hs rel63 false (by decide) (by decide +kernel),
    equation_clause hs rel64 true (by decide) (by decide +kernel),
    equation_clause hs rel65 true (by decide) (by decide +kernel),
    equation_clause hs rel66 true (by decide) (by decide +kernel),
    equation_clause hs rel67 false (by decide) (by decide +kernel),
    equation_clause hs rel68 false (by decide) (by decide +kernel),
    equation_clause hs rel69 true (by decide) (by decide +kernel),
    equation_clause hs rel70 false (by decide) (by decide +kernel),
    equation_clause hs rel71 true (by decide) (by decide +kernel),
    equation_clause hs rel72 true (by decide) (by decide +kernel),
    equation_clause hs rel73 true (by decide) (by decide +kernel),
    equation_clause hs rel74 false (by decide) (by decide +kernel),
    equation_clause hs rel75 true (by decide) (by decide +kernel),
    equation_clause hs rel76 true (by decide) (by decide +kernel),
    equation_clause hs rel77 true (by decide) (by decide +kernel),
    equation_clause hs rel78 false (by decide) (by decide +kernel),
    equation_clause hs rel79 false (by decide) (by decide +kernel),
    equation_clause hs rel80 false (by decide) (by decide +kernel),
    equation_clause hs rel81 true (by decide) (by decide +kernel),
    equation_clause hs rel82 true (by decide) (by decide +kernel),
    equation_clause hs rel83 false (by decide) (by decide +kernel),
    equation_clause hs rel84 true (by decide) (by decide +kernel),
    equation_clause hs rel85 true (by decide) (by decide +kernel),
    equation_clause hs rel86 false (by decide) (by decide +kernel),
    equation_clause hs rel87 false (by decide) (by decide +kernel), List.forall_mem_nil _⟩

def areaSteps0 : List Step :=
  [⟨.polynomial 0,[26, 59, 52],⟨areaIndex (0,2,9),false,(201669/500000)⟩⟩, ⟨.polynomial 1,[23, 60, 42],⟨areaIndex (0,3,9),false,(1142/3125)⟩⟩,
    ⟨.polynomial 2,[23, 63, 41],⟨areaIndex (0,4,7),false,(570997/1000000)⟩⟩, ⟨.polynomial 2,[24, 67, 64],⟨areaIndex (4,5,7),false,(384997/1000000)⟩⟩,
    ⟨.polynomial 3,[24, 69, 41],⟨areaIndex (0,1,6),false,(316233/500000)⟩⟩, ⟨.polynomial 4,[15, 46, 36],⟨areaIndex (3,1,9),false,(614137/1000000)⟩⟩,
    ⟨.polynomial 5,[79, 72, 78, 76, 29],⟨areaIndex (0,2,4),true,(145169/1000000)⟩⟩, ⟨.polynomial 5,[80, 73, 79, 77, 34],⟨areaIndex (0,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 6,[1, 70, 80, 75, 28],⟨areaIndex (0,2,5),true,(11919/125000)⟩⟩, ⟨.polynomial 7,[0, 72, 80, 76, 28],⟨areaIndex (0,2,4),true,(123703/500000)⟩⟩,
    ⟨.polynomial 7,[1, 73, 81, 77, 37],⟨areaIndex (0,5,8),true,(11997/40000)⟩⟩, ⟨.polynomial 8,[83, 74, 82, 77, 38],⟨areaIndex (0,1,8),true,(299601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(299601/1000000)⟩, ⟨areaIndex (0,5,8),true,(11997/40000)⟩, ⟨areaIndex (0,2,4),true,(123703/500000)⟩,
    ⟨areaIndex (0,2,5),true,(11919/125000)⟩, ⟨areaIndex (0,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,2,4),true,(145169/1000000)⟩,
    ⟨areaIndex (3,1,9),false,(614137/1000000)⟩, ⟨areaIndex (0,1,6),false,(316233/500000)⟩, ⟨areaIndex (4,5,7),false,(384997/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(570997/1000000)⟩, ⟨areaIndex (0,3,9),false,(1142/3125)⟩, ⟨areaIndex (0,2,9),false,(201669/500000)⟩] ++ seeds

theorem areaSteps0_checked : replay facts clauses seeds areaSteps0 = some state0 := by
  decide +kernel

def areaSteps1 : List Step :=
  [⟨.polynomial 9,[78, 73, 76, 74, 33],⟨areaIndex (0,1,7),true,(7471/62500)⟩⟩, ⟨.polynomial 10,[86, 68, 85, 71, 40],⟨areaIndex (2,3,1),true,(108407/1000000)⟩⟩,
    ⟨.polynomial 11,[86, 68, 85, 69, 41],⟨areaIndex (2,1,8),true,(325223/1000000)⟩⟩, ⟨.polynomial 12,[88, 58, 84, 71, 13],⟨areaIndex (2,3,5),true,(94669/1000000)⟩⟩,
    ⟨.polynomial 13,[8, 64, 84, 66, 26],⟨areaIndex (0,3,4),true,(279791/1000000)⟩⟩, ⟨.polynomial 13,[9, 65, 85, 67, 42],⟨areaIndex (3,1,8),true,(283151/1000000)⟩⟩,
    ⟨.polynomial 14,[4, 65, 74, 68, 12],⟨areaIndex (2,3,4),true,(12151/100000)⟩⟩, ⟨.polynomial 15,[70, 60, 66, 63, 31],⟨areaIndex (3,5,9),true,(152181/1000000)⟩⟩,
    ⟨.polynomial 16,[70, 61, 67, 2, 32],⟨areaIndex (3,1,9),true,(53299/200000)⟩⟩, ⟨.polynomial 17,[88, 76, 48, 28, 41],⟨areaIndex (2,4,5),true,(402279/1000000)⟩⟩,
    ⟨.polynomial 18,[89, 72, 47, 29, 42],⟨areaIndex (3,4,5),true,(370429/1000000)⟩⟩, ⟨.polynomial 19,[6, 61, 90, 71, 37],⟨areaIndex (0,4,8),true,(63019/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(63019/250000)⟩, ⟨areaIndex (3,4,5),true,(370429/1000000)⟩, ⟨areaIndex (2,4,5),true,(402279/1000000)⟩,
    ⟨areaIndex (3,1,9),true,(53299/200000)⟩, ⟨areaIndex (3,5,9),true,(152181/1000000)⟩, ⟨areaIndex (2,3,4),true,(12151/100000)⟩,
    ⟨areaIndex (3,1,8),true,(283151/1000000)⟩, ⟨areaIndex (0,3,4),true,(279791/1000000)⟩, ⟨areaIndex (2,3,5),true,(94669/1000000)⟩,
    ⟨areaIndex (2,1,8),true,(325223/1000000)⟩, ⟨areaIndex (2,3,1),true,(108407/1000000)⟩, ⟨areaIndex (0,1,7),true,(7471/62500)⟩] ++ state0

theorem areaSteps1_checked : replay facts clauses state0 areaSteps1 = some state1 := by
  decide +kernel

def areaSteps2 : List Step :=
  [⟨.polynomial 20,[90, 62, 0, 64, 45],⟨areaIndex (4,1,8),true,(116229/1000000)⟩⟩, ⟨.polynomial 21,[91, 60, 90, 61, 22],⟨areaIndex (4,1,6),true,(128181/1000000)⟩⟩,
    ⟨.polynomial 22,[76, 59, 73, 1, 38],⟨areaIndex (4,1,9),true,(220971/1000000)⟩⟩, ⟨.polynomial 23,[94, 72, 88, 4, 51],⟨areaIndex (4,5,7),true,(160701/1000000)⟩⟩,
    ⟨.polynomial 24,[100, 78, 94, 14, 45],⟨areaIndex (0,3,1),true,(141137/1000000)⟩⟩, ⟨.polynomial 25,[0, 2, 95, 8, 42],⟨areaIndex (0,1,9),true,(5597/25000)⟩⟩,
    ⟨.polynomial 26,[96, 62, 17, 4, 25],⟨areaIndex (4,1,7),true,(63137/500000)⟩⟩, ⟨.polynomial 27,[95, 76, 92, 80, 27],⟨areaIndex (0,3,7),true,(13479/100000)⟩⟩,
    ⟨.polynomial 28,[8, 84, 91, 86, 36],⟨areaIndex (0,2,8),true,(63729/200000)⟩⟩, ⟨.polynomial 29,[93, 74, 92, 13, 31],⟨areaIndex (5,8,9),true,(10973/100000)⟩⟩,
    ⟨.polynomial 30,[4, 75, 93, 13, 32],⟨areaIndex (1,8,9),true,(62397/500000)⟩⟩, ⟨.polynomial 31,[91, 68, 87, 82, 43],⟨areaIndex (2,4,9),true,(279/2500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(279/2500)⟩, ⟨areaIndex (1,8,9),true,(62397/500000)⟩, ⟨areaIndex (5,8,9),true,(10973/100000)⟩,
    ⟨areaIndex (0,2,8),true,(63729/200000)⟩, ⟨areaIndex (0,3,7),true,(13479/100000)⟩, ⟨areaIndex (4,1,7),true,(63137/500000)⟩,
    ⟨areaIndex (0,1,9),true,(5597/25000)⟩, ⟨areaIndex (0,3,1),true,(141137/1000000)⟩, ⟨areaIndex (4,5,7),true,(160701/1000000)⟩,
    ⟨areaIndex (4,1,9),true,(220971/1000000)⟩, ⟨areaIndex (4,1,6),true,(128181/1000000)⟩, ⟨areaIndex (4,1,8),true,(116229/1000000)⟩] ++ state1

theorem areaSteps2_checked : replay facts clauses state1 areaSteps2 = some state2 := by
  decide +kernel

def areaSteps3 : List Step :=
  [⟨.polynomial 32,[48],⟨areaIndex (3,4,5),true,(403/1000)⟩⟩, ⟨.polynomial 33,[43],⟨areaIndex (3,1,8),true,(288607/1000000)⟩⟩,
    ⟨.polynomial 33,[48],⟨areaIndex (4,1,8),true,(221841/1000000)⟩⟩, ⟨.polynomial 34,[51],⟨areaIndex (3,4,7),true,(403/1000)⟩⟩,
    ⟨.polynomial 35,[44],⟨areaIndex (4,7,9),true,(147/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[114, 31, 8, 44, 43, 42, 41],⟨areaIndex (0,2,9),true,(3933/20000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[111, 109, 31, 45, 44, 43, 42],⟨areaIndex (0,5,9),true,(6217/15625)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[14, 109, 31, 46, 45, 44, 43],⟨areaIndex (0,1,9),true,(67027/200000)⟩⟩,
    ⟨.polynomial 36,[20, 103],⟨areaIndex (0,3,8),true,(71169/200000)⟩⟩, ⟨.polynomial 36,[67, 104],⟨areaIndex (0,4,8),false,(578067/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[30, 24, 99, 49, 48, 47, 46],⟨areaIndex (2,5,9),true,(114417/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[33, 102, 32, 50, 49, 48, 47],⟨areaIndex (2,1,9),true,(65449/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(65449/200000)⟩, ⟨areaIndex (2,5,9),true,(114417/500000)⟩, ⟨areaIndex (0,4,8),false,(578067/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(71169/200000)⟩, ⟨areaIndex (0,1,9),true,(67027/200000)⟩, ⟨areaIndex (0,5,9),true,(6217/15625)⟩,
    ⟨areaIndex (0,2,9),true,(3933/20000)⟩, ⟨areaIndex (4,7,9),true,(147/500)⟩, ⟨areaIndex (3,4,7),true,(403/1000)⟩,
    ⟨areaIndex (4,1,8),true,(221841/1000000)⟩, ⟨areaIndex (3,1,8),true,(288607/1000000)⟩, ⟨areaIndex (3,4,5),true,(403/1000)⟩] ++ state2

theorem areaSteps3_checked : replay facts clauses state2 areaSteps3 = some state3 := by
  decide +kernel

def areaSteps4 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[11, 92, 51, 50, 49, 48],⟨areaIndex (3,5,9),true,(93/500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,1, true⟩,[99, 11, 52, 51, 50, 49],⟨areaIndex (3,1,9),true,(267983/1000000)⟩⟩,
    ⟨.polynomial 37,[9, 78],⟨areaIndex (3,7,9),true,(1161/5000)⟩⟩, ⟨.polynomial 0,[9, 110, 103],⟨areaIndex (0,2,8),true,(7653/20000)⟩⟩,
    ⟨.polynomial 38,[20, 113, 97],⟨areaIndex (0,3,5),true,(32079/100000)⟩⟩, ⟨.polynomial 2,[74, 114, 25],⟨areaIndex (0,4,7),false,(7864/15625)⟩⟩,
    ⟨.polynomial 3,[74, 119, 28],⟨areaIndex (0,1,6),false,(119457/200000)⟩⟩, ⟨.polynomial 39,[19, 107, 88],⟨areaIndex (2,4,8),true,(186/625)⟩⟩,
    ⟨.polynomial 40,[9, 108, 22],⟨areaIndex (2,5,8),true,(107891/250000)⟩⟩, ⟨.polynomial 41,[9, 109, 22],⟨areaIndex (2,1,8),true,(545039/1000000)⟩⟩,
    ⟨.polynomial 42,[71, 100, 27],⟨areaIndex (3,4,7),false,(74613/100000)⟩⟩, ⟨.polynomial 43,[10, 100, 25],⟨areaIndex (3,5,8),true,(38873/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(38873/100000)⟩, ⟨areaIndex (3,4,7),false,(74613/100000)⟩, ⟨areaIndex (2,1,8),true,(545039/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(107891/250000)⟩, ⟨areaIndex (2,4,8),true,(186/625)⟩, ⟨areaIndex (0,1,6),false,(119457/200000)⟩,
    ⟨areaIndex (0,4,7),false,(7864/15625)⟩, ⟨areaIndex (0,3,5),true,(32079/100000)⟩, ⟨areaIndex (0,2,8),true,(7653/20000)⟩,
    ⟨areaIndex (3,7,9),true,(1161/5000)⟩, ⟨areaIndex (3,1,9),true,(267983/1000000)⟩, ⟨areaIndex (3,5,9),true,(93/500)⟩] ++ state3

theorem areaSteps4_checked : replay facts clauses state3 areaSteps4 = some state4 := by
  decide +kernel

def areaSteps5 : List Step :=
  [⟨.polynomial 4,[10, 101, 25],⟨areaIndex (3,1,8),true,(485777/1000000)⟩⟩, ⟨.polynomial 4,[71, 102, 26],⟨areaIndex (3,1,9),false,(582343/1000000)⟩⟩,
    ⟨.polynomial 44,[11, 103, 90],⟨areaIndex (3,7,8),true,(2091/5000)⟩⟩, ⟨.polynomial 6,[53, 125, 135, 130, 83],⟨areaIndex (0,2,5),true,(106969/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 40, 12, 131, 83],⟨areaIndex (0,2,4),true,(89351/250000)⟩⟩, ⟨.polynomial 7,[1, 41, 13, 132, 92],⟨areaIndex (0,5,8),true,(216637/500000)⟩⟩,
    ⟨.polynomial 8,[138, 42, 14, 132, 93],⟨areaIndex (0,1,8),true,(214029/500000)⟩⟩, ⟨.polynomial 45,[14, 43, 22, 134, 86],⟨areaIndex (0,3,4),true,(400529/1000000)⟩⟩,
    ⟨.polynomial 10,[141, 123, 140, 49, 95],⟨areaIndex (2,3,1),true,(56167/500000)⟩⟩, ⟨.polynomial 12,[142, 20, 16, 125, 67],⟨areaIndex (2,3,5),true,(128971/1000000)⟩⟩,
    ⟨.polynomial 46,[2, 111, 25, 117, 82],⟨areaIndex (0,3,9),true,(206283/1000000)⟩⟩, ⟨.polynomial 14,[2, 118, 127, 121, 9],⟨areaIndex (2,3,4),true,(128771/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(128771/1000000)⟩, ⟨areaIndex (0,3,9),true,(206283/1000000)⟩, ⟨areaIndex (2,3,5),true,(128971/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(56167/500000)⟩, ⟨areaIndex (0,3,4),true,(400529/1000000)⟩, ⟨areaIndex (0,1,8),true,(214029/500000)⟩,
    ⟨areaIndex (0,5,8),true,(216637/500000)⟩, ⟨areaIndex (0,2,4),true,(89351/250000)⟩, ⟨areaIndex (0,2,5),true,(106969/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(2091/5000)⟩, ⟨areaIndex (3,1,9),false,(582343/1000000)⟩, ⟨areaIndex (3,1,8),true,(485777/1000000)⟩] ++ state4

theorem areaSteps5_checked : replay facts clauses state4 areaSteps5 = some state5 := by
  decide +kernel

def areaSteps6 : List Step :=
  [⟨.polynomial 15,[35, 113, 119, 12, 84],⟨areaIndex (3,5,9),true,(107963/500000)⟩⟩, ⟨.polynomial 16,[123, 114, 120, 12, 85],⟨areaIndex (3,1,9),true,(321757/1000000)⟩⟩,
    ⟨.polynomial 47,[9, 112, 141, 18, 28],⟨areaIndex (2,4,5),true,(6481/15625)⟩⟩, ⟨.polynomial 48,[7, 36, 141, 123, 88],⟨areaIndex (0,4,8),true,(146301/500000)⟩⟩,
    ⟨.polynomial 21,[142, 111, 141, 45, 22],⟨areaIndex (4,1,6),true,(151571/1000000)⟩⟩, ⟨.polynomial 49,[142, 111, 1, 112, 23],⟨areaIndex (4,6,8),true,(105621/1000000)⟩⟩,
    ⟨.polynomial 50,[6, 111, 22, 125, 90],⟨areaIndex (2,4,9),true,(116283/1000000)⟩⟩, ⟨.polynomial 23,[146, 124, 140, 42, 103],⟨areaIndex (4,5,7),true,(82809/500000)⟩⟩,
    ⟨.polynomial 24,[152, 130, 146, 11, 97],⟨areaIndex (0,3,1),true,(143889/1000000)⟩⟩, ⟨.polynomial 26,[147, 113, 68, 4, 26],⟨areaIndex (4,1,7),true,(138393/1000000)⟩⟩,
    ⟨.polynomial 27,[146, 127, 143, 42, 78],⟨areaIndex (0,3,7),true,(20593/125000)⟩⟩, ⟨.polynomial 51,[0, 117, 147, 20, 24],⟨areaIndex (0,7,8),true,(217979/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(217979/1000000)⟩, ⟨areaIndex (0,3,7),true,(20593/125000)⟩, ⟨areaIndex (4,1,7),true,(138393/1000000)⟩,
    ⟨areaIndex (0,3,1),true,(143889/1000000)⟩, ⟨areaIndex (4,5,7),true,(82809/500000)⟩, ⟨areaIndex (2,4,9),true,(116283/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(105621/1000000)⟩, ⟨areaIndex (4,1,6),true,(151571/1000000)⟩, ⟨areaIndex (0,4,8),true,(146301/500000)⟩,
    ⟨areaIndex (2,4,5),true,(6481/15625)⟩, ⟨areaIndex (3,1,9),true,(321757/1000000)⟩, ⟨areaIndex (3,5,9),true,(107963/500000)⟩] ++ state5

theorem areaSteps6_checked : replay facts clauses state5 areaSteps6 = some state6 := by
  decide +kernel

def areaSteps7 : List Step :=
  [⟨.polynomial 52,[8, 125, 143, 132, 106],⟨areaIndex (4,8,9),true,(241/2500)⟩⟩, ⟨.polynomial 53,[1, 126, 144, 22, 107],⟨areaIndex (7,8,9),true,(107291/1000000)⟩⟩,
    ⟨.polynomial 29,[43, 127, 145, 13, 84],⟨areaIndex (5,8,9),true,(9763/62500)⟩⟩, ⟨.polynomial 30,[43, 128, 146, 13, 85],⟨areaIndex (1,8,9),true,(16717/100000)⟩⟩,
    ⟨.polynomial 54,[9, 2, 140, 47, 92],⟨areaIndex (2,7,9),true,(256891/1000000)⟩⟩, ⟨.polynomial 55,[136, 3, 130, 48, 93],⟨areaIndex (3,7,9),true,(120387/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[163, 25, 38, 93, 92, 91, 90],⟨areaIndex (0,2,9),true,(48821/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[38, 158, 25, 94, 93, 92, 91],⟨areaIndex (0,5,9),true,(113313/250000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,1, true⟩,[11, 158, 25, 95, 94, 93, 92],⟨areaIndex (0,1,9),true,(371419/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[10, 157, 9, 96, 95, 94, 93],⟨areaIndex (0,7,9),true,(210423/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[24, 19, 37, 97, 96, 95, 94],⟨areaIndex (2,5,9),true,(57889/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[26, 150, 37, 98, 97, 96, 95],⟨areaIndex (2,1,9),true,(19449/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,1,9),true,(19449/50000)⟩, ⟨areaIndex (2,5,9),true,(57889/200000)⟩, ⟨areaIndex (0,7,9),true,(210423/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(371419/1000000)⟩, ⟨areaIndex (0,5,9),true,(113313/250000)⟩, ⟨areaIndex (0,2,9),true,(48821/200000)⟩,
    ⟨areaIndex (3,7,9),true,(120387/500000)⟩, ⟨areaIndex (2,7,9),true,(256891/1000000)⟩, ⟨areaIndex (1,8,9),true,(16717/100000)⟩,
    ⟨areaIndex (5,8,9),true,(9763/62500)⟩, ⟨areaIndex (7,8,9),true,(107291/1000000)⟩, ⟨areaIndex (4,8,9),true,(241/2500)⟩] ++ state6

theorem areaSteps7_checked : replay facts clauses state6 areaSteps7 = some state7 := by
  decide +kernel

def areaSteps8 : List Step :=
  [⟨.polynomial 0,[5, 155, 148],⟨areaIndex (0,2,8),true,(86021/200000)⟩⟩, ⟨.polynomial 38,[14, 158, 142],⟨areaIndex (0,3,5),true,(43843/125000)⟩⟩,
    ⟨.polynomial 1,[27, 157, 139],⟨areaIndex (0,3,8),true,(392283/1000000)⟩⟩, ⟨.polynomial 2,[120, 160, 19],⟨areaIndex (0,4,7),false,(498379/1000000)⟩⟩,
    ⟨.polynomial 3,[120, 165, 23],⟨areaIndex (0,1,6),false,(114779/200000)⟩⟩, ⟨.polynomial 39,[22, 153, 16],⟨areaIndex (2,4,8),true,(305683/1000000)⟩⟩,
    ⟨.polynomial 40,[7, 154, 15],⟨areaIndex (2,5,8),true,(538653/1000000)⟩⟩, ⟨.polynomial 41,[7, 155, 15],⟨areaIndex (2,1,8),true,(12983/20000)⟩⟩,
    ⟨.polynomial 56,[15, 156, 18],⟨areaIndex (2,7,8),true,(228591/500000)⟩⟩, ⟨.polynomial 42,[118, 147, 23],⟨areaIndex (3,4,7),false,(734011/1000000)⟩⟩,
    ⟨.polynomial 57,[153, 147, 21],⟨areaIndex (3,4,8),true,(353/1250)⟩⟩, ⟨.polynomial 43,[34, 148, 20],⟨areaIndex (3,5,8),true,(232567/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(232567/500000)⟩, ⟨areaIndex (3,4,8),true,(353/1250)⟩, ⟨areaIndex (3,4,7),false,(734011/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(228591/500000)⟩, ⟨areaIndex (2,1,8),true,(12983/20000)⟩, ⟨areaIndex (2,5,8),true,(538653/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(305683/1000000)⟩, ⟨areaIndex (0,1,6),false,(114779/200000)⟩, ⟨areaIndex (0,4,7),false,(498379/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(392283/1000000)⟩, ⟨areaIndex (0,3,5),true,(43843/125000)⟩, ⟨areaIndex (0,2,8),true,(86021/200000)⟩] ++ state7

theorem areaSteps8_checked : replay facts clauses state7 areaSteps8 = some state8 := by
  decide +kernel

def areaSteps9 : List Step :=
  [⟨.polynomial 4,[34, 149, 20],⟨areaIndex (3,1,8),true,(581927/1000000)⟩⟩, ⟨.polynomial 44,[19, 150, 23],⟨areaIndex (3,7,8),true,(88213/200000)⟩⟩,
    ⟨.polynomial 58,[145, 32, 140],⟨areaIndex (4,7,8),true,(291621/1000000)⟩⟩, ⟨.polynomial 5,[184, 177, 183, 43, 138],⟨areaIndex (0,3,1),true,(150769/1000000)⟩⟩,
    ⟨.polynomial 6,[47, 174, 184, 179, 132],⟨areaIndex (0,2,5),true,(29867/250000)⟩⟩, ⟨.polynomial 7,[0, 37, 16, 180, 132],⟨areaIndex (0,2,4),true,(407407/1000000)⟩⟩,
    ⟨.polynomial 7,[1, 38, 17, 181, 141],⟨areaIndex (0,5,8),true,(123473/250000)⟩⟩, ⟨.polynomial 59,[47, 176, 17, 179, 136],⟨areaIndex (0,3,7),true,(178477/1000000)⟩⟩,
    ⟨.polynomial 45,[18, 40, 17, 183, 135],⟨areaIndex (0,3,4),true,(229009/500000)⟩⟩, ⟨.polynomial 60,[184, 176, 41, 25, 136],⟨areaIndex (0,4,9),true,(48179/200000)⟩⟩,
    ⟨.polynomial 12,[191, 45, 20, 174, 116],⟨areaIndex (2,3,5),true,(14421/100000)⟩⟩, ⟨.polynomial 61,[192, 10, 7, 176, 141],⟨areaIndex (2,3,1),true,(7723/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,1),true,(7723/62500)⟩, ⟨areaIndex (2,3,5),true,(14421/100000)⟩, ⟨areaIndex (0,4,9),true,(48179/200000)⟩,
    ⟨areaIndex (0,3,4),true,(229009/500000)⟩, ⟨areaIndex (0,3,7),true,(178477/1000000)⟩, ⟨areaIndex (0,5,8),true,(123473/250000)⟩,
    ⟨areaIndex (0,2,4),true,(407407/1000000)⟩, ⟨areaIndex (0,2,5),true,(29867/250000)⟩, ⟨areaIndex (0,3,1),true,(150769/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(291621/1000000)⟩, ⟨areaIndex (3,7,8),true,(88213/200000)⟩, ⟨areaIndex (3,1,8),true,(581927/1000000)⟩] ++ state8

theorem areaSteps9_checked : replay facts clauses state8 areaSteps9 = some state9 := by
  decide +kernel

def areaSteps10 : List Step :=
  [⟨.polynomial 62,[193, 30, 4, 176, 118],⟨areaIndex (2,3,7),true,(53347/500000)⟩⟩, ⟨.polynomial 46,[4, 162, 22, 168, 133],⟨areaIndex (0,3,9),true,(2319/10000)⟩⟩,
    ⟨.polynomial 15,[85, 163, 169, 14, 134],⟨areaIndex (3,5,9),true,(236763/1000000)⟩⟩, ⟨.polynomial 16,[173, 164, 170, 14, 135],⟨areaIndex (3,1,9),true,(17399/50000)⟩⟩,
    ⟨.polynomial 63,[10, 13, 188, 22, 78],⟨areaIndex (2,4,7),true,(176531/500000)⟩⟩, ⟨.polynomial 19,[8, 163, 192, 18, 79],⟨areaIndex (3,4,5),true,(206361/500000)⟩⟩,
    ⟨.polynomial 48,[9, 87, 192, 19, 139],⟨areaIndex (0,4,8),true,(308257/1000000)⟩⟩, ⟨.polynomial 21,[193, 162, 192, 45, 27],⟨areaIndex (4,1,6),true,(2427/15625)⟩⟩,
    ⟨.polynomial 49,[193, 17, 1, 163, 28],⟨areaIndex (4,6,8),true,(5597/50000)⟩⟩, ⟨.polynomial 64,[16, 167, 196, 26, 148],⟨areaIndex (2,4,5),true,(470313/1000000)⟩⟩,
    ⟨.polynomial 23,[197, 175, 191, 4, 154],⟨areaIndex (4,5,7),true,(83543/500000)⟩⟩, ⟨.polynomial 65,[33, 169, 198, 23, 150],⟨areaIndex (3,4,5),true,(217127/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(217127/500000)⟩, ⟨areaIndex (4,5,7),true,(83543/500000)⟩, ⟨areaIndex (2,4,5),true,(470313/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(5597/50000)⟩, ⟨areaIndex (4,1,6),true,(2427/15625)⟩, ⟨areaIndex (0,4,8),true,(308257/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(206361/500000)⟩, ⟨areaIndex (2,4,7),true,(176531/500000)⟩, ⟨areaIndex (3,1,9),true,(17399/50000)⟩,
    ⟨areaIndex (3,5,9),true,(236763/1000000)⟩, ⟨areaIndex (0,3,9),true,(2319/10000)⟩, ⟨areaIndex (2,3,7),true,(53347/500000)⟩] ++ state9

theorem areaSteps10_checked : replay facts clauses state9 areaSteps10 = some state10 := by
  decide +kernel

def areaSteps11 : List Step :=
  [⟨.polynomial 26,[198, 164, 119, 4, 31],⟨areaIndex (4,1,7),true,(9051/62500)⟩⟩, ⟨.polynomial 51,[17, 22, 197, 23, 27],⟨areaIndex (0,7,8),true,(119279/500000)⟩⟩,
    ⟨.polynomial 52,[7, 175, 193, 27, 156],⟨areaIndex (4,8,9),true,(99613/1000000)⟩⟩, ⟨.polynomial 66,[44, 182, 17, 191, 133],⟨areaIndex (2,4,9),true,(61713/500000)⟩⟩,
    ⟨.polynomial 29,[44, 177, 195, 13, 134],⟨areaIndex (5,8,9),true,(439/2500)⟩⟩, ⟨.polynomial 30,[44, 178, 196, 13, 135],⟨areaIndex (1,8,9),true,(91539/500000)⟩⟩,
    ⟨.polynomial 67,[44, 179, 197, 48, 136],⟨areaIndex (7,8,9),true,(14353/125000)⟩⟩, ⟨.polynomial 55,[186, 0, 180, 98, 143],⟨areaIndex (3,7,9),true,(122647/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[213, 26, 43, 143, 142, 141, 140],⟨areaIndex (0,2,9),true,(54137/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[43, 208, 26, 144, 143, 142, 141],⟨areaIndex (0,5,9),true,(483399/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[26, 206, 8, 145, 144, 143, 142],⟨areaIndex (0,7,9),true,(111139/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[24, 13, 40, 146, 145, 144, 143],⟨areaIndex (2,5,9),true,(170361/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(170361/500000)⟩, ⟨areaIndex (0,7,9),true,(111139/500000)⟩, ⟨areaIndex (0,5,9),true,(483399/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(54137/200000)⟩, ⟨areaIndex (3,7,9),true,(122647/500000)⟩, ⟨areaIndex (7,8,9),true,(14353/125000)⟩,
    ⟨areaIndex (1,8,9),true,(91539/500000)⟩, ⟨areaIndex (5,8,9),true,(439/2500)⟩, ⟨areaIndex (2,4,9),true,(61713/500000)⟩,
    ⟨areaIndex (4,8,9),true,(99613/1000000)⟩, ⟨areaIndex (0,7,8),true,(119279/500000)⟩, ⟨areaIndex (4,1,7),true,(9051/62500)⟩] ++ state10

theorem areaSteps11_checked : replay facts clauses state10 areaSteps11 = some state11 := by
  decide +kernel

def areaSteps12 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[24, 199, 40, 147, 146, 145, 144],⟨areaIndex (2,1,9),true,(5281/12500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[24, 20, 40, 148, 147, 146, 145],⟨areaIndex (2,7,9),true,(8421/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[14, 38, 149, 148, 147, 146],⟨areaIndex (3,5,9),true,(245287/1000000)⟩⟩, ⟨.polynomial 0,[6, 206, 199],⟨areaIndex (0,2,8),true,(91337/200000)⟩⟩,
    ⟨.polynomial 38,[32, 209, 193],⟨areaIndex (0,3,5),true,(364477/1000000)⟩⟩, ⟨.polynomial 1,[27, 208, 190],⟨areaIndex (0,3,8),true,(4179/10000)⟩⟩,
    ⟨.polynomial 2,[171, 211, 19],⟨areaIndex (0,4,7),false,(496911/1000000)⟩⟩, ⟨.polynomial 3,[171, 216, 23],⟨areaIndex (0,1,6),false,(285069/500000)⟩⟩,
    ⟨.polynomial 39,[16, 204, 17],⟨areaIndex (2,4,8),true,(316039/1000000)⟩⟩, ⟨.polynomial 40,[9, 205, 16],⟨areaIndex (2,5,8),true,(304661/500000)⟩⟩,
    ⟨.polynomial 41,[9, 206, 16],⟨areaIndex (2,1,8),true,(349279/500000)⟩⟩, ⟨.polynomial 56,[9, 207, 16],⟨areaIndex (2,7,8),true,(29831/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29831/62500)⟩, ⟨areaIndex (2,1,8),true,(349279/500000)⟩, ⟨areaIndex (2,5,8),true,(304661/500000)⟩,
    ⟨areaIndex (2,4,8),true,(316039/1000000)⟩, ⟨areaIndex (0,1,6),false,(285069/500000)⟩, ⟨areaIndex (0,4,7),false,(496911/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(4179/10000)⟩, ⟨areaIndex (0,3,5),true,(364477/1000000)⟩, ⟨areaIndex (0,2,8),true,(91337/200000)⟩,
    ⟨areaIndex (3,5,9),true,(245287/1000000)⟩, ⟨areaIndex (2,7,9),true,(8421/31250)⟩, ⟨areaIndex (2,1,9),true,(5281/12500)⟩] ++ state11

theorem areaSteps12_checked : replay facts clauses state11 areaSteps12 = some state12 := by
  decide +kernel

def areaSteps13 : List Step :=
  [⟨.polynomial 42,[169, 198, 23],⟨areaIndex (3,4,7),false,(181897/250000)⟩⟩, ⟨.polynomial 57,[204, 198, 22],⟨areaIndex (3,4,8),true,(285613/1000000)⟩⟩,
    ⟨.polynomial 43,[11, 199, 21],⟨areaIndex (3,5,8),true,(513887/1000000)⟩⟩, ⟨.polynomial 4,[35, 200, 21],⟨areaIndex (3,1,8),true,(312029/500000)⟩⟩,
    ⟨.polynomial 44,[20, 201, 21],⟨areaIndex (3,7,8),true,(226559/500000)⟩⟩, ⟨.polynomial 58,[196, 32, 191],⟨areaIndex (4,7,8),true,(14897/50000)⟩⟩,
    ⟨.polynomial 5,[235, 228, 234, 45, 189],⟨areaIndex (0,3,1),true,(4959/31250)⟩⟩, ⟨.polynomial 6,[49, 225, 235, 230, 183],⟨areaIndex (0,2,5),true,(125149/1000000)⟩⟩,
    ⟨.polynomial 7,[0, 37, 16, 231, 183],⟨areaIndex (0,2,4),true,(43437/100000)⟩⟩, ⟨.polynomial 7,[1, 38, 17, 232, 192],⟨areaIndex (0,5,8),true,(263289/500000)⟩⟩,
    ⟨.polynomial 8,[238, 39, 18, 232, 193],⟨areaIndex (0,1,8),true,(5119/10000)⟩⟩, ⟨.polynomial 59,[50, 228, 18, 231, 188],⟨areaIndex (0,3,7),true,(190601/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(190601/1000000)⟩, ⟨areaIndex (0,1,8),true,(5119/10000)⟩, ⟨areaIndex (0,5,8),true,(263289/500000)⟩,
    ⟨areaIndex (0,2,4),true,(43437/100000)⟩, ⟨areaIndex (0,2,5),true,(125149/1000000)⟩, ⟨areaIndex (0,3,1),true,(4959/31250)⟩,
    ⟨areaIndex (4,7,8),true,(14897/50000)⟩, ⟨areaIndex (3,7,8),true,(226559/500000)⟩, ⟨areaIndex (3,1,8),true,(312029/500000)⟩,
    ⟨areaIndex (3,5,8),true,(513887/1000000)⟩, ⟨areaIndex (3,4,8),true,(285613/1000000)⟩, ⟨areaIndex (3,4,7),false,(181897/250000)⟩] ++ state12

theorem areaSteps13_checked : replay facts clauses state12 areaSteps13 = some state13 := by
  decide +kernel

def areaSteps14 : List Step :=
  [⟨.polynomial 45,[19, 41, 18, 235, 187],⟨areaIndex (0,3,4),true,(491621/1000000)⟩⟩, ⟨.polynomial 60,[236, 228, 42, 27, 188],⟨areaIndex (0,4,9),true,(130459/500000)⟩⟩,
    ⟨.polynomial 12,[243, 23, 21, 226, 168],⟨areaIndex (2,3,5),true,(155177/1000000)⟩⟩, ⟨.polynomial 61,[244, 11, 8, 228, 193],⟨areaIndex (2,3,1),true,(132009/1000000)⟩⟩,
    ⟨.polynomial 62,[245, 32, 4, 228, 170],⟨areaIndex (2,3,7),true,(110929/1000000)⟩⟩, ⟨.polynomial 46,[4, 214, 23, 220, 185],⟨areaIndex (0,3,9),true,(248051/1000000)⟩⟩,
    ⟨.polynomial 16,[224, 215, 221, 14, 186],⟨areaIndex (3,1,9),true,(35947/100000)⟩⟩, ⟨.polynomial 68,[10, 136, 241, 22, 192],⟨areaIndex (0,4,8),true,(159383/500000)⟩⟩,
    ⟨.polynomial 63,[11, 14, 240, 23, 130],⟨areaIndex (2,4,7),true,(376411/1000000)⟩⟩, ⟨.polynomial 21,[243, 212, 242, 44, 26],⟨areaIndex (4,1,6),true,(156989/1000000)⟩⟩,
    ⟨.polynomial 49,[243, 16, 2, 213, 27],⟨areaIndex (4,6,8),true,(5771/50000)⟩⟩, ⟨.polynomial 64,[15, 217, 246, 25, 198],⟨areaIndex (2,4,5),true,(530881/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(530881/1000000)⟩, ⟨areaIndex (4,6,8),true,(5771/50000)⟩, ⟨areaIndex (4,1,6),true,(156989/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(376411/1000000)⟩, ⟨areaIndex (0,4,8),true,(159383/500000)⟩, ⟨areaIndex (3,1,9),true,(35947/100000)⟩,
    ⟨areaIndex (0,3,9),true,(248051/1000000)⟩, ⟨areaIndex (2,3,7),true,(110929/1000000)⟩, ⟨areaIndex (2,3,1),true,(132009/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(155177/1000000)⟩, ⟨areaIndex (0,4,9),true,(130459/500000)⟩, ⟨areaIndex (0,3,4),true,(491621/1000000)⟩] ++ state13

theorem areaSteps14_checked : replay facts clauses state13 areaSteps14 = some state14 := by
  decide +kernel

def areaSteps15 : List Step :=
  [⟨.polynomial 23,[247, 225, 241, 48, 204],⟨areaIndex (4,5,7),true,(170337/1000000)⟩⟩, ⟨.polynomial 65,[32, 219, 248, 22, 200],⟨areaIndex (3,4,5),true,(477153/1000000)⟩⟩,
    ⟨.polynomial 26,[248, 214, 169, 4, 30],⟨areaIndex (4,1,7),true,(73059/500000)⟩⟩, ⟨.polynomial 51,[15, 21, 247, 22, 26],⟨areaIndex (0,7,8),true,(251801/1000000)⟩⟩,
    ⟨.polynomial 52,[8, 225, 243, 26, 206],⟨areaIndex (4,8,9),true,(12741/125000)⟩⟩, ⟨.polynomial 69,[18, 226, 244, 25, 207],⟨areaIndex (1,8,9),true,(95789/500000)⟩⟩,
    ⟨.polynomial 66,[45, 233, 16, 242, 184],⟨areaIndex (2,4,9),true,(67643/500000)⟩⟩, ⟨.polynomial 70,[45, 239, 246, 43, 186],⟨areaIndex (5,8,9),true,(95011/500000)⟩⟩,
    ⟨.polynomial 67,[45, 229, 247, 48, 186],⟨areaIndex (7,8,9),true,(118991/1000000)⟩⟩, ⟨.polynomial 55,[236, 0, 230, 148, 193],⟨areaIndex (3,7,9),true,(123897/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[263, 25, 42, 193, 192, 191, 190],⟨areaIndex (0,2,9),true,(285287/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[42, 258, 25, 194, 193, 192, 191],⟨areaIndex (0,5,9),true,(124639/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(124639/250000)⟩, ⟨areaIndex (0,2,9),true,(285287/1000000)⟩, ⟨areaIndex (3,7,9),true,(123897/500000)⟩,
    ⟨areaIndex (7,8,9),true,(118991/1000000)⟩, ⟨areaIndex (5,8,9),true,(95011/500000)⟩, ⟨areaIndex (2,4,9),true,(67643/500000)⟩,
    ⟨areaIndex (1,8,9),true,(95789/500000)⟩, ⟨areaIndex (4,8,9),true,(12741/125000)⟩, ⟨areaIndex (0,7,8),true,(251801/1000000)⟩,
    ⟨areaIndex (4,1,7),true,(73059/500000)⟩, ⟨areaIndex (3,4,5),true,(477153/1000000)⟩, ⟨areaIndex (4,5,7),true,(170337/1000000)⟩] ++ state14

theorem areaSteps15_checked : replay facts clauses state14 areaSteps15 = some state15 := by
  decide +kernel

def areaSteps16 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[24, 256, 8, 195, 194, 193, 192],⟨areaIndex (0,7,9),true,(1157/5000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[22, 13, 39, 196, 195, 194, 193],⟨areaIndex (2,5,9),true,(381499/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[22, 249, 39, 197, 196, 195, 194],⟨areaIndex (2,1,9),true,(27487/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[22, 18, 39, 198, 197, 196, 195],⟨areaIndex (2,7,9),true,(283251/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[14, 37, 199, 198, 197, 196],⟨areaIndex (3,5,9),true,(270283/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[40, 202, 200, 199, 198, 197],⟨areaIndex (4,7,9),false,(101219/200000)⟩⟩,
    ⟨.polynomial 0,[7, 257, 250],⟨areaIndex (0,2,8),true,(471287/1000000)⟩⟩, ⟨.polynomial 38,[31, 260, 244],⟨areaIndex (0,3,5),true,(376601/1000000)⟩⟩,
    ⟨.polynomial 1,[26, 259, 241],⟨areaIndex (0,3,8),true,(434051/1000000)⟩⟩, ⟨.polynomial 2,[222, 262, 20],⟨areaIndex (0,4,7),false,(24683/50000)⟩⟩,
    ⟨.polynomial 3,[222, 267, 24],⟨areaIndex (0,1,6),false,(568477/1000000)⟩⟩, ⟨.polynomial 39,[16, 255, 18],⟨areaIndex (2,4,8),true,(165107/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(165107/500000)⟩, ⟨areaIndex (0,1,6),false,(568477/1000000)⟩, ⟨areaIndex (0,4,7),false,(24683/50000)⟩,
    ⟨areaIndex (0,3,8),true,(434051/1000000)⟩, ⟨areaIndex (0,3,5),true,(376601/1000000)⟩, ⟨areaIndex (0,2,8),true,(471287/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(101219/200000)⟩, ⟨areaIndex (3,5,9),true,(270283/1000000)⟩, ⟨areaIndex (2,7,9),true,(283251/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(27487/62500)⟩, ⟨areaIndex (2,5,9),true,(381499/1000000)⟩, ⟨areaIndex (0,7,9),true,(1157/5000)⟩] ++ state15

theorem areaSteps16_checked : replay facts clauses state15 areaSteps16 = some state16 := by
  decide +kernel

def areaSteps17 : List Step :=
  [⟨.polynomial 40,[10, 256, 16],⟨areaIndex (2,5,8),true,(664521/1000000)⟩⟩, ⟨.polynomial 41,[10, 257, 19],⟨areaIndex (2,1,8),true,(72437/100000)⟩⟩,
    ⟨.polynomial 56,[10, 258, 17],⟨areaIndex (2,7,8),true,(247621/500000)⟩⟩, ⟨.polynomial 42,[220, 249, 24],⟨areaIndex (3,4,7),false,(363143/500000)⟩⟩,
    ⟨.polynomial 57,[255, 249, 23],⟨areaIndex (3,4,8),true,(35991/125000)⟩⟩, ⟨.polynomial 43,[12, 250, 21],⟨areaIndex (3,5,8),true,(110661/200000)⟩⟩,
    ⟨.polynomial 4,[35, 251, 24],⟨areaIndex (3,1,8),true,(40253/62500)⟩⟩, ⟨.polynomial 44,[21, 252, 22],⟨areaIndex (3,7,8),true,(91957/200000)⟩⟩,
    ⟨.polynomial 58,[247, 33, 242],⟨areaIndex (4,7,8),true,(15071/50000)⟩⟩, ⟨.polynomial 5,[286, 279, 285, 44, 240],⟨areaIndex (0,3,1),true,(40829/250000)⟩⟩,
    ⟨.polynomial 6,[49, 276, 286, 281, 234],⟨areaIndex (0,2,5),true,(128213/1000000)⟩⟩, ⟨.polynomial 7,[0, 39, 16, 282, 234],⟨areaIndex (0,2,4),true,(28097/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(28097/62500)⟩, ⟨areaIndex (0,2,5),true,(128213/1000000)⟩, ⟨areaIndex (0,3,1),true,(40829/250000)⟩,
    ⟨areaIndex (4,7,8),true,(15071/50000)⟩, ⟨areaIndex (3,7,8),true,(91957/200000)⟩, ⟨areaIndex (3,1,8),true,(40253/62500)⟩,
    ⟨areaIndex (3,5,8),true,(110661/200000)⟩, ⟨areaIndex (3,4,8),true,(35991/125000)⟩, ⟨areaIndex (3,4,7),false,(363143/500000)⟩,
    ⟨areaIndex (2,7,8),true,(247621/500000)⟩, ⟨areaIndex (2,1,8),true,(72437/100000)⟩, ⟨areaIndex (2,5,8),true,(664521/1000000)⟩] ++ state16

theorem areaSteps17_checked : replay facts clauses state16 areaSteps17 = some state17 := by
  decide +kernel

def areaSteps18 : List Step :=
  [⟨.polynomial 7,[1, 40, 17, 283, 243],⟨areaIndex (0,5,8),true,(544983/1000000)⟩⟩, ⟨.polynomial 59,[48, 278, 17, 281, 238],⟨areaIndex (0,3,7),true,(99599/500000)⟩⟩,
    ⟨.polynomial 45,[18, 42, 17, 285, 237],⟨areaIndex (0,3,4),true,(514717/1000000)⟩⟩, ⟨.polynomial 60,[286, 278, 43, 27, 238],⟨areaIndex (0,4,9),true,(68257/250000)⟩⟩,
    ⟨.polynomial 12,[293, 23, 20, 276, 218],⟨areaIndex (2,3,5),true,(10289/62500)⟩⟩, ⟨.polynomial 61,[294, 10, 7, 278, 243],⟨areaIndex (2,3,1),true,(136161/1000000)⟩⟩,
    ⟨.polynomial 62,[295, 32, 4, 278, 220],⟨areaIndex (2,3,7),true,(113753/1000000)⟩⟩, ⟨.polynomial 46,[4, 264, 22, 270, 235],⟨areaIndex (0,3,9),true,(129377/500000)⟩⟩,
    ⟨.polynomial 16,[274, 265, 271, 13, 236],⟨areaIndex (3,1,9),true,(182461/500000)⟩⟩, ⟨.polynomial 68,[9, 186, 291, 21, 242],⟨areaIndex (0,4,8),true,(3321/10000)⟩⟩,
    ⟨.polynomial 63,[10, 13, 290, 22, 180],⟨areaIndex (2,4,7),true,(49223/125000)⟩⟩, ⟨.polynomial 21,[293, 262, 292, 44, 25],⟨areaIndex (4,1,6),true,(39567/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,1,6),true,(39567/250000)⟩, ⟨areaIndex (2,4,7),true,(49223/125000)⟩, ⟨areaIndex (0,4,8),true,(3321/10000)⟩,
    ⟨areaIndex (3,1,9),true,(182461/500000)⟩, ⟨areaIndex (0,3,9),true,(129377/500000)⟩, ⟨areaIndex (2,3,7),true,(113753/1000000)⟩,
    ⟨areaIndex (2,3,1),true,(136161/1000000)⟩, ⟨areaIndex (2,3,5),true,(10289/62500)⟩, ⟨areaIndex (0,4,9),true,(68257/250000)⟩,
    ⟨areaIndex (0,3,4),true,(514717/1000000)⟩, ⟨areaIndex (0,3,7),true,(99599/500000)⟩, ⟨areaIndex (0,5,8),true,(544983/1000000)⟩] ++ state17

theorem areaSteps18_checked : replay facts clauses state17 areaSteps18 = some state18 := by
  decide +kernel

def areaSteps19 : List Step :=
  [⟨.polynomial 49,[293, 15, 2, 263, 26],⟨areaIndex (4,6,8),true,(29837/250000)⟩⟩, ⟨.polynomial 64,[14, 267, 296, 24, 248],⟨areaIndex (2,4,5),true,(289017/500000)⟩⟩,
    ⟨.polynomial 23,[297, 275, 291, 48, 254],⟨areaIndex (4,5,7),true,(176813/1000000)⟩⟩, ⟨.polynomial 65,[31, 269, 298, 21, 250],⟨areaIndex (3,4,5),true,(255977/500000)⟩⟩,
    ⟨.polynomial 71,[304, 193, 298, 26, 249],⟨areaIndex (0,1,8),true,(13211/25000)⟩⟩, ⟨.polynomial 26,[299, 265, 220, 5, 30],⟨areaIndex (4,1,7),true,(73407/500000)⟩⟩,
    ⟨.polynomial 51,[16, 21, 298, 22, 26],⟨areaIndex (0,7,8),true,(129647/500000)⟩⟩, ⟨.polynomial 72,[299, 264, 42, 270, 37],⟨areaIndex (0,6,7),true,(93791/1000000)⟩⟩,
    ⟨.polynomial 52,[10, 277, 295, 27, 258],⟨areaIndex (4,8,9),true,(104567/1000000)⟩⟩, ⟨.polynomial 69,[4, 278, 296, 26, 259],⟨areaIndex (1,8,9),true,(197739/1000000)⟩⟩,
    ⟨.polynomial 66,[47, 285, 18, 294, 236],⟨areaIndex (2,4,9),true,(35521/250000)⟩⟩, ⟨.polynomial 70,[47, 291, 298, 45, 238],⟨areaIndex (5,8,9),true,(202919/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(202919/1000000)⟩, ⟨areaIndex (2,4,9),true,(35521/250000)⟩, ⟨areaIndex (1,8,9),true,(197739/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(104567/1000000)⟩, ⟨areaIndex (0,6,7),true,(93791/1000000)⟩, ⟨areaIndex (0,7,8),true,(129647/500000)⟩,
    ⟨areaIndex (4,1,7),true,(73407/500000)⟩, ⟨areaIndex (0,1,8),true,(13211/25000)⟩, ⟨areaIndex (3,4,5),true,(255977/500000)⟩,
    ⟨areaIndex (4,5,7),true,(176813/1000000)⟩, ⟨areaIndex (2,4,5),true,(289017/500000)⟩, ⟨areaIndex (4,6,8),true,(29837/250000)⟩] ++ state18

theorem areaSteps19_checked : replay facts clauses state18 areaSteps19 = some state19 := by
  decide +kernel

def areaSteps20 : List Step :=
  [⟨.polynomial 67,[47, 281, 299, 50, 238],⟨areaIndex (7,8,9),true,(30487/250000)⟩⟩, ⟨.polynomial 55,[288, 0, 282, 200, 245],⟨areaIndex (3,7,9),true,(7799/31250)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[315, 26, 43, 245, 244, 243, 242],⟨areaIndex (0,2,9),true,(29341/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[43, 310, 26, 246, 245, 244, 243],⟨areaIndex (0,5,9),true,(254543/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[26, 308, 9, 247, 246, 245, 244],⟨areaIndex (0,7,9),true,(29669/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[24, 15, 40, 248, 247, 246, 245],⟨areaIndex (2,5,9),true,(413707/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[24, 301, 40, 249, 248, 247, 246],⟨areaIndex (2,1,9),true,(448719/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[24, 20, 40, 250, 249, 248, 247],⟨areaIndex (2,7,9),true,(294167/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[16, 38, 251, 250, 249, 248],⟨areaIndex (3,5,9),true,(11621/40000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[41, 254, 252, 251, 250, 249],⟨areaIndex (4,7,9),false,(505503/1000000)⟩⟩,
    ⟨.polynomial 0,[7, 309, 302],⟨areaIndex (0,2,8),true,(47941/100000)⟩⟩, ⟨.polynomial 38,[33, 312, 296],⟨areaIndex (0,3,5),true,(192599/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(192599/500000)⟩, ⟨areaIndex (0,2,8),true,(47941/100000)⟩, ⟨areaIndex (4,7,9),false,(505503/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(11621/40000)⟩, ⟨areaIndex (2,7,9),true,(294167/1000000)⟩, ⟨areaIndex (2,1,9),true,(448719/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(413707/1000000)⟩, ⟨areaIndex (0,7,9),true,(29669/125000)⟩, ⟨areaIndex (0,5,9),true,(254543/500000)⟩,
    ⟨areaIndex (0,2,9),true,(29341/100000)⟩, ⟨areaIndex (3,7,9),true,(7799/31250)⟩, ⟨areaIndex (7,8,9),true,(30487/250000)⟩] ++ state19

theorem areaSteps20_checked : replay facts clauses state19 areaSteps20 = some state20 := by
  decide +kernel

def areaSteps21 : List Step :=
  [⟨.polynomial 1,[28, 311, 293],⟨areaIndex (0,3,8),true,(222377/500000)⟩⟩, ⟨.polynomial 2,[274, 314, 22],⟨areaIndex (0,4,7),false,(30449/62500)⟩⟩,
    ⟨.polynomial 3,[274, 319, 26],⟨areaIndex (0,1,6),false,(283599/500000)⟩⟩, ⟨.polynomial 73,[320, 19, 290],⟨areaIndex (0,4,7),true,(279791/1000000)⟩⟩,
    ⟨.polynomial 39,[17, 308, 19],⟨areaIndex (2,4,8),true,(339651/1000000)⟩⟩, ⟨.polynomial 40,[11, 309, 17],⟨areaIndex (2,5,8),true,(354813/500000)⟩⟩,
    ⟨.polynomial 41,[11, 310, 20],⟨areaIndex (2,1,8),true,(369729/500000)⟩⟩, ⟨.polynomial 56,[11, 311, 18],⟨areaIndex (2,7,8),true,(101823/200000)⟩⟩,
    ⟨.polynomial 42,[273, 302, 26],⟨areaIndex (3,4,7),false,(72559/100000)⟩⟩, ⟨.polynomial 57,[308, 302, 24],⟨areaIndex (3,4,8),true,(290567/1000000)⟩⟩,
    ⟨.polynomial 43,[13, 303, 22],⟨areaIndex (3,5,8),true,(146611/250000)⟩⟩, ⟨.polynomial 4,[38, 304, 25],⟨areaIndex (3,1,8),true,(655661/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,1,8),true,(655661/1000000)⟩, ⟨areaIndex (3,5,8),true,(146611/250000)⟩, ⟨areaIndex (3,4,8),true,(290567/1000000)⟩,
    ⟨areaIndex (3,4,7),false,(72559/100000)⟩, ⟨areaIndex (2,7,8),true,(101823/200000)⟩, ⟨areaIndex (2,1,8),true,(369729/500000)⟩,
    ⟨areaIndex (2,5,8),true,(354813/500000)⟩, ⟨areaIndex (2,4,8),true,(339651/1000000)⟩, ⟨areaIndex (0,4,7),true,(279791/1000000)⟩,
    ⟨areaIndex (0,1,6),false,(283599/500000)⟩, ⟨areaIndex (0,4,7),false,(30449/62500)⟩, ⟨areaIndex (0,3,8),true,(222377/500000)⟩] ++ state20

theorem areaSteps21_checked : replay facts clauses state20 areaSteps21 = some state21 := by
  decide +kernel

def areaSteps22 : List Step :=
  [⟨.polynomial 44,[22, 305, 23],⟨areaIndex (3,7,8),true,(116129/250000)⟩⟩, ⟨.polynomial 58,[300, 36, 295],⟨areaIndex (4,7,8),true,(76337/250000)⟩⟩,
    ⟨.polynomial 5,[339, 332, 338, 47, 293],⟨areaIndex (0,3,1),true,(83249/500000)⟩⟩, ⟨.polynomial 6,[51, 329, 339, 334, 287],⟨areaIndex (0,2,5),true,(64969/500000)⟩⟩,
    ⟨.polynomial 7,[0, 42, 17, 335, 287],⟨areaIndex (0,2,4),true,(114807/250000)⟩⟩, ⟨.polynomial 59,[50, 330, 17, 13, 290],⟨areaIndex (0,3,7),true,(102803/500000)⟩⟩,
    ⟨.polynomial 45,[18, 44, 17, 337, 289],⟨areaIndex (0,3,4),true,(66677/125000)⟩⟩, ⟨.polynomial 9,[337, 332, 15, 333, 292],⟨areaIndex (0,1,7),true,(59817/500000)⟩⟩,
    ⟨.polynomial 60,[339, 331, 46, 28, 291],⟨areaIndex (0,4,9),true,(285423/1000000)⟩⟩, ⟨.polynomial 12,[346, 24, 21, 329, 271],⟨areaIndex (2,3,5),true,(171963/1000000)⟩⟩,
    ⟨.polynomial 61,[347, 10, 7, 331, 296],⟨areaIndex (2,3,1),true,(4333/31250)⟩⟩, ⟨.polynomial 62,[348, 33, 5, 331, 273],⟨areaIndex (2,3,7),true,(28959/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28959/250000)⟩, ⟨areaIndex (2,3,1),true,(4333/31250)⟩, ⟨areaIndex (2,3,5),true,(171963/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(285423/1000000)⟩, ⟨areaIndex (0,1,7),true,(59817/500000)⟩, ⟨areaIndex (0,3,4),true,(66677/125000)⟩,
    ⟨areaIndex (0,3,7),true,(102803/500000)⟩, ⟨areaIndex (0,2,4),true,(114807/250000)⟩, ⟨areaIndex (0,2,5),true,(64969/500000)⟩,
    ⟨areaIndex (0,3,1),true,(83249/500000)⟩, ⟨areaIndex (4,7,8),true,(76337/250000)⟩, ⟨areaIndex (3,7,8),true,(116129/250000)⟩] ++ state21

theorem areaSteps22_checked : replay facts clauses state21 areaSteps22 = some state22 := by
  decide +kernel

def areaSteps23 : List Step :=
  [⟨.polynomial 46,[5, 317, 23, 323, 288],⟨areaIndex (0,3,9),true,(266773/1000000)⟩⟩, ⟨.polynomial 16,[327, 318, 324, 13, 289],⟨areaIndex (3,1,9),true,(368089/1000000)⟩⟩,
    ⟨.polynomial 68,[9, 239, 344, 21, 295],⟨areaIndex (0,4,8),true,(4261/12500)⟩⟩, ⟨.polynomial 63,[10, 13, 23, 22, 233],⟨areaIndex (2,4,7),true,(406969/1000000)⟩⟩,
    ⟨.polynomial 74,[234, 19, 24, 18, 9],⟨areaIndex (4,7,8),false,(316959/500000)⟩⟩, ⟨.polynomial 21,[347, 316, 346, 47, 27],⟨areaIndex (4,1,6),true,(32101/200000)⟩⟩,
    ⟨.polynomial 49,[347, 16, 3, 317, 28],⟨areaIndex (4,6,8),true,(771/6250)⟩⟩, ⟨.polynomial 75,[348, 242, 10, 318, 29],⟨areaIndex (4,6,9),true,(110607/1000000)⟩⟩,
    ⟨.polynomial 64,[16, 322, 351, 26, 302],⟨areaIndex (0,5,8),true,(562941/1000000)⟩⟩, ⟨.polynomial 64,[17, 323, 352, 27, 304],⟨areaIndex (2,4,5),true,(154119/250000)⟩⟩,
    ⟨.polynomial 23,[353, 331, 347, 54, 310],⟨areaIndex (4,5,7),true,(182067/1000000)⟩⟩, ⟨.polynomial 65,[35, 325, 354, 24, 306],⟨areaIndex (3,4,5),true,(541031/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(541031/1000000)⟩, ⟨areaIndex (4,5,7),true,(182067/1000000)⟩, ⟨areaIndex (2,4,5),true,(154119/250000)⟩,
    ⟨areaIndex (0,5,8),true,(562941/1000000)⟩, ⟨areaIndex (4,6,9),true,(110607/1000000)⟩, ⟨areaIndex (4,6,8),true,(771/6250)⟩,
    ⟨areaIndex (4,1,6),true,(32101/200000)⟩, ⟨areaIndex (4,7,8),false,(316959/500000)⟩, ⟨areaIndex (2,4,7),true,(406969/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(4261/12500)⟩, ⟨areaIndex (3,1,9),true,(368089/1000000)⟩, ⟨areaIndex (0,3,9),true,(266773/1000000)⟩] ++ state22

theorem areaSteps23_checked : replay facts clauses state22 areaSteps23 = some state23 := by
  decide +kernel

def areaSteps24 : List Step :=
  [⟨.polynomial 71,[360, 249, 354, 29, 305],⟨areaIndex (0,1,8),true,(539013/1000000)⟩⟩, ⟨.polynomial 26,[355, 321, 17, 7, 34],⟨areaIndex (4,1,7),true,(36911/250000)⟩⟩,
    ⟨.polynomial 51,[20, 24, 34, 25, 29],⟨areaIndex (0,7,8),true,(66411/250000)⟩⟩, ⟨.polynomial 72,[35, 320, 46, 326, 41],⟨areaIndex (0,6,7),true,(95141/1000000)⟩⟩,
    ⟨.polynomial 28,[13, 344, 351, 35, 318],⟨areaIndex (4,8,9),true,(10739/100000)⟩⟩, ⟨.polynomial 76,[4, 345, 352, 34, 319],⟨areaIndex (1,8,9),true,(50437/250000)⟩⟩,
    ⟨.polynomial 66,[51, 341, 21, 350, 292],⟨areaIndex (2,4,9),true,(29461/200000)⟩⟩, ⟨.polynomial 70,[51, 347, 354, 49, 294],⟨areaIndex (5,8,9),true,(212773/1000000)⟩⟩,
    ⟨.polynomial 67,[51, 337, 355, 54, 294],⟨areaIndex (7,8,9),true,(24783/200000)⟩⟩, ⟨.polynomial 55,[344, 0, 338, 256, 301],⟨areaIndex (3,7,9),true,(250749/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[371, 29, 47, 301, 300, 299, 298],⟨areaIndex (0,2,9),true,(37283/125000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[47, 366, 14, 302, 301, 300, 299],⟨areaIndex (0,5,9),true,(129473/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(129473/250000)⟩, ⟨areaIndex (0,2,9),true,(37283/125000)⟩, ⟨areaIndex (3,7,9),true,(250749/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(24783/200000)⟩, ⟨areaIndex (5,8,9),true,(212773/1000000)⟩, ⟨areaIndex (2,4,9),true,(29461/200000)⟩,
    ⟨areaIndex (1,8,9),true,(50437/250000)⟩, ⟨areaIndex (4,8,9),true,(10739/100000)⟩, ⟨areaIndex (0,6,7),true,(95141/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(66411/250000)⟩, ⟨areaIndex (4,1,7),true,(36911/250000)⟩, ⟨areaIndex (0,1,8),true,(539013/1000000)⟩] ++ state23

theorem areaSteps24_checked : replay facts clauses state23 areaSteps24 = some state24 := by
  decide +kernel

def areaSteps25 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[30, 44, 9, 303, 302, 301, 300],⟨areaIndex (0,7,9),true,(60553/250000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[27, 15, 43, 304, 303, 302, 301],⟨areaIndex (2,5,9),true,(439829/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[27, 357, 43, 305, 304, 303, 302],⟨areaIndex (2,1,9),true,(28373/62500)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[27, 23, 43, 306, 305, 304, 303],⟨areaIndex (2,7,9),true,(302493/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[16, 41, 307, 306, 305, 304],⟨areaIndex (3,5,9),true,(307493/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[44, 24, 308, 307, 306, 305],⟨areaIndex (4,7,9),false,(502701/1000000)⟩⟩,
    ⟨.polynomial 0,[7, 365, 358],⟨areaIndex (0,2,8),true,(60533/125000)⟩⟩, ⟨.polynomial 38,[37, 368, 352],⟨areaIndex (0,3,5),true,(195803/500000)⟩⟩,
    ⟨.polynomial 1,[31, 367, 349],⟨areaIndex (0,3,8),true,(452773/1000000)⟩⟩, ⟨.polynomial 2,[330, 370, 22],⟨areaIndex (0,4,7),false,(48193/100000)⟩⟩,
    ⟨.polynomial 3,[330, 375, 28],⟨areaIndex (0,1,6),false,(564961/1000000)⟩⟩, ⟨.polynomial 73,[376, 19, 346],⟨areaIndex (0,4,7),true,(281141/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(281141/1000000)⟩, ⟨areaIndex (0,1,6),false,(564961/1000000)⟩, ⟨areaIndex (0,4,7),false,(48193/100000)⟩,
    ⟨areaIndex (0,3,8),true,(452773/1000000)⟩, ⟨areaIndex (0,3,5),true,(195803/500000)⟩, ⟨areaIndex (0,2,8),true,(60533/125000)⟩,
    ⟨areaIndex (4,7,9),false,(502701/1000000)⟩, ⟨areaIndex (3,5,9),true,(307493/1000000)⟩, ⟨areaIndex (2,7,9),true,(302493/1000000)⟩,
    ⟨areaIndex (2,1,9),true,(28373/62500)⟩, ⟨areaIndex (2,5,9),true,(439829/1000000)⟩, ⟨areaIndex (0,7,9),true,(60553/250000)⟩] ++ state24

theorem areaSteps25_checked : replay facts clauses state24 areaSteps25 = some state25 := by
  decide +kernel

def areaSteps26 : List Step :=
  [⟨.polynomial 39,[17, 364, 19],⟨areaIndex (2,4,8),true,(69539/200000)⟩⟩, ⟨.polynomial 40,[11, 365, 17],⟨areaIndex (2,5,8),true,(372801/500000)⟩⟩,
    ⟨.polynomial 41,[11, 366, 20],⟨areaIndex (2,1,8),true,(187179/250000)⟩⟩, ⟨.polynomial 56,[11, 367, 18],⟨areaIndex (2,7,8),true,(32463/62500)⟩⟩,
    ⟨.polynomial 42,[329, 358, 26],⟨areaIndex (3,4,7),false,(18119/25000)⟩⟩, ⟨.polynomial 57,[364, 358, 24],⟨areaIndex (3,4,8),true,(29339/100000)⟩⟩,
    ⟨.polynomial 43,[13, 359, 22],⟨areaIndex (3,5,8),true,(306633/500000)⟩⟩, ⟨.polynomial 4,[41, 360, 25],⟨areaIndex (3,1,8),true,(662837/1000000)⟩⟩,
    ⟨.polynomial 44,[22, 361, 23],⟨areaIndex (3,7,8),true,(29229/62500)⟩⟩, ⟨.polynomial 58,[356, 38, 351],⟨areaIndex (4,7,8),true,(3867/12500)⟩⟩,
    ⟨.polynomial 77,[357, 38, 351],⟨areaIndex (4,7,9),true,(296607/1000000)⟩⟩, ⟨.polynomial 5,[396, 389, 395, 52, 350],⟨areaIndex (0,3,1),true,(84537/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,1),true,(84537/500000)⟩, ⟨areaIndex (4,7,9),true,(296607/1000000)⟩, ⟨areaIndex (4,7,8),true,(3867/12500)⟩,
    ⟨areaIndex (3,7,8),true,(29229/62500)⟩, ⟨areaIndex (3,1,8),true,(662837/1000000)⟩, ⟨areaIndex (3,5,8),true,(306633/500000)⟩,
    ⟨areaIndex (3,4,8),true,(29339/100000)⟩, ⟨areaIndex (3,4,7),false,(18119/25000)⟩, ⟨areaIndex (2,7,8),true,(32463/62500)⟩,
    ⟨areaIndex (2,1,8),true,(187179/250000)⟩, ⟨areaIndex (2,5,8),true,(372801/500000)⟩, ⟨areaIndex (2,4,8),true,(69539/200000)⟩] ++ state25

theorem areaSteps26_checked : replay facts clauses state25 areaSteps26 = some state26 := by
  decide +kernel

def areaSteps27 : List Step :=
  [⟨.polynomial 6,[55, 386, 396, 391, 344],⟨areaIndex (0,2,5),true,(65519/500000)⟩⟩, ⟨.polynomial 7,[0, 46, 18, 392, 344],⟨areaIndex (0,2,4),true,(116299/250000)⟩⟩,
    ⟨.polynomial 59,[55, 387, 18, 14, 347],⟨areaIndex (0,3,7),true,(21097/100000)⟩⟩, ⟨.polynomial 45,[19, 48, 18, 394, 346],⟨areaIndex (0,3,4),true,(547017/1000000)⟩⟩,
    ⟨.polynomial 9,[394, 389, 16, 390, 349],⟨areaIndex (0,1,7),true,(119799/1000000)⟩⟩, ⟨.polynomial 60,[396, 388, 50, 29, 348],⟨areaIndex (0,4,9),true,(36819/125000)⟩⟩,
    ⟨.polynomial 12,[403, 25, 22, 386, 328],⟨areaIndex (2,3,5),true,(22239/125000)⟩⟩, ⟨.polynomial 61,[404, 11, 7, 388, 353],⟨areaIndex (2,3,1),true,(140301/1000000)⟩⟩,
    ⟨.polynomial 62,[405, 34, 5, 388, 330],⟨areaIndex (2,3,7),true,(117501/1000000)⟩⟩, ⟨.polynomial 46,[5, 374, 24, 380, 345],⟨areaIndex (0,3,9),true,(27267/100000)⟩⟩,
    ⟨.polynomial 16,[384, 375, 381, 14, 346],⟨areaIndex (3,1,9),true,(185023/500000)⟩⟩, ⟨.polynomial 68,[9, 296, 401, 22, 352],⟨areaIndex (0,4,8),true,(173927/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(173927/500000)⟩, ⟨areaIndex (3,1,9),true,(185023/500000)⟩, ⟨areaIndex (0,3,9),true,(27267/100000)⟩,
    ⟨areaIndex (2,3,7),true,(117501/1000000)⟩, ⟨areaIndex (2,3,1),true,(140301/1000000)⟩, ⟨areaIndex (2,3,5),true,(22239/125000)⟩,
    ⟨areaIndex (0,4,9),true,(36819/125000)⟩, ⟨areaIndex (0,1,7),true,(119799/1000000)⟩, ⟨areaIndex (0,3,4),true,(547017/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(21097/100000)⟩, ⟨areaIndex (0,2,4),true,(116299/250000)⟩, ⟨areaIndex (0,2,5),true,(65519/500000)⟩] ++ state26

theorem areaSteps27_checked : replay facts clauses state26 areaSteps27 = some state27 := by
  decide +kernel

def areaSteps28 : List Step :=
  [⟨.polynomial 63,[10, 14, 24, 23, 290],⟨areaIndex (2,4,7),true,(83611/200000)⟩⟩, ⟨.polynomial 74,[291, 20, 25, 19, 9],⟨areaIndex (4,7,8),false,(615111/1000000)⟩⟩,
    ⟨.polynomial 21,[404, 373, 403, 48, 28],⟨areaIndex (4,1,6),true,(32483/200000)⟩⟩, ⟨.polynomial 49,[404, 17, 3, 374, 29],⟨areaIndex (4,6,8),true,(5073/40000)⟩⟩,
    ⟨.polynomial 75,[405, 17, 10, 375, 30],⟨areaIndex (4,6,9),true,(57039/500000)⟩⟩, ⟨.polynomial 64,[16, 379, 408, 27, 359],⟨areaIndex (0,5,8),true,(590911/1000000)⟩⟩,
    ⟨.polynomial 64,[17, 380, 409, 28, 361],⟨areaIndex (2,4,5),true,(323553/500000)⟩⟩, ⟨.polynomial 23,[410, 388, 404, 55, 367],⟨areaIndex (4,5,7),true,(186457/1000000)⟩⟩,
    ⟨.polynomial 65,[36, 382, 411, 25, 363],⟨areaIndex (3,4,5),true,(282251/500000)⟩⟩, ⟨.polynomial 71,[417, 306, 411, 30, 362],⟨areaIndex (0,1,8),true,(1091/2000)⟩⟩,
    ⟨.polynomial 26,[412, 378, 17, 7, 35],⟨areaIndex (4,1,7),true,(148681/1000000)⟩⟩, ⟨.polynomial 78,[393, 308, 27, 387, 360],⟨areaIndex (5,1,8),true,(31991/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,1,8),true,(31991/250000)⟩, ⟨areaIndex (4,1,7),true,(148681/1000000)⟩, ⟨areaIndex (0,1,8),true,(1091/2000)⟩,
    ⟨areaIndex (3,4,5),true,(282251/500000)⟩, ⟨areaIndex (4,5,7),true,(186457/1000000)⟩, ⟨areaIndex (2,4,5),true,(323553/500000)⟩,
    ⟨areaIndex (0,5,8),true,(590911/1000000)⟩, ⟨areaIndex (4,6,9),true,(57039/500000)⟩, ⟨areaIndex (4,6,8),true,(5073/40000)⟩,
    ⟨areaIndex (4,1,6),true,(32483/200000)⟩, ⟨areaIndex (4,7,8),false,(615111/1000000)⟩, ⟨areaIndex (2,4,7),true,(83611/200000)⟩] ++ state27

theorem areaSteps28_checked : replay facts clauses state27 areaSteps28 = some state28 := by
  decide +kernel

def areaSteps29 : List Step :=
  [⟨.polynomial 51,[21, 26, 36, 27, 31],⟨areaIndex (0,7,8),true,(135731/500000)⟩⟩, ⟨.polynomial 72,[37, 378, 48, 384, 43],⟨areaIndex (0,6,7),true,(4841/50000)⟩⟩,
    ⟨.polynomial 28,[14, 402, 409, 37, 376],⟨areaIndex (4,8,9),true,(343/3125)⟩⟩, ⟨.polynomial 76,[5, 403, 410, 36, 377],⟨areaIndex (1,8,9),true,(25529/125000)⟩⟩,
    ⟨.polynomial 66,[53, 399, 22, 408, 350],⟨areaIndex (2,4,9),true,(9429/62500)⟩⟩, ⟨.polynomial 70,[53, 405, 412, 51, 352],⟨areaIndex (5,8,9),true,(220827/1000000)⟩⟩,
    ⟨.polynomial 79,[53, 406, 413, 50, 353],⟨areaIndex (7,8,9),true,(25119/200000)⟩⟩, ⟨.polynomial 55,[402, 0, 396, 32, 359],⟨areaIndex (3,7,9),true,(253321/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[429, 30, 49, 359, 358, 357, 356],⟨areaIndex (0,2,9),true,(9413/31250)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[49, 424, 15, 360, 359, 358, 357],⟨areaIndex (0,5,9),true,(528433/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 46, 9, 361, 360, 359, 358],⟨areaIndex (0,7,9),true,(49321/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[28, 16, 45, 362, 361, 360, 359],⟨areaIndex (2,5,9),true,(230349/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(230349/500000)⟩, ⟨areaIndex (0,7,9),true,(49321/200000)⟩, ⟨areaIndex (0,5,9),true,(528433/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(9413/31250)⟩, ⟨areaIndex (3,7,9),true,(253321/1000000)⟩, ⟨areaIndex (7,8,9),true,(25119/200000)⟩,
    ⟨areaIndex (5,8,9),true,(220827/1000000)⟩, ⟨areaIndex (2,4,9),true,(9429/62500)⟩, ⟨areaIndex (1,8,9),true,(25529/125000)⟩,
    ⟨areaIndex (4,8,9),true,(343/3125)⟩, ⟨areaIndex (0,6,7),true,(4841/50000)⟩, ⟨areaIndex (0,7,8),true,(135731/500000)⟩] ++ state28

theorem areaSteps29_checked : replay facts clauses state28 areaSteps29 = some state29 := by
  decide +kernel

def areaSteps30 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 2,1, true⟩,[28, 415, 45, 363, 362, 361, 360],⟨areaIndex (2,1,9),true,(457241/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[28, 24, 45, 364, 363, 362, 361],⟨areaIndex (2,7,9),true,(309081/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[17, 43, 365, 364, 363, 362],⟨areaIndex (3,5,9),true,(321209/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[46, 25, 366, 365, 364, 363],⟨areaIndex (4,7,9),false,(248597/500000)⟩⟩,
    ⟨.polynomial 0,[7, 423, 416],⟨areaIndex (0,2,8),true,(30451/62500)⟩⟩, ⟨.polynomial 38,[38, 426, 410],⟨areaIndex (0,3,5),true,(39697/100000)⟩⟩,
    ⟨.polynomial 1,[32, 425, 407],⟨areaIndex (0,3,8),true,(45867/100000)⟩⟩, ⟨.polynomial 2,[388, 428, 23],⟨areaIndex (0,4,7),false,(23877/50000)⟩⟩,
    ⟨.polynomial 3,[388, 433, 29],⟨areaIndex (0,1,6),false,(563051/1000000)⟩⟩, ⟨.polynomial 73,[434, 19, 404],⟨areaIndex (0,4,7),true,(14141/50000)⟩⟩,
    ⟨.polynomial 39,[17, 422, 19],⟨areaIndex (2,4,8),true,(44203/125000)⟩⟩, ⟨.polynomial 40,[11, 423, 17],⟨areaIndex (2,5,8),true,(30981/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(30981/40000)⟩, ⟨areaIndex (2,4,8),true,(44203/125000)⟩, ⟨areaIndex (0,4,7),true,(14141/50000)⟩,
    ⟨areaIndex (0,1,6),false,(563051/1000000)⟩, ⟨areaIndex (0,4,7),false,(23877/50000)⟩, ⟨areaIndex (0,3,8),true,(45867/100000)⟩,
    ⟨areaIndex (0,3,5),true,(39697/100000)⟩, ⟨areaIndex (0,2,8),true,(30451/62500)⟩, ⟨areaIndex (4,7,9),false,(248597/500000)⟩,
    ⟨areaIndex (3,5,9),true,(321209/1000000)⟩, ⟨areaIndex (2,7,9),true,(309081/1000000)⟩, ⟨areaIndex (2,1,9),true,(457241/1000000)⟩] ++ state29

theorem areaSteps30_checked : replay facts clauses state29 areaSteps30 = some state30 := by
  decide +kernel

def areaSteps31 : List Step :=
  [⟨.polynomial 41,[11, 424, 20],⟨areaIndex (2,1,8),true,(754473/1000000)⟩⟩, ⟨.polynomial 56,[11, 425, 18],⟨areaIndex (2,7,8),true,(131919/250000)⟩⟩,
    ⟨.polynomial 42,[387, 416, 27],⟨areaIndex (3,4,7),false,(723723/1000000)⟩⟩, ⟨.polynomial 57,[422, 416, 24],⟨areaIndex (3,4,8),true,(3697/12500)⟩⟩,
    ⟨.polynomial 43,[13, 417, 22],⟨areaIndex (3,5,8),true,(158759/250000)⟩⟩, ⟨.polynomial 4,[42, 418, 25],⟨areaIndex (3,1,8),true,(333639/500000)⟩⟩,
    ⟨.polynomial 44,[22, 419, 23],⟨areaIndex (3,7,8),true,(117979/250000)⟩⟩, ⟨.polynomial 58,[414, 39, 409],⟨areaIndex (4,7,8),true,(12513/40000)⟩⟩,
    ⟨.polynomial 77,[415, 39, 409],⟨areaIndex (4,7,9),true,(150039/500000)⟩⟩, ⟨.polynomial 6,[55, 443, 453, 448, 401],⟨areaIndex (0,2,5),true,(32929/250000)⟩⟩,
    ⟨.polynomial 7,[0, 46, 17, 449, 401],⟨areaIndex (0,2,4),true,(29319/62500)⟩⟩, ⟨.polynomial 59,[55, 444, 17, 13, 404],⟨areaIndex (0,3,7),true,(107757/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(107757/500000)⟩, ⟨areaIndex (0,2,4),true,(29319/62500)⟩, ⟨areaIndex (0,2,5),true,(32929/250000)⟩,
    ⟨areaIndex (4,7,9),true,(150039/500000)⟩, ⟨areaIndex (4,7,8),true,(12513/40000)⟩, ⟨areaIndex (3,7,8),true,(117979/250000)⟩,
    ⟨areaIndex (3,1,8),true,(333639/500000)⟩, ⟨areaIndex (3,5,8),true,(158759/250000)⟩, ⟨areaIndex (3,4,8),true,(3697/12500)⟩,
    ⟨areaIndex (3,4,7),false,(723723/1000000)⟩, ⟨areaIndex (2,7,8),true,(131919/250000)⟩, ⟨areaIndex (2,1,8),true,(754473/1000000)⟩] ++ state30

theorem areaSteps31_checked : replay facts clauses state30 areaSteps31 = some state31 := by
  decide +kernel

def areaSteps32 : List Step :=
  [⟨.polynomial 45,[18, 48, 17, 451, 403],⟨areaIndex (0,3,4),true,(278817/500000)⟩⟩, ⟨.polynomial 9,[451, 446, 15, 447, 406],⟨areaIndex (0,1,7),true,(60003/500000)⟩⟩,
    ⟨.polynomial 60,[453, 445, 50, 28, 405],⟨areaIndex (0,4,9),true,(60689/200000)⟩⟩, ⟨.polynomial 12,[460, 24, 21, 443, 385],⟨areaIndex (2,3,5),true,(182767/1000000)⟩⟩,
    ⟨.polynomial 62,[461, 32, 4, 444, 386],⟨areaIndex (2,3,7),true,(7457/62500)⟩⟩, ⟨.polynomial 46,[4, 430, 22, 436, 401],⟨areaIndex (0,3,9),true,(277173/1000000)⟩⟩,
    ⟨.polynomial 16,[440, 431, 437, 12, 402],⟨areaIndex (3,1,9),true,(371257/1000000)⟩⟩, ⟨.polynomial 63,[8, 11, 21, 20, 345],⟨areaIndex (2,4,7),true,(426869/1000000)⟩⟩,
    ⟨.polynomial 74,[7, 12, 22, 16, 17],⟨areaIndex (0,4,8),true,(89153/250000)⟩⟩, ⟨.polynomial 74,[347, 18, 23, 17, 8],⟨areaIndex (4,7,8),false,(600239/1000000)⟩⟩,
    ⟨.polynomial 21,[460, 429, 459, 47, 26],⟨areaIndex (4,1,6),true,(16411/100000)⟩⟩, ⟨.polynomial 49,[460, 15, 2, 430, 27],⟨areaIndex (4,6,8),true,(130371/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(130371/1000000)⟩, ⟨areaIndex (4,1,6),true,(16411/100000)⟩, ⟨areaIndex (4,7,8),false,(600239/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(89153/250000)⟩, ⟨areaIndex (2,4,7),true,(426869/1000000)⟩, ⟨areaIndex (3,1,9),true,(371257/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(277173/1000000)⟩, ⟨areaIndex (2,3,7),true,(7457/62500)⟩, ⟨areaIndex (2,3,5),true,(182767/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(60689/200000)⟩, ⟨areaIndex (0,1,7),true,(60003/500000)⟩, ⟨areaIndex (0,3,4),true,(278817/500000)⟩] ++ state31

theorem areaSteps32_checked : replay facts clauses state31 areaSteps32 = some state32 := by
  decide +kernel

def areaSteps33 : List Step :=
  [⟨.polynomial 75,[461, 15, 9, 431, 28],⟨areaIndex (4,6,9),true,(58767/500000)⟩⟩, ⟨.polynomial 64,[15, 435, 464, 25, 415],⟨areaIndex (0,5,8),true,(613377/1000000)⟩⟩,
    ⟨.polynomial 64,[16, 436, 465, 26, 417],⟨areaIndex (2,4,5),true,(671707/1000000)⟩⟩, ⟨.polynomial 80,[17, 51, 461, 27, 418],⟨areaIndex (2,5,1),true,(543/5000)⟩⟩,
    ⟨.polynomial 23,[467, 445, 461, 55, 424],⟨areaIndex (4,5,7),true,(190001/1000000)⟩⟩, ⟨.polynomial 65,[35, 439, 468, 24, 420],⟨areaIndex (3,4,5),true,(583571/1000000)⟩⟩,
    ⟨.polynomial 71,[474, 363, 468, 29, 419],⟨areaIndex (0,1,8),true,(109907/200000)⟩⟩, ⟨.polynomial 26,[469, 435, 17, 8, 34],⟨areaIndex (4,1,7),true,(74803/500000)⟩⟩,
    ⟨.polynomial 78,[450, 365, 26, 444, 417],⟨areaIndex (5,1,8),true,(16049/125000)⟩⟩, ⟨.polynomial 51,[21, 25, 35, 26, 30],⟨areaIndex (0,7,8),true,(69393/250000)⟩⟩,
    ⟨.polynomial 72,[36, 435, 47, 441, 42],⟨areaIndex (0,6,7),true,(24757/250000)⟩⟩, ⟨.polynomial 28,[14, 459, 466, 36, 433],⟨areaIndex (4,8,9),true,(56039/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(56039/500000)⟩, ⟨areaIndex (0,6,7),true,(24757/250000)⟩, ⟨areaIndex (0,7,8),true,(69393/250000)⟩,
    ⟨areaIndex (5,1,8),true,(16049/125000)⟩, ⟨areaIndex (4,1,7),true,(74803/500000)⟩, ⟨areaIndex (0,1,8),true,(109907/200000)⟩,
    ⟨areaIndex (3,4,5),true,(583571/1000000)⟩, ⟨areaIndex (4,5,7),true,(190001/1000000)⟩, ⟨areaIndex (2,5,1),true,(543/5000)⟩,
    ⟨areaIndex (2,4,5),true,(671707/1000000)⟩, ⟨areaIndex (0,5,8),true,(613377/1000000)⟩, ⟨areaIndex (4,6,9),true,(58767/500000)⟩] ++ state32

theorem areaSteps33_checked : replay facts clauses state32 areaSteps33 = some state33 := by
  decide +kernel

def areaSteps34 : List Step :=
  [⟨.polynomial 76,[5, 460, 467, 35, 434],⟨areaIndex (1,8,9),true,(205777/1000000)⟩⟩, ⟨.polynomial 66,[52, 456, 22, 465, 407],⟨areaIndex (2,4,9),true,(76939/500000)⟩⟩,
    ⟨.polynomial 70,[52, 462, 469, 50, 409],⟨areaIndex (5,8,9),true,(228069/1000000)⟩⟩, ⟨.polynomial 79,[52, 463, 470, 49, 410],⟨areaIndex (7,8,9),true,(128127/1000000)⟩⟩,
    ⟨.polynomial 55,[459, 0, 453, 31, 416],⟨areaIndex (3,7,9),true,(256923/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[486, 30, 48, 416, 415, 414, 413],⟨areaIndex (0,2,9),true,(303087/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[48, 481, 16, 417, 416, 415, 414],⟨areaIndex (0,5,9),true,(268499/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[31, 45, 9, 418, 417, 416, 415],⟨areaIndex (0,7,9),true,(50159/200000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[28, 17, 44, 419, 418, 417, 416],⟨areaIndex (2,5,9),true,(238751/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[28, 25, 43, 420, 419, 418, 417],⟨areaIndex (2,7,9),true,(314563/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[16, 41, 421, 420, 419, 418],⟨areaIndex (3,5,9),true,(332347/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[44, 25, 422, 421, 420, 419],⟨areaIndex (4,7,9),false,(492667/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(492667/1000000)⟩, ⟨areaIndex (3,5,9),true,(332347/1000000)⟩, ⟨areaIndex (2,7,9),true,(314563/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(238751/500000)⟩, ⟨areaIndex (0,7,9),true,(50159/200000)⟩, ⟨areaIndex (0,5,9),true,(268499/500000)⟩,
    ⟨areaIndex (0,2,9),true,(303087/1000000)⟩, ⟨areaIndex (3,7,9),true,(256923/1000000)⟩, ⟨areaIndex (7,8,9),true,(128127/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(228069/1000000)⟩, ⟨areaIndex (2,4,9),true,(76939/500000)⟩, ⟨areaIndex (1,8,9),true,(205777/1000000)⟩] ++ state33

theorem areaSteps34_checked : replay facts clauses state33 areaSteps34 = some state34 := by
  decide +kernel

def areaSteps35 : List Step :=
  [⟨.polynomial 0,[6, 479, 472],⟨areaIndex (0,2,8),true,(489087/1000000)⟩⟩, ⟨.polynomial 38,[37, 482, 466],⟨areaIndex (0,3,5),true,(200757/500000)⟩⟩,
    ⟨.polynomial 1,[32, 481, 463],⟨areaIndex (0,3,8),true,(463173/1000000)⟩⟩, ⟨.polynomial 2,[444, 484, 22],⟨areaIndex (0,4,7),false,(118499/250000)⟩⟩,
    ⟨.polynomial 3,[444, 489, 29],⟨areaIndex (0,1,6),false,(140339/250000)⟩⟩, ⟨.polynomial 73,[490, 18, 460],⟨areaIndex (0,4,7),true,(71257/250000)⟩⟩,
    ⟨.polynomial 39,[16, 478, 18],⟨areaIndex (2,4,8),true,(89739/250000)⟩⟩, ⟨.polynomial 40,[10, 479, 16],⟨areaIndex (2,5,8),true,(798571/1000000)⟩⟩,
    ⟨.polynomial 56,[10, 480, 16],⟨areaIndex (2,7,8),true,(53569/100000)⟩⟩, ⟨.polynomial 42,[442, 471, 25],⟨areaIndex (3,4,7),false,(361399/500000)⟩⟩,
    ⟨.polynomial 57,[477, 471, 22],⟨areaIndex (3,4,8),true,(149039/500000)⟩⟩, ⟨.polynomial 43,[12, 472, 20],⟨areaIndex (3,5,8),true,(81677/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(81677/125000)⟩, ⟨areaIndex (3,4,8),true,(149039/500000)⟩, ⟨areaIndex (3,4,7),false,(361399/500000)⟩,
    ⟨areaIndex (2,7,8),true,(53569/100000)⟩, ⟨areaIndex (2,5,8),true,(798571/1000000)⟩, ⟨areaIndex (2,4,8),true,(89739/250000)⟩,
    ⟨areaIndex (0,4,7),true,(71257/250000)⟩, ⟨areaIndex (0,1,6),false,(140339/250000)⟩, ⟨areaIndex (0,4,7),false,(118499/250000)⟩,
    ⟨areaIndex (0,3,8),true,(463173/1000000)⟩, ⟨areaIndex (0,3,5),true,(200757/500000)⟩, ⟨areaIndex (0,2,8),true,(489087/1000000)⟩] ++ state34

theorem areaSteps35_checked : replay facts clauses state34 areaSteps35 = some state35 := by
  decide +kernel

def areaSteps36 : List Step :=
  [⟨.polynomial 43,[443, 473, 21],⟨areaIndex (3,5,9),false,(431083/1000000)⟩⟩, ⟨.polynomial 4,[42, 474, 24],⟨areaIndex (3,1,8),true,(335017/500000)⟩⟩,
    ⟨.polynomial 44,[21, 475, 22],⟨areaIndex (3,7,8),true,(9561/20000)⟩⟩, ⟨.polynomial 58,[470, 39, 465],⟨areaIndex (4,7,8),true,(316371/1000000)⟩⟩,
    ⟨.polynomial 77,[471, 39, 465],⟨areaIndex (4,7,9),true,(151767/500000)⟩⟩, ⟨.polynomial 6,[54, 499, 509, 504, 457],⟨areaIndex (0,2,5),true,(413/3125)⟩⟩,
    ⟨.polynomial 7,[0, 45, 17, 505, 457],⟨areaIndex (0,2,4),true,(472293/1000000)⟩⟩, ⟨.polynomial 59,[54, 500, 17, 13, 460],⟨areaIndex (0,3,7),true,(219687/1000000)⟩⟩,
    ⟨.polynomial 45,[18, 47, 17, 507, 459],⟨areaIndex (0,3,4),true,(1774/3125)⟩⟩, ⟨.polynomial 9,[507, 502, 15, 503, 462],⟨areaIndex (0,1,7),true,(120277/1000000)⟩⟩,
    ⟨.polynomial 60,[509, 501, 49, 27, 461],⟨areaIndex (0,4,9),true,(312831/1000000)⟩⟩, ⟨.polynomial 81,[515, 15, 22, 43, 458],⟨areaIndex (0,2,5),true,(134897/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(134897/1000000)⟩, ⟨areaIndex (0,4,9),true,(312831/1000000)⟩, ⟨areaIndex (0,1,7),true,(120277/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(1774/3125)⟩, ⟨areaIndex (0,3,7),true,(219687/1000000)⟩, ⟨areaIndex (0,2,4),true,(472293/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(413/3125)⟩, ⟨areaIndex (4,7,9),true,(151767/500000)⟩, ⟨areaIndex (4,7,8),true,(316371/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(9561/20000)⟩, ⟨areaIndex (3,1,8),true,(335017/500000)⟩, ⟨areaIndex (3,5,9),false,(431083/1000000)⟩] ++ state35

theorem areaSteps36_checked : replay facts clauses state35 areaSteps36 = some state36 := by
  decide +kernel

def areaSteps37 : List Step :=
  [⟨.polynomial 12,[517, 25, 22, 500, 442],⟨areaIndex (2,3,5),true,(93379/500000)⟩⟩, ⟨.polynomial 62,[518, 32, 5, 501, 443],⟨areaIndex (2,3,7),true,(121291/1000000)⟩⟩,
    ⟨.polynomial 46,[5, 487, 23, 493, 458],⟨areaIndex (0,3,9),true,(281141/1000000)⟩⟩, ⟨.polynomial 63,[8, 11, 21, 20, 401],⟨areaIndex (2,4,7),true,(27217/62500)⟩⟩,
    ⟨.polynomial 74,[7, 12, 22, 17, 18],⟨areaIndex (0,4,8),true,(366019/1000000)⟩⟩, ⟨.polynomial 74,[403, 19, 23, 18, 8],⟨areaIndex (4,7,8),false,(586361/1000000)⟩⟩,
    ⟨.polynomial 21,[516, 485, 515, 46, 26],⟨areaIndex (4,1,6),true,(165519/1000000)⟩⟩, ⟨.polynomial 49,[516, 15, 2, 486, 27],⟨areaIndex (4,6,8),true,(133887/1000000)⟩⟩,
    ⟨.polynomial 75,[517, 15, 9, 487, 28],⟨areaIndex (4,6,9),true,(120933/1000000)⟩⟩, ⟨.polynomial 64,[9, 491, 520, 25, 471],⟨areaIndex (0,5,8),true,(25293/40000)⟩⟩,
    ⟨.polynomial 64,[10, 492, 521, 26, 473],⟨areaIndex (2,4,5),true,(346229/500000)⟩⟩, ⟨.polynomial 80,[11, 50, 517, 27, 474],⟨areaIndex (2,5,1),true,(1119/10000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,1),true,(1119/10000)⟩, ⟨areaIndex (2,4,5),true,(346229/500000)⟩, ⟨areaIndex (0,5,8),true,(25293/40000)⟩,
    ⟨areaIndex (4,6,9),true,(120933/1000000)⟩, ⟨areaIndex (4,6,8),true,(133887/1000000)⟩, ⟨areaIndex (4,1,6),true,(165519/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(586361/1000000)⟩, ⟨areaIndex (0,4,8),true,(366019/1000000)⟩, ⟨areaIndex (2,4,7),true,(27217/62500)⟩,
    ⟨areaIndex (0,3,9),true,(281141/1000000)⟩, ⟨areaIndex (2,3,7),true,(121291/1000000)⟩, ⟨areaIndex (2,3,5),true,(93379/500000)⟩] ++ state36

theorem areaSteps37_checked : replay facts clauses state36 areaSteps37 = some state37 := by
  decide +kernel

def areaSteps38 : List Step :=
  [⟨.polynomial 23,[523, 501, 517, 54, 480],⟨areaIndex (4,5,7),true,(2411/12500)⟩⟩, ⟨.polynomial 65,[35, 495, 524, 25, 476],⟨areaIndex (3,4,5),true,(74959/125000)⟩⟩,
    ⟨.polynomial 82,[525, 47, 43, 496, 477],⟨areaIndex (4,5,9),true,(254403/1000000)⟩⟩, ⟨.polynomial 26,[525, 491, 17, 8, 34],⟨areaIndex (4,1,7),true,(150439/1000000)⟩⟩,
    ⟨.polynomial 78,[506, 421, 26, 500, 473],⟨areaIndex (5,1,8),true,(128657/1000000)⟩⟩, ⟨.polynomial 51,[21, 25, 35, 26, 31],⟨areaIndex (0,7,8),true,(284671/1000000)⟩⟩,
    ⟨.polynomial 72,[36, 491, 46, 497, 42],⟨areaIndex (0,6,7),true,(50573/500000)⟩⟩, ⟨.polynomial 28,[14, 515, 522, 36, 489],⟨areaIndex (4,8,9),true,(28601/250000)⟩⟩,
    ⟨.polynomial 70,[49, 516, 523, 47, 463],⟨areaIndex (5,8,9),true,(233919/1000000)⟩⟩, ⟨.polynomial 79,[49, 517, 524, 47, 464],⟨areaIndex (7,8,9),true,(130357/1000000)⟩⟩,
    ⟨.polynomial 83,[522, 7, 49, 513, 33],⟨areaIndex (2,4,9),true,(78949/500000)⟩⟩, ⟨.polynomial 55,[514, 1, 508, 30, 471],⟨areaIndex (3,7,9),true,(130167/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130167/500000)⟩, ⟨areaIndex (2,4,9),true,(78949/500000)⟩, ⟨areaIndex (7,8,9),true,(130357/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(233919/1000000)⟩, ⟨areaIndex (4,8,9),true,(28601/250000)⟩, ⟨areaIndex (0,6,7),true,(50573/500000)⟩,
    ⟨areaIndex (0,7,8),true,(284671/1000000)⟩, ⟨areaIndex (5,1,8),true,(128657/1000000)⟩, ⟨areaIndex (4,1,7),true,(150439/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(254403/1000000)⟩, ⟨areaIndex (3,4,5),true,(74959/125000)⟩, ⟨areaIndex (4,5,7),true,(2411/12500)⟩] ++ state37

theorem areaSteps38_checked : replay facts clauses state37 areaSteps38 = some state38 := by
  decide +kernel

def areaSteps39 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,2, false⟩,[541, 29, 47, 471, 470, 469, 468],⟨areaIndex (0,2,9),true,(304467/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[47, 536, 15, 472, 471, 470, 469],⟨areaIndex (0,5,9),true,(544231/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[30, 44, 8, 473, 472, 471, 470],⟨areaIndex (0,7,9),true,(25523/100000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[26, 16, 43, 474, 473, 472, 471],⟨areaIndex (2,5,9),true,(245767/500000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,7, true⟩,[26, 24, 43, 475, 474, 473, 472],⟨areaIndex (2,7,9),true,(159997/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[15, 41, 476, 475, 474, 473],⟨areaIndex (3,5,9),true,(341751/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[44, 24, 477, 476, 475, 474],⟨areaIndex (4,7,9),false,(244231/500000)⟩⟩, ⟨.polynomial 0,[6, 534, 527],⟨areaIndex (0,2,8),true,(490467/1000000)⟩⟩,
    ⟨.polynomial 38,[36, 537, 521],⟨areaIndex (0,3,5),true,(405687/1000000)⟩⟩, ⟨.polynomial 1,[30, 536, 518],⟨areaIndex (0,3,8),true,(467141/1000000)⟩⟩,
    ⟨.polynomial 2,[499, 539, 21],⟨areaIndex (0,4,7),false,(471117/1000000)⟩⟩, ⟨.polynomial 3,[499, 544, 28],⟨areaIndex (0,1,6),false,(559947/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(559947/1000000)⟩, ⟨areaIndex (0,4,7),false,(471117/1000000)⟩, ⟨areaIndex (0,3,8),true,(467141/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(405687/1000000)⟩, ⟨areaIndex (0,2,8),true,(490467/1000000)⟩, ⟨areaIndex (4,7,9),false,(244231/500000)⟩,
    ⟨areaIndex (3,5,9),true,(341751/1000000)⟩, ⟨areaIndex (2,7,9),true,(159997/500000)⟩, ⟨areaIndex (2,5,9),true,(245767/500000)⟩,
    ⟨areaIndex (0,7,9),true,(25523/100000)⟩, ⟨areaIndex (0,5,9),true,(544231/1000000)⟩, ⟨areaIndex (0,2,9),true,(304467/1000000)⟩] ++ state38

theorem areaSteps39_checked : replay facts clauses state38 areaSteps39 = some state39 := by
  decide +kernel

def areaSteps40 : List Step :=
  [⟨.polynomial 73,[545, 17, 515],⟨areaIndex (0,4,7),true,(143573/500000)⟩⟩, ⟨.polynomial 39,[14, 533, 17],⟨areaIndex (2,4,8),true,(182651/500000)⟩⟩,
    ⟨.polynomial 40,[10, 534, 17],⟨areaIndex (2,5,8),true,(818453/1000000)⟩⟩, ⟨.polynomial 40,[499, 535, 18],⟨areaIndex (2,5,9),false,(569381/1000000)⟩⟩,
    ⟨.polynomial 40,[500, 12, 536],⟨areaIndex (5,8,9),false,(155883/500000)⟩⟩, ⟨.polynomial 42,[498, 527, 25],⟨areaIndex (3,4,7),false,(144393/200000)⟩⟩,
    ⟨.polynomial 57,[533, 527, 22],⟨areaIndex (3,4,8),true,(75101/250000)⟩⟩, ⟨.polynomial 43,[13, 528, 22],⟨areaIndex (3,5,8),true,(66867/100000)⟩⟩,
    ⟨.polynomial 44,[20, 529, 22],⟨areaIndex (3,7,8),true,(483691/1000000)⟩⟩, ⟨.polynomial 58,[524, 37, 519],⟨areaIndex (4,7,8),true,(319887/1000000)⟩⟩,
    ⟨.polynomial 77,[525, 37, 519],⟨areaIndex (4,7,9),true,(306933/1000000)⟩⟩, ⟨.polynomial 59,[50, 552, 14, 10, 512],⟨areaIndex (0,3,7),true,(55907/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(55907/250000)⟩, ⟨areaIndex (4,7,9),true,(306933/1000000)⟩, ⟨areaIndex (4,7,8),true,(319887/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(483691/1000000)⟩, ⟨areaIndex (3,5,8),true,(66867/100000)⟩, ⟨areaIndex (3,4,8),true,(75101/250000)⟩,
    ⟨areaIndex (3,4,7),false,(144393/200000)⟩, ⟨areaIndex (5,8,9),false,(155883/500000)⟩, ⟨areaIndex (2,5,9),false,(569381/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(818453/1000000)⟩, ⟨areaIndex (2,4,8),true,(182651/500000)⟩, ⟨areaIndex (0,4,7),true,(143573/500000)⟩] ++ state39

theorem areaSteps40_checked : replay facts clauses state39 areaSteps40 = some state40 := by
  decide +kernel

def areaSteps41 : List Step :=
  [⟨.polynomial 45,[15, 43, 14, 559, 511],⟨areaIndex (0,3,4),true,(23101/40000)⟩⟩, ⟨.polynomial 9,[559, 554, 12, 555, 514],⟨areaIndex (0,1,7),true,(120537/1000000)⟩⟩,
    ⟨.polynomial 81,[566, 11, 18, 38, 509],⟨areaIndex (0,2,5),true,(17341/125000)⟩⟩, ⟨.polynomial 12,[568, 21, 18, 551, 493],⟨areaIndex (2,3,5),true,(190213/1000000)⟩⟩,
    ⟨.polynomial 46,[3, 537, 18, 543, 508],⟨areaIndex (0,3,9),true,(71227/250000)⟩⟩, ⟨.polynomial 15,[39, 538, 544, 9, 509],⟨areaIndex (3,5,9),true,(345911/1000000)⟩⟩,
    ⟨.polynomial 74,[5, 8, 17, 11, 12],⟨areaIndex (0,4,8),true,(375367/1000000)⟩⟩, ⟨.polynomial 74,[453, 13, 18, 12, 6],⟨areaIndex (4,7,8),false,(286641/500000)⟩⟩,
    ⟨.polynomial 21,[566, 535, 565, 40, 21],⟨areaIndex (4,1,6),true,(83347/500000)⟩⟩, ⟨.polynomial 49,[566, 11, 2, 536, 22],⟨areaIndex (4,6,8),true,(27449/200000)⟩⟩,
    ⟨.polynomial 64,[7, 540, 569, 19, 520],⟨areaIndex (0,5,8),true,(648117/1000000)⟩⟩, ⟨.polynomial 64,[8, 541, 570, 20, 522],⟨areaIndex (2,4,5),true,(88719/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(88719/125000)⟩, ⟨areaIndex (0,5,8),true,(648117/1000000)⟩, ⟨areaIndex (4,6,8),true,(27449/200000)⟩,
    ⟨areaIndex (4,1,6),true,(83347/500000)⟩, ⟨areaIndex (4,7,8),false,(286641/500000)⟩, ⟨areaIndex (0,4,8),true,(375367/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(345911/1000000)⟩, ⟨areaIndex (0,3,9),true,(71227/250000)⟩, ⟨areaIndex (2,3,5),true,(190213/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(17341/125000)⟩, ⟨areaIndex (0,1,7),true,(120537/1000000)⟩, ⟨areaIndex (0,3,4),true,(23101/40000)⟩] ++ state40

theorem areaSteps41_checked : replay facts clauses state40 areaSteps41 = some state41 := by
  decide +kernel

def areaSteps42 : List Step :=
  [⟨.polynomial 80,[9, 43, 566, 21, 523],⟨areaIndex (2,5,1),true,(22961/200000)⟩⟩, ⟨.polynomial 23,[572, 550, 566, 47, 529],⟨areaIndex (4,5,7),true,(19531/100000)⟩⟩,
    ⟨.polynomial 65,[29, 544, 573, 18, 525],⟨areaIndex (3,4,5),true,(613081/1000000)⟩⟩, ⟨.polynomial 26,[573, 539, 13, 6, 27],⟨areaIndex (4,1,7),true,(151147/1000000)⟩⟩,
    ⟨.polynomial 51,[16, 18, 27, 19, 22],⟨areaIndex (0,7,8),true,(145731/500000)⟩⟩, ⟨.polynomial 72,[28, 538, 38, 544, 34],⟨areaIndex (0,6,7),true,(3227/31250)⟩⟩,
    ⟨.polynomial 28,[11, 562, 569, 28, 536],⟨areaIndex (4,8,9),true,(1461/12500)⟩⟩, ⟨.polynomial 70,[41, 563, 570, 39, 26],⟨areaIndex (0,2,9),true,(308969/1000000)⟩⟩,
    ⟨.polynomial 70,[42, 564, 571, 40, 511],⟨areaIndex (5,8,9),true,(119411/500000)⟩⟩, ⟨.polynomial 79,[42, 565, 572, 40, 512],⟨areaIndex (7,8,9),true,(16579/125000)⟩⟩,
    ⟨.polynomial 84,[570, 1, 566, 16, 30],⟨areaIndex (3,8,9),true,(95507/1000000)⟩⟩, ⟨.polynomial 55,[562, 1, 0, 24, 519],⟨areaIndex (3,7,9),true,(268703/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(268703/1000000)⟩, ⟨areaIndex (3,8,9),true,(95507/1000000)⟩, ⟨areaIndex (7,8,9),true,(16579/125000)⟩,
    ⟨areaIndex (5,8,9),true,(119411/500000)⟩, ⟨areaIndex (0,2,9),true,(308969/1000000)⟩, ⟨areaIndex (4,8,9),true,(1461/12500)⟩,
    ⟨areaIndex (0,6,7),true,(3227/31250)⟩, ⟨areaIndex (0,7,8),true,(145731/500000)⟩, ⟨areaIndex (4,1,7),true,(151147/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(613081/1000000)⟩, ⟨areaIndex (4,5,7),true,(19531/100000)⟩, ⟨areaIndex (2,5,1),true,(22961/200000)⟩] ++ state41

theorem areaSteps42_checked : replay facts clauses state41 areaSteps42 = some state42 := by
  decide +kernel

def areaSteps43 : List Step :=
  [⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[39, 583, 13, 519, 518, 517, 516],⟨areaIndex (0,5,9),true,(110087/200000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,7, true⟩,[25, 36, 8, 520, 519, 518, 517],⟨areaIndex (0,7,9),true,(259451/1000000)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 2,5, true⟩,[22, 14, 35, 521, 520, 519, 518],⟨areaIndex (2,5,9),true,(503243/1000000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 3,5, true⟩,[12, 31, 522, 521, 520, 519],⟨areaIndex (3,5,9),true,(5462/15625)⟩⟩,
    ⟨.barycentric ⟨(4,3,8), 9, 4,7, true⟩,[34, 20, 523, 522, 521, 520],⟨areaIndex (4,7,9),false,(121129/250000)⟩⟩, ⟨.polynomial 0,[9, 580, 573],⟨areaIndex (0,2,8),true,(494969/1000000)⟩⟩,
    ⟨.polynomial 38,[30, 583, 567],⟨areaIndex (0,3,5),true,(102407/250000)⟩⟩, ⟨.polynomial 1,[26, 582, 8],⟨areaIndex (0,3,8),true,(94683/200000)⟩⟩,
    ⟨.polynomial 2,[545, 585, 18],⟨areaIndex (0,4,7),false,(468687/1000000)⟩⟩, ⟨.polynomial 2,[546, 44, 586],⟨areaIndex (4,5,7),false,(376851/1000000)⟩⟩,
    ⟨.polynomial 73,[591, 16, 561],⟨areaIndex (0,4,7),true,(18079/62500)⟩⟩, ⟨.polynomial 40,[8, 579, 14],⟨areaIndex (2,5,8),true,(167013/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(167013/200000)⟩, ⟨areaIndex (0,4,7),true,(18079/62500)⟩, ⟨areaIndex (4,5,7),false,(376851/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(468687/1000000)⟩, ⟨areaIndex (0,3,8),true,(94683/200000)⟩, ⟨areaIndex (0,3,5),true,(102407/250000)⟩,
    ⟨areaIndex (0,2,8),true,(494969/1000000)⟩, ⟨areaIndex (4,7,9),false,(121129/250000)⟩, ⟨areaIndex (3,5,9),true,(5462/15625)⟩,
    ⟨areaIndex (2,5,9),true,(503243/1000000)⟩, ⟨areaIndex (0,7,9),true,(259451/1000000)⟩, ⟨areaIndex (0,5,9),true,(110087/200000)⟩] ++ state42

theorem areaSteps43_checked : replay facts clauses state42 areaSteps43 = some state43 := by
  decide +kernel

def areaSteps44 : List Step :=
  [⟨.polynomial 40,[544, 580, 15],⟨areaIndex (2,5,9),false,(282239/500000)⟩⟩, ⟨.polynomial 42,[542, 571, 21],⟨areaIndex (3,4,7),false,(721257/1000000)⟩⟩,
    ⟨.polynomial 57,[577, 15, 19],⟨areaIndex (3,4,8),true,(305387/1000000)⟩⟩, ⟨.polynomial 43,[11, 16, 18],⟨areaIndex (3,5,8),true,(683897/1000000)⟩⟩,
    ⟨.polynomial 44,[16, 17, 18],⟨areaIndex (3,7,8),true,(248421/500000)⟩⟩, ⟨.polynomial 58,[568, 31, 563],⟨areaIndex (4,7,8),true,(64649/200000)⟩⟩,
    ⟨.polynomial 59,[41, 595, 11, 7, 555],⟨areaIndex (0,3,7),true,(113739/500000)⟩⟩, ⟨.polynomial 45,[12, 36, 11, 602, 554],⟨areaIndex (0,3,4),true,(294643/500000)⟩⟩,
    ⟨.polynomial 81,[608, 8, 14, 31, 551],⟨areaIndex (0,2,5),true,(7121/50000)⟩⟩, ⟨.polynomial 15,[30, 22, 584, 5, 549],⟨areaIndex (3,5,9),true,(89557/250000)⟩⟩,
    ⟨.polynomial 74,[2, 4, 11, 7, 8],⟨areaIndex (0,4,8),true,(24161/62500)⟩⟩, ⟨.polynomial 49,[604, 5, 0, 574, 14],⟨areaIndex (4,6,8),true,(140847/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(140847/1000000)⟩, ⟨areaIndex (0,4,8),true,(24161/62500)⟩, ⟨areaIndex (3,5,9),true,(89557/250000)⟩,
    ⟨areaIndex (0,2,5),true,(7121/50000)⟩, ⟨areaIndex (0,3,4),true,(294643/500000)⟩, ⟨areaIndex (0,3,7),true,(113739/500000)⟩,
    ⟨areaIndex (4,7,8),true,(64649/200000)⟩, ⟨areaIndex (3,7,8),true,(248421/500000)⟩, ⟨areaIndex (3,5,8),true,(683897/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(305387/1000000)⟩, ⟨areaIndex (3,4,7),false,(721257/1000000)⟩, ⟨areaIndex (2,5,9),false,(282239/500000)⟩] ++ state43

theorem areaSteps44_checked : replay facts clauses state43 areaSteps44 = some state44 := by
  decide +kernel

def areaSteps45 : List Step :=
  [⟨.polynomial 85,[33, 6, 552, 14, 10],⟨areaIndex (4,5,8),true,(48297/500000)⟩⟩, ⟨.polynomial 64,[4, 0, 608, 13, 559],⟨areaIndex (0,5,8),true,(330967/500000)⟩⟩,
    ⟨.polynomial 65,[19, 1, 609, 10, 561],⟨areaIndex (3,4,5),true,(628239/1000000)⟩⟩, ⟨.polynomial 51,[8, 9, 16, 10, 13],⟨areaIndex (0,7,8),true,(301209/1000000)⟩⟩,
    ⟨.polynomial 72,[17, 573, 26, 579, 23],⟨areaIndex (0,6,7),true,(52661/500000)⟩⟩, ⟨.polynomial 70,[28, 597, 604, 26, 544],⟨areaIndex (5,8,9),true,(30369/125000)⟩⟩,
    ⟨.polynomial 84,[602, 0, 598, 8, 17],⟨areaIndex (3,8,9),true,(49523/500000)⟩⟩, ⟨.barycentric ⟨(4,3,8), 9, 0,5, true⟩,[24, 614, 5, 550, 549, 548, 547],⟨areaIndex (0,5,9),true,(277997/500000)⟩⟩,
    ⟨.polynomial 38,[13, 609, 593],⟨areaIndex (0,3,5),true,(206739/500000)⟩⟩, ⟨.polynomial 1,[571, 608, 2],⟨areaIndex (0,3,9),false,(179697/500000)⟩⟩,
    ⟨.polynomial 73,[615, 5, 585],⟨areaIndex (0,4,7),true,(145661/500000)⟩⟩, ⟨.polynomial 86,[570, 612, 7],⟨areaIndex (5,7,8),false,(424257/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(424257/1000000)⟩, ⟨areaIndex (0,4,7),true,(145661/500000)⟩, ⟨areaIndex (0,3,9),false,(179697/500000)⟩,
    ⟨areaIndex (0,3,5),true,(206739/500000)⟩, ⟨areaIndex (0,5,9),true,(277997/500000)⟩, ⟨areaIndex (3,8,9),true,(49523/500000)⟩,
    ⟨areaIndex (5,8,9),true,(30369/125000)⟩, ⟨areaIndex (0,6,7),true,(52661/500000)⟩, ⟨areaIndex (0,7,8),true,(301209/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(628239/1000000)⟩, ⟨areaIndex (0,5,8),true,(330967/500000)⟩, ⟨areaIndex (4,5,8),true,(48297/500000)⟩] ++ state44

theorem areaSteps45_checked : replay facts clauses state44 areaSteps45 = some state45 := by
  decide +kernel

def areaSteps46 : List Step :=
  [⟨.polynomial 40,[568, 604, 6],⟨areaIndex (2,5,9),false,(140087/250000)⟩⟩, ⟨.polynomial 43,[15, 6, 7],⟨areaIndex (3,5,8),true,(350113/500000)⟩⟩,
    ⟨.polynomial 58,[589, 14, 584],⟨areaIndex (4,7,8),true,(326847/1000000)⟩⟩, ⟨.polynomial 59,[19, 616, 6, 4, 576],⟨areaIndex (0,3,7),true,(115759/500000)⟩⟩,
    ⟨.polynomial 15,[13, 9, 603, 2, 568],⟨areaIndex (3,5,9),true,(373447/1000000)⟩⟩, ⟨.polynomial 87,[3, 2, 569, 5, 566],⟨areaIndex (4,5,8),true,(122171/1000000)⟩⟩,
    ⟨.polynomial 29,[10, 11, 617, 1, 8],⟨areaIndex (5,8,9),true,(249863/1000000)⟩⟩, ⟨.polynomial 84,[615, 0, 611, 2, 6],⟨areaIndex (3,8,9),true,(103449/1000000)⟩⟩,
    ⟨.polynomial 38,[4, 621, 605],⟨areaIndex (0,3,5),true,(208759/500000)⟩⟩, ⟨.polynomial 43,[4, 1, 2],⟨areaIndex (3,5,8),true,(726759/1000000)⟩⟩,
    ⟨.polynomial 43,[573, 2, 3],⟨areaIndex (3,5,9),false,(9971/25000)⟩⟩, ⟨.polynomial 15,[575, 0, 610, 1, 3],⟨areaIndex (3,4,5),false,(661349/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(661349/1000000)⟩, ⟨areaIndex (3,5,9),false,(9971/25000)⟩, ⟨areaIndex (3,5,8),true,(726759/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(208759/500000)⟩, ⟨areaIndex (3,8,9),true,(103449/1000000)⟩, ⟨areaIndex (5,8,9),true,(249863/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(122171/1000000)⟩, ⟨areaIndex (3,5,9),true,(373447/1000000)⟩, ⟨areaIndex (0,3,7),true,(115759/500000)⟩,
    ⟨areaIndex (4,7,8),true,(326847/1000000)⟩, ⟨areaIndex (3,5,8),true,(350113/500000)⟩, ⟨areaIndex (2,5,9),false,(140087/250000)⟩] ++ state45

theorem areaSteps46_checked : replay facts clauses state45 areaSteps46 = some state46 := by
  decide +kernel

def areaSteps47 : List Step :=
  [⟨.polynomial 65,[3, 6, 631, 2, 0],⟨areaIndex (0,5,8),true,(839767/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(839767/1000000)⟩] ++ state46

theorem areaSteps47_checked : replay facts clauses state46 areaSteps47 = some state47 := by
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
  exact false_of_endpoints (l := 0) (u := 584)
    (index := areaIndex (0,5,8)) (low := (839767/1000000)) (high := (4193/5123)) hb47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end rmmpmpmmpmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
